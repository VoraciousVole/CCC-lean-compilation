"""Independent Z3 SMT finite-model and heresy-mutant refutation checks."""

from __future__ import annotations

from typing import Any

import z3


def _build_trinity_solver() -> tuple[
    z3.Solver,
    Any,
    Any,
    Any,
    Any,
    Any,
    Any,
    Any,
]:
    """Construct canonical CCC 253-255 Trinity axioms separating Ousia from Hypostasis."""
    ousia_sort = z3.DeclareSort("Ousia")
    hyp_sort = z3.DeclareSort("Hypostasis")

    god_ousia = z3.Const("god_ousia", ousia_sort)
    o_var = z3.Const("o_var", ousia_sort)
    father, son, spirit = z3.Consts("father son spirit", hyp_sort)

    has_ousia = z3.Function("has_ousia", hyp_sort, ousia_sort)
    begets = z3.Function("begets", hyp_sort, hyp_sort, z3.BoolSort())
    spirates = z3.Function("spirates", hyp_sort, hyp_sort, hyp_sort, z3.BoolSort())

    solver = z3.Solver()
    # One indivisible divine Essence (Ousia)
    solver.add(z3.ForAll([o_var], o_var == god_ousia))
    solver.add(has_ousia(father) == god_ousia)
    solver.add(has_ousia(son) == god_ousia)
    solver.add(has_ousia(spirit) == god_ousia)

    # Three really distinct Persons (Hypostases) via relations of origin
    solver.add(z3.Distinct(father, son, spirit))
    solver.add(begets(father, son))
    solver.add(z3.Not(begets(son, father)))
    solver.add(z3.Not(begets(father, father)))
    solver.add(z3.Not(begets(son, son)))
    solver.add(spirates(father, son, spirit))

    return solver, ousia_sort, hyp_sort, god_ousia, has_ousia, father, son, spirit


def check_trinity_canonical_model() -> tuple[bool, dict[str, Any]]:
    """
    Verify CCC 253-255 Trinity model (1 Ousia, 3 distinct Hypostases) is satisfiable.
    Returns `(is_sat, model_info)`.
    """
    solver, _, _, god_ousia, has_ousia, father, son, spirit = _build_trinity_solver()
    res = solver.check()
    if res != z3.sat:
        return (False, {"status": str(res)})

    model = solver.model()
    f_val = str(model.eval(father, model_completion=True))
    s_val = str(model.eval(son, model_completion=True))
    sp_val = str(model.eval(spirit, model_completion=True))
    o_val = str(model.eval(god_ousia, model_completion=True))

    same_ousia = bool(
        model.eval(
            z3.And(
                has_ousia(father) == god_ousia,
                has_ousia(son) == god_ousia,
                has_ousia(spirit) == god_ousia,
            ),
            model_completion=True,
        )
    )
    distinct_persons = len({f_val, s_val, sp_val}) == 3

    return (
        True,
        {
            "status": "sat",
            "ousia_count": 1,
            "hypostasis_count": 3,
            "distinct_persons": distinct_persons,
            "same_ousia": same_ousia,
            "god_ousia": o_val,
            "father": f_val,
            "son": s_val,
            "spirit": sp_val,
        },
    )


def check_trinity_modalism_mutant() -> bool:
    """Return True iff Modalism (collapsing Persons to modes) is unsat under canonical Trinity."""
    solver, _, _, _, _, father, son, spirit = _build_trinity_solver()
    # Modalist collapse: Father, Son, and Spirit are the same Person/Hypostasis
    solver.add(z3.Or(father == son, son == spirit, father == spirit))
    return solver.check() == z3.unsat


def check_trinity_tritheism_mutant() -> bool:
    """Return True iff Tritheism (3 distinct divine Essences) is unsat under canonical Trinity."""
    solver, _, _, _, has_ousia, father, son, spirit = _build_trinity_solver()
    solver.add(z3.Distinct(has_ousia(father), has_ousia(son), has_ousia(spirit)))
    return solver.check() == z3.unsat


def check_trinity_one_element_collapse() -> bool:
    """Return True iff 1-element Hypostasis domain collapse is unsat under canonical Trinity."""
    solver, _, hyp_sort, _, _, father, _, _ = _build_trinity_solver()
    h_var = z3.Const("h_collapse", hyp_sort)
    solver.add(z3.ForAll([h_var], h_var == father))
    return solver.check() == z3.unsat


def check_analogical_predication_model() -> tuple[bool, bool]:
    """
    Verify CCC 41-43 / Lateran IV domain-separated analogical predication:
    returns `(canonical_sat, univocal_collapse_unsat)`.
    """
    entity_sort = z3.DeclareSort("Entity")
    god = z3.Const("god", entity_sort)
    creature = z3.Const("creature", entity_sort)

    is_divine = z3.Function("is_divine", entity_sort, z3.BoolSort())
    is_creature = z3.Function("is_creature", entity_sort, z3.BoolSort())
    good_analogical = z3.Function("good_analogical", entity_sort, z3.BoolSort())
    finite_spatiotemporal = z3.Function("finite_spatiotemporal", entity_sort, z3.BoolSort())

    solver = z3.Solver()
    x = z3.Const("x_entity", entity_sort)
    solver.add(god != creature)
    solver.add(is_divine(god), z3.Not(is_creature(god)))
    solver.add(is_creature(creature), z3.Not(is_divine(creature)))

    # Creator is infinite; creatures are finite; both are analogically good
    solver.add(good_analogical(god), z3.Not(finite_spatiotemporal(god)))
    solver.add(good_analogical(creature), finite_spatiotemporal(creature))
    solver.add(
        z3.ForAll(
            [x],
            z3.Implies(
                z3.And(is_creature(x), good_analogical(x)),
                finite_spatiotemporal(x),
            ),
        )
    )

    canonical_sat = solver.check() == z3.sat

    # Univocity trap: leaking creaturely finitude onto every Good(x)
    solver.push()
    solver.add(z3.ForAll([x], z3.Implies(good_analogical(x), finite_spatiotemporal(x))))
    univocal_collapse_unsat = solver.check() == z3.unsat
    solver.pop()

    return (canonical_sat, univocal_collapse_unsat)


def _build_sacramental_solver() -> tuple[z3.Solver, dict[str, dict[str, Any]]]:
    """
    Model sacramental validity (ex opere operato), liceity, and fruitfulness across
    two distinct administration states s1 (valid, illicit, unfruitful) and s2 (all True).
    """
    solver = z3.Solver()
    states: dict[str, dict[str, Any]] = {}

    for name in ("s1", "s2"):
        matter = z3.Bool(f"{name}_proper_matter")
        form = z3.Bool(f"{name}_proper_form")
        intent = z3.Bool(f"{name}_minister_intent")
        minister_grace = z3.Bool(f"{name}_minister_grace")
        canonical_auth = z3.Bool(f"{name}_canonical_auth")
        recipient_open = z3.Bool(f"{name}_recipient_open")

        valid = z3.Bool(f"{name}_valid")
        licit = z3.Bool(f"{name}_licit")
        fruitful = z3.Bool(f"{name}_fruitful")

        # Canonical CCC 1127-1128 / 1256-1261 rules
        solver.add(valid == z3.And(matter, form, intent))
        solver.add(licit == z3.And(valid, canonical_auth))
        solver.add(fruitful == z3.And(valid, recipient_open))

        states[name] = {
            "matter": matter,
            "form": form,
            "intent": intent,
            "minister_grace": minister_grace,
            "canonical_auth": canonical_auth,
            "recipient_open": recipient_open,
            "valid": valid,
            "licit": licit,
            "fruitful": fruitful,
        }

    # s1: valid, illicit, unfruitful (minister lacks grace/authorization; recipient puts obex)
    s1 = states["s1"]
    solver.add(
        s1["matter"],
        s1["form"],
        s1["intent"],
        z3.Not(s1["minister_grace"]),
        z3.Not(s1["canonical_auth"]),
        z3.Not(s1["recipient_open"]),
        s1["valid"],
        z3.Not(s1["licit"]),
        z3.Not(s1["fruitful"]),
    )

    # s2: valid, licit, and fruitful
    s2 = states["s2"]
    solver.add(
        s2["matter"],
        s2["form"],
        s2["intent"],
        s2["minister_grace"],
        s2["canonical_auth"],
        s2["recipient_open"],
        s2["valid"],
        s2["licit"],
        s2["fruitful"],
    )

    return solver, states


def check_sacramental_canonical_model() -> tuple[bool, dict[str, Any]]:
    """
    Verify sacramental state machine admits distinct states:
    s1 (`valid=True, licit=False, fruitful=False`) vs s2 (`valid=True, licit=True, fruitful=True`).
    """
    solver, states = _build_sacramental_solver()
    res = solver.check()
    if res != z3.sat:
        return (False, {"status": str(res)})

    model = solver.model()
    s1_eval = {k: bool(model.eval(v, model_completion=True)) for k, v in states["s1"].items()}
    s2_eval = {k: bool(model.eval(v, model_completion=True)) for k, v in states["s2"].items()}

    return (
        True,
        {
            "status": "sat",
            "distinct_states": s1_eval != s2_eval,
            "s1": s1_eval,
            "s2": s2_eval,
        },
    )


def check_sacramental_donatism_mutant() -> bool:
    """Return True iff Donatism (`~minister_grace -> ~valid`) is unsat under ex opere operato."""
    solver, states = _build_sacramental_solver()
    s1 = states["s1"]
    solver.add(z3.Implies(z3.Not(s1["minister_grace"]), z3.Not(s1["valid"])))
    return solver.check() == z3.unsat


def _build_moral_act_solver() -> tuple[z3.Solver, dict[str, dict[str, Any]]]:
    """Construct CCC 1750-1756 moral triad model (object, intention, circumstances)."""
    solver = z3.Solver()
    acts: dict[str, dict[str, Any]] = {}

    for name in ("act_licit", "act_intrinsic_evil", "act_bad_intent"):
        obj_good = z3.Bool(f"{name}_obj_good")
        intrinsic_evil = z3.Bool(f"{name}_intrinsic_evil")
        intent_good = z3.Bool(f"{name}_intent_good")
        circ_defect = z3.Bool(f"{name}_circ_defect")
        good_conseq = z3.Bool(f"{name}_good_conseq")
        invincible_ign = z3.Bool(f"{name}_invincible_ign")

        objectively_licit = z3.Bool(f"{name}_objectively_licit")
        subjective_culpable = z3.Bool(f"{name}_subjective_culpable")

        # Intrinsically evil object can never be a good object
        solver.add(z3.Implies(intrinsic_evil, z3.Not(obj_good)))
        # CCC 1755: good act requires goodness of object, intention, and circumstances together
        solver.add(
            objectively_licit
            == z3.And(obj_good, z3.Not(intrinsic_evil), intent_good, z3.Not(circ_defect))
        )
        # CCC 1756 / 1793: objective morality vs subjective culpability modifier
        solver.add(
            subjective_culpable == z3.And(z3.Not(objectively_licit), z3.Not(invincible_ign))
        )

        acts[name] = {
            "obj_good": obj_good,
            "intrinsic_evil": intrinsic_evil,
            "intent_good": intent_good,
            "circ_defect": circ_defect,
            "good_conseq": good_conseq,
            "invincible_ign": invincible_ign,
            "objectively_licit": objectively_licit,
            "subjective_culpable": subjective_culpable,
        }

    # Act 1: completely licit act
    a1 = acts["act_licit"]
    solver.add(a1["obj_good"], z3.Not(a1["intrinsic_evil"]), a1["intent_good"], z3.Not(a1["circ_defect"]))

    # Act 2: intrinsically evil object despite good intention and good consequences (CCC 1756)
    a2 = acts["act_intrinsic_evil"]
    solver.add(a2["intrinsic_evil"], a2["intent_good"], a2["good_conseq"], z3.Not(a2["circ_defect"]))

    # Act 3: good object corrupted by evil intention (CCC 1752-1753)
    a3 = acts["act_bad_intent"]
    solver.add(a3["obj_good"], z3.Not(a3["intrinsic_evil"]), z3.Not(a3["intent_good"]))

    return solver, acts


def check_moral_act_canonical_model() -> tuple[bool, dict[str, Any]]:
    """
    Verify CCC 1750-1756 moral triad admits distinct licit and illicit acts (`|Acts| > 1`).
    """
    solver, acts = _build_moral_act_solver()
    res = solver.check()
    if res != z3.sat:
        return (False, {"status": str(res)})

    model = solver.model()
    evaluated = {
        name: {k: bool(model.eval(v, model_completion=True)) for k, v in fields.items()}
        for name, fields in acts.items()
    }
    distinct_licitness = (
        evaluated["act_licit"]["objectively_licit"] is True
        and evaluated["act_intrinsic_evil"]["objectively_licit"] is False
        and evaluated["act_bad_intent"]["objectively_licit"] is False
    )
    return (
        True,
        {
            "status": "sat",
            "distinct_licitness": distinct_licitness,
            "acts": evaluated,
        },
    )


def check_moral_proportionalism_mutant() -> bool:
    """
    Return True iff Proportionalism (`good_intent /\\ good_conseq -> objectively_licit`)
    is unsat on an intrinsically evil object under CCC 1755-1756 axioms.
    """
    solver, acts = _build_moral_act_solver()
    a2 = acts["act_intrinsic_evil"]
    solver.add(z3.Implies(z3.And(a2["intent_good"], a2["good_conseq"]), a2["objectively_licit"]))
    return solver.check() == z3.unsat


def check_global_cross_pillar_model() -> tuple[bool, bool]:
    """
    Cross-pillar model unifying Part 1 (Grace & Free Will), Part 2 (Sacramental ex opere operato),
    Part 3 (Moral Triad & Culpability), and Part 4 (Prayer disposition) across >= 2 agents.
    Returns `(joint_sat_with_gt1_agents, heresy_mutants_all_unsat)`.
    """
    agent_sort = z3.DeclareSort("Agent")
    agent_a, agent_b = z3.Consts("agent_a agent_b", agent_sort)
    ag = z3.Const("ag", agent_sort)

    grace_given = z3.Function("grace_given", agent_sort, z3.BoolSort())
    free_consent = z3.Function("free_consent", agent_sort, z3.BoolSort())
    salvation_merit = z3.Function("salvation_merit", agent_sort, z3.BoolSort())

    sac_matter_form_intent = z3.Function("sac_mfi", agent_sort, z3.BoolSort())
    minister_holiness = z3.Function("minister_holiness", agent_sort, z3.BoolSort())
    sac_valid = z3.Function("sac_valid", agent_sort, z3.BoolSort())
    sac_fruitful = z3.Function("sac_fruitful", agent_sort, z3.BoolSort())

    act_intrinsic_evil = z3.Function("act_intrinsic_evil", agent_sort, z3.BoolSort())
    act_good_intent = z3.Function("act_good_intent", agent_sort, z3.BoolSort())
    act_licit = z3.Function("act_licit", agent_sort, z3.BoolSort())

    humble_prayer = z3.Function("humble_prayer", agent_sort, z3.BoolSort())
    open_disposition = z3.Function("open_disposition", agent_sort, z3.BoolSort())

    solver = z3.Solver()
    solver.add(agent_a != agent_b)

    # Cross-pillar invariants for all agents
    solver.add(
        z3.ForAll(
            [ag],
            z3.And(
                # Pillar 1: supernatural merit requires both grace and free human consent
                z3.Implies(salvation_merit(ag), z3.And(grace_given(ag), free_consent(ag))),
                # Pillar 2: ex opere operato validity vs fruitful reception
                sac_valid(ag) == sac_matter_form_intent(ag),
                sac_fruitful(ag) == z3.And(sac_valid(ag), open_disposition(ag), free_consent(ag)),
                # Pillar 3: intrinsic evil cannot become licit via good intention
                z3.Implies(act_intrinsic_evil(ag), z3.Not(act_licit(ag))),
                # Pillar 4: humble prayer disposes recipient toward open disposition
                z3.Implies(humble_prayer(ag), open_disposition(ag)),
            ),
        )
    )

    # Agent A: cooperative grace, valid & fruitful sacrament, licit moral act, humble prayer
    solver.add(
        grace_given(agent_a),
        free_consent(agent_a),
        salvation_merit(agent_a),
        sac_matter_form_intent(agent_a),
        z3.Not(minister_holiness(agent_a)),
        z3.Not(act_intrinsic_evil(agent_a)),
        act_good_intent(agent_a),
        act_licit(agent_a),
        humble_prayer(agent_a),
    )

    # Agent B: offered grace, refuses consent, valid yet unfruitful sacrament, intrinsically evil act
    solver.add(
        grace_given(agent_b),
        z3.Not(free_consent(agent_b)),
        z3.Not(salvation_merit(agent_b)),
        sac_matter_form_intent(agent_b),
        minister_holiness(agent_b),
        act_intrinsic_evil(agent_b),
        act_good_intent(agent_b),
        z3.Not(humble_prayer(agent_b)),
        z3.Not(open_disposition(agent_b)),
    )

    joint_sat_with_gt1_agents = False
    if solver.check() == z3.sat:
        m = solver.model()
        joint_sat_with_gt1_agents = str(m.eval(agent_a, True)) != str(m.eval(agent_b, True))

    # Mutant 1: Pelagian self-salvation without grace
    solver.push()
    pelagian_agent = z3.Const("pelagian_agent", agent_sort)
    solver.add(z3.Not(grace_given(pelagian_agent)), salvation_merit(pelagian_agent))
    pelagian_unsat = solver.check() == z3.unsat
    solver.pop()

    # Mutant 2: Ex opere operantis-only collapse (sac_valid == minister_holiness)
    solver.push()
    solver.add(z3.ForAll([ag], sac_valid(ag) == minister_holiness(ag)))
    operantis_unsat = solver.check() == z3.unsat
    solver.pop()

    # Mutant 3: Intrinsic-evil justification via good intention
    solver.push()
    solver.add(
        z3.ForAll(
            [ag],
            z3.Implies(z3.And(act_intrinsic_evil(ag), act_good_intent(ag)), act_licit(ag)),
        )
    )
    proportionalism_unsat = solver.check() == z3.unsat
    solver.pop()

    return (joint_sat_with_gt1_agents, pelagian_unsat and operantis_unsat and proportionalism_unsat)
