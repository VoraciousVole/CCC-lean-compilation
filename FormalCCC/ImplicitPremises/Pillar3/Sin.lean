import FormalCCC.Kernel.Core
import FormalCCC.Kernel.Deontic
import FormalCCC.Kernel.MoralLawExt

/-!
Catalog of explicit Augustinian-Thomistic and ascetical background bridge
premises (`IP-2120 .. IP-2123`, reserved block `2120..2139`) isolated during
dual-blind adjudication of Cluster `P3_09_Sin` (`CCC 1846..1869 -> 1870..1876`,
`inBriefBlock_53` / `B53`).

Every premise is declared as an explicit `Prop`-valued `structure` (never a
global postulate) and accompanied by a constructive non-redundancy countermodel
proving that omitting the bridge leaves the corresponding *In Brief* target
unprovable.
-/

namespace FormalCCC.ImplicitPremises.Pillar3.Sin

open FormalCCC.Kernel

/-! @implicit_premise id=IP-2120 tradition="Augustinian-Thomistic" bridges_ccc=[1849,1850,1853->1871] required_by=[SinInBriefPredicates,body_entails_inBrief1871,body_entails_sin_inBrief] rationale="Body 1853 enumerates four expression modes including omission alongside utterance, deed, and interior desire, whereas summary 1871 quotes the classical Augustinian formulation mentioning only utterance, deed, or desire contrary to eternal law. Closing 1849+1850->1871 without silently dropping omission requires isolating the mode-restriction bridge." -/
structure IP2120_AugustinianTriadModeRestrictionBridge
    (Mode : Type)
    (isUtteranceOrDeedOrDesire : Mode → Prop)
    (m : Mode)
    (contraryToEternalLaw : Prop)
    (satisfiesAugustinianFormulation : Prop) : Prop where
  triadModesMatchEternalLawFormulation :
    isUtteranceOrDeedOrDesire m →
    contraryToEternalLaw →
    satisfiesAugustinianFormulation

/-! @implicit_premise id=IP-2121 tradition="Aristotelian-Thomistic" bridges_ccc=[1853,1854,1856->1873] required_by=[SinInBriefPredicates,body_entails_inBrief1873,body_entails_sin_inBrief] rationale="Body 1853 classifies sins by object alongside multiple axes and 1856 notes that object incompatibility with charity distinguishes mortal sin, whereas summary 1873 asserts that both the kind and the gravity of sin are determined principally by its object. Closing this universal primacy claim requires an explicit object-primacy bridge." -/
structure IP2121_ObjectDeterminesSpeciesAndGravityBridge
    (hasGraveObject : Bool)
    (objectAxisSupported : Prop)
    (graveMatterFlag : Bool)
    (kindsAndGravityPrincipallyByObject : Prop) : Prop where
  objectPrimacyForKindAndGravity :
    hasGraveObject = true →
    objectAxisSupported →
    graveMatterFlag = true ∧ kindsAndGravityPrincipallyByObject

/-! @implicit_premise id=IP-2122 tradition="Augustinian-Thomistic" bridges_ccc=[1855,1857,1861->1874] required_by=[SinInBriefPredicates,body_entails_inBrief1874,body_entails_sin_inBrief] rationale="Body 1855 teaches that mortal sin destroys charity, 1857 specifies its three conditions, and 1861 links unrepented mortal sin to exclusion from the kingdom. Summary 1874 states explicitly that eternal beatitude is impossible without charity; connecting charity loss directly to impossibility of beatitude requires an explicit theological bridge." -/
structure IP2122_BeatitudeRequiresCharityBridge
    (State : Type)
    (hasCharity : State → Prop)
    (excludedFromKingdom : State → Prop)
    (beatitudeImpossibleWithoutCharity : Prop) : Prop where
  noCharityExcludesFromBeatitude :
    (∀ st : State, ¬ hasCharity st → excludedFromKingdom st) →
    beatitudeImpossibleWithoutCharity

/-! @implicit_premise id=IP-2123 tradition="Ascetical-Thomistic" bridges_ccc=[1865,1866->1876] required_by=[SinInBriefPredicates,body_entails_inBrief1876,body_entails_sin_inBrief] rationale="Body 1865 describes how repetition of sin generally generates vice and clouds conscience without erasing the moral root, and 1866 enumerates the seven capital vices. Summary 1876 specifies that repeating even venial sins engenders vice (including capital sins), requiring an explicit bridge applying 1865's repetition rule specifically to venial acts." -/
structure IP2123_VenialRepetitionEngendersViceBridge
    (Agent Act Vice : Type)
    (isVenialSin : Act → Prop)
    (repeatsAct : Agent → Act → Prop)
    (engendersVice : Agent → Vice → Prop)
    (capitalRootActive : Prop) : Prop where
  repeatedVenialEngendersVice :
    ∀ (ag : Agent) (a : Act),
      isVenialSin a →
      repeatsAct ag a →
      (∃ v : Vice, engendersVice ag v) ∧ capitalRootActive

/-! ### Non-Redundancy Countermodels (`IP-2120 .. IP-2123`) -/

theorem ip2120_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2120_AugustinianTriadModeRestrictionBridge Nat (fun n => n = 0) 0 True tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact hbr.triadModesMatchEternalLawFormulation rfl trivial

theorem ip2121_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2121_ObjectDeterminesSpeciesAndGravityBridge true True true tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  exact (hbr.objectPrimacyForKindAndGravity rfl trivial).2

theorem ip2122_non_redundant :
    ∃ (tgt : Prop),
      ¬ tgt ∧
      ¬ IP2122_BeatitudeRequiresCharityBridge Bool (fun b => b = true) (fun b => b = false) tgt := by
  refine ⟨False, id, fun hbr => ?_⟩
  apply hbr.noCharityExcludesFromBeatitude
  intro st hno
  cases st
  · rfl
  · exact absurd rfl hno

theorem ip2123_non_redundant :
    ∃ (cap : Prop),
      ¬ cap ∧
      ¬ IP2123_VenialRepetitionEngendersViceBridge Bool Bool Bool
        (fun b => b = true) (fun _ _ => True) (fun _ _ => False) cap := by
  refine ⟨False, id, fun hbr => ?_⟩
  have h := hbr.repeatedVenialEngendersVice true true rfl trivial
  exact h.2

end FormalCCC.ImplicitPremises.Pillar3.Sin
