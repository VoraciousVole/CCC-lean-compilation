/-!
Core structural types, predicates, and O(chunk) induction lemmas for the
2,865-paragraph Catechism structural index (`FormalCCC.Structure`).
Auto-generated deterministically by `scripts/generate_structure_lean.py`.
-/

namespace FormalCCC.Structure

inductive LogicalRegister where
  | R1_ONTOLOGY
  | R2_SACRAMENTAL
  | R3_DEONTIC
  | R4_PASTORAL
  deriving DecidableEq, Repr, BEq

inductive FootnoteCategory where
  | SCRIPTURE
  | COUNCIL
  | PAPAL
  | PATRISTIC
  | CANON_LAW
  | LITURGICAL
  | OTHER
  deriving DecidableEq, Repr, BEq

structure FootnoteTag where
  footnoteNum : Nat
  category : FootnoteCategory
  deriving DecidableEq, Repr, BEq

structure ParagraphNode where
  cccId : Nat
  pillar : Nat
  hierarchyPath : List String
  isInBrief : Bool
  summarizesBodyIds : List Nat
  summarizedByInBriefIds : List Nat
  textSha256 : String
  charLength : Nat
  editionNote : Option String
  marginCrossRefs : List Nat
  footnotes : List FootnoteTag
  primaryRegister : LogicalRegister
  secondaryRegisters : List LogicalRegister
  deriving DecidableEq, Repr, BEq

structure CitationEdge where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr, BEq

structure InBriefBlock where
  blockId : String
  pillar : Nat
  inBriefIds : List Nat
  bodyIds : List Nat
  isCrossArticle : Bool
  deriving DecidableEq, Repr, BEq

def validParagraphId (id : Nat) : Bool :=
  1 <= id && id <= 2865

def inRangeForPillar (p id : Nat) : Bool :=
  match p with
  | 1 => 1 <= id && id <= 1065
  | 2 => 1066 <= id && id <= 1690
  | 3 => 1691 <= id && id <= 2557
  | 4 => 2558 <= id && id <= 2865
  | _ => false

def noDupBool [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupBool xs

def isStrictlyIncAux (prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (prev < x) && isStrictlyIncAux x xs

def isStrictlyInc : List Nat → Bool
  | [] => true
  | x :: xs => isStrictlyIncAux x xs

def nodeValid (n : ParagraphNode) : Bool :=
  validParagraphId n.cccId &&
  inRangeForPillar n.pillar n.cccId &&
  !n.hierarchyPath.isEmpty &&
  n.charLength >= 1 &&
  n.marginCrossRefs.all (fun r => validParagraphId r && r != n.cccId) &&
  noDupBool n.marginCrossRefs &&
  n.footnotes.all (fun f => f.footnoteNum >= 1) &&
  !(n.secondaryRegisters.contains n.primaryRegister) &&
  noDupBool n.secondaryRegisters &&
  (if n.isInBrief then
    !n.summarizesBodyIds.isEmpty &&
    n.summarizedByInBriefIds.isEmpty &&
    n.summarizesBodyIds.all (fun b => validParagraphId b && b != n.cccId) &&
    isStrictlyInc n.summarizesBodyIds
  else
    n.summarizesBodyIds.isEmpty &&
    n.summarizedByInBriefIds.all (fun ib => validParagraphId ib && ib != n.cccId) &&
    isStrictlyInc n.summarizedByInBriefIds)

def edgeValid (e : CitationEdge) : Bool :=
  validParagraphId e.src && validParagraphId e.dst && (e.src != e.dst)

def blockValid (b : InBriefBlock) : Bool :=
  (1 <= b.pillar && b.pillar <= 4) &&
  !b.inBriefIds.isEmpty &&
  !b.bodyIds.isEmpty &&
  b.inBriefIds.all (inRangeForPillar b.pillar) &&
  b.bodyIds.all (inRangeForPillar b.pillar) &&
  isStrictlyInc b.inBriefIds &&
  isStrictlyInc b.bodyIds &&
  b.inBriefIds.all (fun ib => !(b.bodyIds.contains ib))

def isConsecutiveFrom : Nat → List ParagraphNode → Bool
  | _, [] => true
  | k, n :: ns => (n.cccId == k) && isConsecutiveFrom (k + 1) ns

def chunksConsecutiveFrom : Nat → List (List ParagraphNode) → Bool
  | _, [] => true
  | k, c :: cs => isConsecutiveFrom k c && chunksConsecutiveFrom (k + c.length) cs

def ibIdsOf (ns : List ParagraphNode) : List Nat :=
  ns.flatMap (fun n => if n.isInBrief then [n.cccId] else [])

def nodeEdges (n : ParagraphNode) : List CitationEdge :=
  n.marginCrossRefs.map (fun dst => { src := n.cccId, dst := dst })

theorem all_all_mem {α : Type} {p : α → Bool} {xs : List α}
    (h : xs.all p = true) : ∀ x ∈ xs, p x = true :=
  List.all_eq_true.mp h

theorem isConsecutiveFrom_append (k : Nat) (xs ys : List ParagraphNode) :
    isConsecutiveFrom k (xs ++ ys) =
      (isConsecutiveFrom k xs && isConsecutiveFrom (k + xs.length) ys) := by
  induction xs generalizing k with
  | nil => simp [isConsecutiveFrom]
  | cons x xs ih =>
    simp [isConsecutiveFrom, ih, Nat.add_assoc, Nat.add_comm 1 xs.length, Bool.and_assoc]

theorem isConsecutiveFrom_flatten (k : Nat) (chunks : List (List ParagraphNode)) :
    isConsecutiveFrom k chunks.flatten = chunksConsecutiveFrom k chunks := by
  induction chunks generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp [List.flatten, isConsecutiveFrom_append, chunksConsecutiveFrom, ih]

theorem all_flatten {α : Type} (p : α → Bool) (chunks : List (List α)) :
    chunks.flatten.all p = chunks.all (fun c => c.all p) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.all_append, ih]

theorem length_flatten_sum {α : Type} (chunks : List (List α)) :
    chunks.flatten.length = (chunks.map List.length).sum :=
  List.length_flatten

theorem countP_flatten {α : Type} (p : α → Bool) (chunks : List (List α)) :
    chunks.flatten.countP p = (chunks.map (List.countP p)).sum :=
  List.countP_flatten

theorem sum_flatten (chunks : List (List Nat)) :
    chunks.flatten.sum = (chunks.map List.sum).sum := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.sum_append, ih]

theorem ibIdsOf_append (xs ys : List ParagraphNode) :
    ibIdsOf (xs ++ ys) = ibIdsOf xs ++ ibIdsOf ys := by
  simp [ibIdsOf, List.flatMap_append]

theorem ibIdsOf_flatten (chunks : List (List ParagraphNode)) :
    ibIdsOf chunks.flatten = (chunks.map ibIdsOf).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, ibIdsOf_append, ih]

theorem flatMap_flatten {α β : Type} (f : α → List β) (chunks : List (List α)) :
    chunks.flatten.flatMap f = (chunks.map (fun c => c.flatMap f)).flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih => simp [List.flatten, List.flatMap_append, ih]

theorem flatten_flatten {α : Type} (segs : List (List (List α))) :
    segs.flatten.flatten = (segs.map List.flatten).flatten := by
  induction segs with
  | nil => rfl
  | cons s ss ih => simp [List.flatten, List.flatten_append, ih]

theorem flatten_eq_of_segments {α : Type} (xs ys : List (List α))
    (sx sy : List (List (List α)))
    (hx : xs = sx.flatten)
    (hy : ys = sy.flatten)
    (hseg : sx.map List.flatten = sy.map List.flatten) :
    xs.flatten = ys.flatten := by
  rw [hx, hy, flatten_flatten, flatten_flatten, hseg]

theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = (xs.map f).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

theorem isConsecutiveFrom_mem_bounds (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) :
    ∀ n ∈ ns, k ≤ n.cccId ∧ n.cccId < k + ns.length := by
  induction ns generalizing k with
  | nil => intro n hn; contradiction
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn'
    · exact ⟨by omega, by simp; omega⟩
    · have hb := ih (k + 1) hxs n hn'
      simp
      omega

theorem isConsecutiveFrom_nodup_ids (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : (ns.map (·.cccId)).Nodup := by
  induction ns generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (k + 1) hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyid⟩
    have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs y hy
    omega

theorem isConsecutiveFrom_nodup (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : ns.Nodup := by
  induction ns generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    rw [List.nodup_cons]
    refine ⟨?_, ih (k + 1) hxs⟩
    intro hmem
    have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs x hmem
    omega

theorem isConsecutiveFrom_complete (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) :
    ∀ m, k ≤ m → m < k + ns.length → ∃ n ∈ ns, n.cccId = m := by
  induction ns generalizing k with
  | nil =>
    intro m hm1 hm2
    simp at hm2
    omega
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    intro m hm1 hm2
    by_cases hmk : m = k
    · exact ⟨x, List.mem_cons_self, by omega⟩
    · have hmgt : k + 1 ≤ m := by omega
      have hmlt : m < (k + 1) + xs.length := by simp at hm2; omega
      rcases ih (k + 1) hxs m hmgt hmlt with ⟨n, hn, hnid⟩
      exact ⟨n, List.mem_cons_of_mem x hn, hnid⟩

theorem nodup_ibIdsOf (k : Nat) (ns : List ParagraphNode)
    (h : isConsecutiveFrom k ns = true) : (ibIdsOf ns).Nodup := by
  induction ns generalizing k with
  | nil => simp [ibIdsOf]
  | cons x xs ih =>
    simp [isConsecutiveFrom] at h
    rcases h with ⟨hx, hxs⟩
    cases hbrief : x.isInBrief
    · simpa [ibIdsOf, List.flatMap_cons, hbrief] using ih (k + 1) hxs
    · simp only [ibIdsOf, List.flatMap_cons, hbrief, ite_true, List.singleton_append, List.nodup_cons]
      refine ⟨?_, ih (k + 1) hxs⟩
      intro hmem
      simp only [List.mem_flatMap] at hmem
      rcases hmem with ⟨y, hy, hyib⟩
      cases hyb : y.isInBrief <;> simp [hyb] at hyib
      have hb := isConsecutiveFrom_mem_bounds (k + 1) xs hxs y hy
      omega

theorem edgeValid_iff (e : CitationEdge) :
    edgeValid e = true ↔ (1 ≤ e.src ∧ e.src ≤ 2865 ∧ 1 ≤ e.dst ∧ e.dst ≤ 2865 ∧ e.src ≠ e.dst) := by
  simp [edgeValid, validParagraphId]
  omega

theorem nodeValid_nonInBrief_empty_summarizes (n : ParagraphNode)
    (hv : nodeValid n = true) (hnb : n.isInBrief = false) :
    n.summarizesBodyIds = [] := by
  simp [nodeValid, hnb] at hv
  exact hv.2.1.1

theorem nodeValid_inBrief_nonEmpty_summarizes (n : ParagraphNode)
    (hv : nodeValid n = true) (hib : n.isInBrief = true) :
    n.summarizesBodyIds ≠ [] := by
  simp [nodeValid, hib] at hv
  intro heq
  simp [heq] at hv

theorem blockValid_disjoint (b : InBriefBlock) (hv : blockValid b = true) :
    ∀ ib ∈ b.inBriefIds, ib ∉ b.bodyIds := by
  simp only [blockValid, Bool.and_eq_true, List.all_eq_true] at hv
  intro ib hib hbody
  have h1 := hv.2 ib hib
  simp only [Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not] at h1
  exact h1 hbody

def boundedIncAux (prev hi : Nat) : List Nat → Bool
  | [] => prev <= hi
  | x :: xs => prev < x && boundedIncAux x hi xs

def boundedInc (lo hi : Nat) : List Nat → Bool
  | [] => lo <= hi + 1
  | x :: xs => lo <= x && boundedIncAux x hi xs

theorem boundedIncAux_bounds {p hi : Nat} {xs : List Nat}
    (h : boundedIncAux p hi xs = true) : ∀ y ∈ xs, p < y ∧ y ≤ hi := by
  induction xs generalizing p with
  | nil => intro y hy; contradiction
  | cons x xs ih =>
    simp [boundedIncAux] at h
    have hrest := ih h.2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases xs with
      | nil => simp [boundedIncAux] at h; omega
      | cons z zs =>
        have hz := hrest z List.mem_cons_self
        omega
    · have := hrest y hy'
      omega

theorem boundedInc_bounds {lo hi : Nat} {xs : List Nat}
    (h : boundedInc lo hi xs = true) : ∀ y ∈ xs, lo ≤ y ∧ y ≤ hi := by
  cases xs with
  | nil => intro y hy; contradiction
  | cons x xs =>
    simp [boundedInc] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · cases xs with
      | nil => simp [boundedIncAux] at h; omega
      | cons z zs =>
        have hz := boundedIncAux_bounds h.2 z List.mem_cons_self
        omega
    · have := boundedIncAux_bounds h.2 y hy'
      omega

theorem boundedIncAux_nodup {p hi : Nat} {xs : List Nat}
    (h : boundedIncAux p hi xs = true) : xs.Nodup := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    simp [boundedIncAux] at h
    rw [List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hxmem
    have := (boundedIncAux_bounds h.2 x hxmem).1
    omega

theorem boundedInc_nodup {lo hi : Nat} {xs : List Nat}
    (h : boundedInc lo hi xs = true) : xs.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    simp [boundedInc] at h
    rw [List.nodup_cons]
    refine ⟨?_, boundedIncAux_nodup h.2⟩
    intro hxmem
    have := (boundedIncAux_bounds h.2 x hxmem).1
    omega

def interleavedBlocks (lo hi : Nat) : List InBriefBlock → Bool
  | [] => lo <= hi + 1
  | b :: bs =>
    match b.bodyIds, b.inBriefIds with
    | bFirst :: _, iFirst :: _ =>
      let bLast := b.bodyIds.getLastD bFirst
      let iLast := b.inBriefIds.getLastD iFirst
      lo <= bFirst && bFirst <= bLast &&
      boundedInc bFirst bLast b.bodyIds &&
      bLast < iFirst && iFirst <= iLast &&
      boundedInc iFirst iLast b.inBriefIds &&
      interleavedBlocks (iLast + 1) hi bs
    | _, _ => false

theorem interleavedBlocks_mono_lo {l1 l2 hi : Nat} {bs : List InBriefBlock}
    (hle : l1 ≤ l2) (h : interleavedBlocks l2 hi bs = true) :
    interleavedBlocks l1 hi bs = true := by
  cases bs with
  | nil =>
    simp only [interleavedBlocks, decide_eq_true_eq] at h ⊢
    omega
  | cons b bs =>
    simp only [interleavedBlocks] at h ⊢
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        exact ⟨⟨⟨⟨⟨⟨by omega, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem interleavedBlocks_append {lo mid hi : Nat} {bs1 bs2 : List InBriefBlock}
    (h1 : interleavedBlocks lo mid bs1 = true)
    (h2 : interleavedBlocks (mid + 1) hi bs2 = true) :
    interleavedBlocks lo hi (bs1 ++ bs2) = true := by
  induction bs1 generalizing lo with
  | nil =>
    simp only [interleavedBlocks, decide_eq_true_eq] at h1
    simpa [List.nil_append] using interleavedBlocks_mono_lo (by omega) h2
  | cons b bs1 ih =>
    simp only [interleavedBlocks] at h1
    cases hb : b.bodyIds with
    | nil => simp [hb] at h1
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h1
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [List.cons_append, interleavedBlocks, hb, hi', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h1.1, ih h1.2⟩

theorem interleavedBlocks_bounds {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) :
    (∀ b ∈ bs, ∀ x ∈ b.bodyIds, lo ≤ x) ∧
    (∀ b ∈ bs, ∀ ib ∈ b.inBriefIds, lo ≤ ib) := by
  induction bs generalizing lo with
  | nil => constructor <;> (intro _ hm; contradiction)
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨hle1, _⟩, hincB⟩, hlt⟩, _⟩, hincI⟩, hrest⟩
        have hbndsB := boundedInc_bounds hincB
        have hbndsI := boundedInc_bounds hincI
        have ihres := ih hrest
        constructor
        · intro b' hb' x hx
          rcases List.mem_cons.mp hb' with rfl | hb''
          · rw [hb] at hx
            have := hbndsB x hx
            omega
          · have := ihres.1 b' hb'' x hx
            omega
        · intro b' hb' ib hib
          rcases List.mem_cons.mp hb' with rfl | hb''
          · rw [hi'] at hib
            have := hbndsI ib hib
            omega
          · have := ihres.2 b' hb'' ib hib
            omega

theorem interleavedBlocks_nodup {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) : (bs.flatMap (·.inBriefIds)).Nodup := by
  induction bs generalizing lo with
  | nil => simp
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hincI⟩, hrest⟩
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hrest, ?_⟩
        · rw [hi']
          exact boundedInc_nodup hincI
        · intro ib1 hib1 ib2 hib2 hne
          subst hne
          rw [hi'] at hib1
          have h1 := (boundedInc_bounds hincI ib1 hib1).2
          simp only [List.mem_flatMap] at hib2
          rcases hib2 with ⟨b', hb', hib'⟩
          have h2 := (interleavedBlocks_bounds hrest).2 b' hb' ib1 hib'
          omega

theorem interleavedBlocks_disjoint {lo hi : Nat} {bs : List InBriefBlock}
    (h : interleavedBlocks lo hi bs = true) :
    ∀ b1 ∈ bs, ∀ b2 ∈ bs, ∀ ib ∈ b1.inBriefIds, ib ∉ b2.bodyIds := by
  induction bs generalizing lo with
  | nil => intro _ h1; contradiction
  | cons b bs ih =>
    simp only [interleavedBlocks] at h
    cases hb : b.bodyIds with
    | nil => simp [hb] at h
    | cons bf bfs =>
      cases hi' : b.inBriefIds with
      | nil => simp [hb, hi'] at h
      | cons ifirst ifs =>
        simp only [hb, hi', Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hincB⟩, hlt⟩, _⟩, hincI⟩, hrest⟩
        have hbndsB := boundedInc_bounds hincB
        have hbndsI := boundedInc_bounds hincI
        have ihbnds := interleavedBlocks_bounds hrest
        intro b1 hb1 b2 hb2 ib hib1 hbody2
        rcases List.mem_cons.mp hb1 with rfl | hb1' <;> rcases List.mem_cons.mp hb2 with rfl | hb2'
        · rw [hi'] at hib1; rw [hb] at hbody2
          have h1 := hbndsI ib hib1
          have h2 := hbndsB ib hbody2
          omega
        · rw [hi'] at hib1
          have h1 := hbndsI ib hib1
          have h2 := ihbnds.1 b2 hb2' ib hbody2
          omega
        · rw [hb] at hbody2
          have h1 := ihbnds.2 b1 hb1' ib hib1
          have h2 := hbndsB ib hbody2
          omega
        · exact ih hrest b1 hb1' b2 hb2' ib hib1 hbody2

end FormalCCC.Structure
