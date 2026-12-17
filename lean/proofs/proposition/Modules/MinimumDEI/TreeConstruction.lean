import MinimumDEI.TreeDecomposition

namespace MinimumDEI

open SimpleGraph

/-- A finite rooted tree described by the one predecessor at each positive level. -/
structure ParentTree (V : Type*) where
  root : V
  level : V → ℕ
  level_zero : ∀ v, level v = 0 ↔ v = root
  parent : V → V
  parent_step : ∀ v, v ≠ root → level (parent v) + 1 = level v

namespace ParentTree

variable {V : Type*} (P : ParentTree V)

def graph : SimpleGraph V where
  Adj x y := (x ≠ P.root ∧ P.parent x = y) ∨ (y ≠ P.root ∧ P.parent y = x)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro x
    rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> have hd := P.parent_step x hx <;> rw [h] at hd <;> omega⟩

theorem parent_adj {v : V} (hv : v ≠ P.root) : P.graph.Adj (P.parent v) v :=
  Or.inr ⟨hv, rfl⟩

theorem exists_walk (v : V) : ∃ p : P.graph.Walk P.root v, p.length = P.level v := by
  induction v using (measure P.level).wf.induction with
  | h v ih =>
    by_cases hv : v = P.root
    · subst v
      exact ⟨.nil, ((P.level_zero _).mpr rfl).symm⟩
    · have hh := P.parent_step v hv
      obtain ⟨p, hp⟩ := ih (P.parent v) (show P.level (P.parent v) < P.level v by omega)
      exact ⟨p.concat (P.parent_adj hv), by rw [Walk.length_concat, hp, hh]⟩

theorem connected : P.graph.Connected :=
  (connected_iff_exists_forall_reachable (G := P.graph)).mpr
    ⟨P.root, fun v => ⟨(P.exists_walk v).choose⟩⟩

theorem graph_isTree [Finite V] : P.graph.IsTree := by
  classical
  let S := {v : V // v ≠ P.root}
  let e : S → P.graph.edgeSet := fun v =>
    ⟨s(P.parent v.val, v.val), (mem_edgeSet (G := P.graph)).mpr (P.parent_adj v.2)⟩
  have he : Function.Bijective e := by
    constructor
    · intro u v h
      have h' : s(P.parent u.val, u.val) = s(P.parent v.val, v.val) :=
        congrArg Subtype.val h
      rcases Sym2.eq_iff.mp h' with ⟨_, huv⟩ | ⟨h1, h2⟩
      · exact Subtype.ext huv
      · have hd1 := P.parent_step u.val u.2
        have hd2 := P.parent_step v.val v.2
        rw [h1] at hd1
        rw [← h2] at hd2
        omega
    · rintro ⟨a, ha⟩
      induction a using Sym2.ind with
      | h u v =>
        rcases (mem_edgeSet (G := P.graph)).mp ha with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact ⟨⟨u, hu⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨hv, rfl⟩))⟩
        · exact ⟨⟨v, hv⟩, Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨hu, rfl⟩))⟩
  let a : V ≃ Unit ⊕ S := by
    refine ⟨fun v => if hv : v = P.root then .inl () else .inr ⟨v, hv⟩,
      Sum.elim (fun _ => P.root) Subtype.val, ?_, ?_⟩
    · intro v
      by_cases h : v = P.root <;> simp [h]
    · rintro (_ | v)
      · simp
      · simp [v.2]
  have hcard := Nat.card_congr a
  let : Fintype S := Fintype.ofFinite _
  let : Fintype V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := Unit ⊕ S), Fintype.card_sum,
    Fintype.card_unit, ← Nat.card_eq_fintype_card (α := S)] at hcard
  refine isTree_iff_connected_and_card.mpr ⟨P.connected, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he)]
  rw [hcard, add_comm]

theorem dist_lower_of_potential {H : SimpleGraph V} (hH : H.Connected) (f : V → ℤ)
    (hf : ∀ ⦃u v⦄, H.Adj u v → |f u - f v| ≤ 1) (u v : V) :
    |f u - f v| ≤ (H.dist u v : ℤ) := by
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons x y z adj tail ih =>
    have ha := hf adj
    have he : f x - f z = (f x - f y) + (f y - f z) := by ring
    rw [he, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans (by omega)

theorem dist_root_level (v : V) : P.graph.dist P.root v = P.level v := by
  have hroot := (P.level_zero P.root).mpr rfl
  have hlo := dist_lower_of_potential P.connected (fun z => (P.level z : ℤ))
    (by
      intro x y h
      rcases h with ⟨hx, h⟩ | ⟨hy, h⟩
      · have hd := P.parent_step x hx
        rw [h] at hd
        rw [abs_of_nonneg (by omega)]
        omega
      · have hd := P.parent_step y hy
        rw [h] at hd
        rw [abs_of_nonpos (by omega)]
        omega) P.root v
  simp [hroot, abs_of_nonneg (Int.natCast_nonneg _)] at hlo
  obtain ⟨p, hp⟩ := P.exists_walk v
  have hhi := P.graph.dist_le p
  omega

end ParentTree

end MinimumDEI

namespace MinimumDEI
open SimpleGraph

namespace ParentTree

variable {V : Type*}

theorem child_iff {P : ParentTree V} {x y : V} :
    Child P.graph P.root x y ↔ y ≠ P.root ∧ P.parent y = x := by
  constructor
  · rintro ⟨h, hd⟩
    rw [P.dist_root_level, P.dist_root_level] at hd
    rcases h with ⟨hx, he⟩ | hy
    · have hh := P.parent_step x hx
      rw [he] at hh
      omega
    · exact hy
  · rintro ⟨hy, rfl⟩
    exact ⟨P.parent_adj hy, by rw [P.dist_root_level, P.dist_root_level, P.parent_step y hy]⟩

variable {I : Type*} {A : I → Type*} (Q : ∀ i, ParentTree (A i))

def join [DecidableEq I] [∀ i, DecidableEq (A i)] :
    ParentTree (Unit ⊕ Σ i, A i) where
  root := .inl ()
  level := Sum.elim (fun _ => 0) (fun ⟨i, v⟩ => (Q i).level v + 1)
  level_zero := by rintro (_ | ⟨i, v⟩) <;> simp
  parent := Sum.elim Sum.inl fun ⟨i, v⟩ =>
    if v = (Q i).root then .inl () else .inr ⟨i, (Q i).parent v⟩
  parent_step := by
    rintro (u | ⟨i, v⟩) h
    · exact (h (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · by_cases hv : v = (Q i).root
      · simpa [hv] using ((Q i).level_zero v).mpr hv
      · simp only [hv, ite_false, Sum.elim_inr]
        have hh := (Q i).parent_step v hv
        omega

variable [DecidableEq I] [∀ i, DecidableEq (A i)]

@[simp] theorem join_level (i : I) (v : A i) :
    (join Q).level (.inr ⟨i, v⟩) = (Q i).level v + 1 := rfl

noncomputable def join_root_children :
    Children (join Q).graph (join Q).root (join Q).root ≃ I := by
  let rootChild (i : I) : Children (join Q).graph (join Q).root (join Q).root :=
    ⟨.inr ⟨i, (Q i).root⟩, child_iff.mpr ⟨by simp [join], by simp [join]⟩⟩
  refine Equiv.ofBijective rootChild ⟨?_, ?_⟩ |>.symm
  · intro i j h
    have hh := congrArg Subtype.val h
    injection hh with hh
    exact congrArg Sigma.fst hh
  · rintro ⟨u | ⟨i, v⟩, h⟩
    · exact ((child_iff.mp h).1 (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · have hh := (child_iff.mp h).2
      change (if v = (Q i).root then Sum.inl ()
        else Sum.inr (⟨i, (Q i).parent v⟩ : Sigma A)) = Sum.inl () at hh
      by_cases hv : v = (Q i).root
      · subst v
        exact ⟨i, Subtype.ext rfl⟩
      · simp [hv] at hh

noncomputable def join_internal_children (i : I) (v : A i) :
    Children (join Q).graph (join Q).root (.inr ⟨i, v⟩) ≃
      Children (Q i).graph (Q i).root v := by
  let mkChild (y : Children (Q i).graph (Q i).root v) :
      Children (join Q).graph (join Q).root (.inr ⟨i, v⟩) :=
    ⟨.inr ⟨i, y.val⟩, child_iff.mpr ⟨by simp [join], by
      obtain ⟨hn, hp⟩ := child_iff.mp y.2
      simp [join, hn, hp]⟩⟩
  refine (Equiv.ofBijective mkChild ⟨?_, ?_⟩).symm
  · intro y z h
    exact Subtype.ext (by simpa [mkChild] using congrArg Subtype.val h)
  · rintro ⟨u | ⟨j, y⟩, h⟩
    · exact ((child_iff.mp h).1 (congrArg Sum.inl (Subsingleton.elim _ _))).elim
    · have hh := (child_iff.mp h).2
      change (if y = (Q j).root then Sum.inl ()
        else Sum.inr (⟨j, (Q j).parent y⟩ : Sigma A)) = Sum.inr ⟨i, v⟩ at hh
      by_cases hn : y = (Q j).root
      · simp [hn] at hh
      · simp only [hn, ite_false, Sum.inr.injEq] at hh
        have he := congrArg Sigma.fst hh
        dsimp at he
        subst j
        have hp : (Q i).parent y = v := by simpa using hh
        exact ⟨⟨y, child_iff.mpr ⟨hn, hp⟩⟩, Subtype.ext rfl⟩

theorem join_degree_root [Finite I] [∀ i, Finite (A i)] :
    TreeDegree (join Q).graph (join Q).root = Nat.card I := by
  classical
  unfold TreeDegree
  rw [degree_eq_card_children (join Q).graph_isTree (join Q).root (join Q).root,
    ite_eq_left (by rfl), add_zero, Nat.card_congr (join_root_children Q)]

theorem join_degree_inr [Finite I] [∀ i, Finite (A i)] (i : I) (v : A i) :
    TreeDegree (join Q).graph (.inr ⟨i, v⟩) =
      TreeDegree (Q i).graph v + (if v = (Q i).root then 1 else 0) := by
  classical
  have hn : (Sum.inr (⟨i, v⟩ : Sigma A) : Unit ⊕ Sigma A) ≠ (join Q).root := by
    simp [join]
  unfold TreeDegree
  rw [degree_eq_card_children (join Q).graph_isTree (join Q).root,
    ite_eq_right hn, Nat.card_congr (join_internal_children Q i v),
    degree_eq_card_children (Q i).graph_isTree (Q i).root v]
  by_cases h : v = (Q i).root <;> simp [h]

private def signedLevel (i : I) (v : Unit ⊕ Sigma A) : ℤ :=
  match v with
  | .inl _ => 0
  | .inr ⟨j, x⟩ =>
    if i = j then ((Q j).level x : ℤ) + 1 else -((Q j).level x : ℤ) - 1

private theorem signedLevel_parent {i : I} {v : Unit ⊕ Sigma A} (hv : v ≠ (join Q).root) :
    |signedLevel Q i v - signedLevel Q i ((join Q).parent v)| ≤ 1 := by
  rcases v with u | ⟨j, x⟩
  · exact (hv (congrArg Sum.inl (Subsingleton.elim _ _))).elim
  · by_cases hx : x = (Q j).root
    · have hz := ((Q j).level_zero (Q j).root).mpr rfl
      simp only [join, signedLevel, hx, ite_true, Sum.elim_inr, hz]
      split <;> norm_num
    · have hd := (Q j).parent_step x hx
      simp only [join, signedLevel, hx, ite_false, Sum.elim_inr]
      split
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_nonpos (by omega)]
        omega

theorem join_dist_branches (i j : I) (hij : i ≠ j) (u : A i) (v : A j) :
    (join Q).graph.dist (.inr ⟨i, u⟩) (.inr ⟨j, v⟩) =
      (Q i).level u + 1 + ((Q j).level v + 1) := by
  let P := join Q
  have hlo := dist_lower_of_potential P.connected (signedLevel Q i)
    (fun {x y} h => by
      rcases h with ⟨hx, hp⟩ | ⟨hy, hp⟩
      · have hh := signedLevel_parent Q (i := i) hx
        rwa [hp] at hh
      · rw [abs_sub_comm]
        have hh := signedLevel_parent Q (i := i) hy
        rwa [hp] at hh)
    (.inr ⟨i, u⟩) (.inr ⟨j, v⟩)
  dsimp [signedLevel] at hlo
  simp only [ite_true, ite_eq_right hij] at hlo
  rw [abs_of_nonneg (by omega)] at hlo
  have hhi := P.connected.dist_triangle (u := Sum.inr ⟨i, u⟩)
    (v := P.root) (w := Sum.inr ⟨j, v⟩)
  rw [P.graph.dist_comm (u := Sum.inr ⟨i, u⟩) (v := P.root),
    P.dist_root_level, P.dist_root_level] at hhi
  change _ ≤ (Q i).level u + 1 + ((Q j).level v + 1) at hhi
  dsimp [P] at hlo hhi
  omega

end ParentTree
end MinimumDEI

open scoped BigOperators

namespace MinimumDEI

open SimpleGraph

namespace ParentTree

variable {V : Type*}

/-- Every branch root will have one external edge, except a vertex center. -/
noncomputable def finalDegree (P : ParentTree V) (center : Bool) (v : V) : ℕ := by
  classical
  exact TreeDegree P.graph v + if v = P.root then parentEdges center else 0

theorem join_finalDegree_root {I : Type*} {A : I → Type*} (Q : ∀ i, ParentTree (A i))
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Finite I] [∀ i, Finite (A i)]
    (center : Bool) :
    (join Q).finalDegree center (join Q).root = Nat.card I + parentEdges center := by
  simp [finalDegree, join_degree_root]

theorem join_finalDegree_inr {I : Type*} {A : I → Type*} (Q : ∀ i, ParentTree (A i))
    [DecidableEq I] [∀ i, DecidableEq (A i)] [Finite I] [∀ i, Finite (A i)]
    (center : Bool) (i : I) (v : A i) :
    (join Q).finalDegree center (.inr ⟨i, v⟩) = (Q i).finalDegree false v := by
  classical
  have hn : (Sum.inr (⟨i, v⟩ : Sigma A) : Unit ⊕ Sigma A) ≠ (join Q).root := by
    simp [join]
  simp [finalDegree, hn, join_degree_inr, parentEdges]

end ParentTree

structure RealizedBranch (delta radius size height depth : ℕ)
    (reached center : Bool) (a b cost : ℝ) where
  Vert : Type
  finite : Fintype Vert
  tree : ParentTree Vert
  card_eq : @Fintype.card Vert finite = size
  level_le : ∀ v, tree.level v ≤ height
  level_max : ∃ v, tree.level v = height
  level_separated : center = true → ∃ u v, tree.level u = height ∧ tree.level v = height ∧
    tree.graph.dist u v = height + height
  degree_le : ∀ v, tree.finalDegree center v ≤ delta
  degree_eq : reached = true ↔ ∃ v, tree.finalDegree center v = delta
  cost_eq : @Finset.sum Vert ℝ _ (@Finset.univ Vert finite)
    (fun v => rootCost radius (depth + tree.level v) (tree.finalDegree center v) a b) = cost

theorem realize_branch {delta radius size height depth : ℕ} {reached center : Bool}
    {a b cost : ℝ} (h : BranchWitness delta radius a b size height depth reached center cost) :
    Nonempty (RealizedBranch delta radius size height depth reached center a b cost) := by
  classical
  induction h with
  | @node size height depth k reached center hs hd children hc values sub ih =>
    let R (i : Fin k) := Classical.choice (ih i)
    let A (i : Fin k) := (R i).Vert
    let Q (i : Fin k) : ParentTree (A i) := (R i).tree
    let : ∀ i, Fintype (A i) := fun i => (R i).finite
    let P := ParentTree.join Q
    have hsum : (∑ i : Fin k, (children i).1.val) = size - 1 := hc.1
    have hlt (i : Fin k) := (hc.2.1 i).2
    let tall : Finset (Fin k) :=
      Finset.univ.filter fun i => (children i).2.1.val + 1 = height
    have hfind (i : Fin k) (hi : i ∈ tall) :
        ∃ u : A i, (Q i).level u + 1 = height := by
      obtain ⟨u, hu⟩ := (R i).level_max
      exact ⟨u, hu ▸ (Finset.mem_filter.mp hi).2⟩
    have hlevelMax : ∃ v, P.level v = height := by
      by_cases hz : height = 0
      · exact ⟨P.root, ((P.level_zero P.root).mpr rfl).trans hz.symm⟩
      · have hT : 1 ≤ tall.card := by
          have hh := hc.2.2.1
          cases center
          · exact hh.resolve_left hz
          · exact Nat.le_trans (by decide : 1 ≤ 2) hh
        obtain ⟨i, hi⟩ := Finset.one_le_card.mp hT
        obtain ⟨u, hu⟩ := hfind i hi
        exact ⟨.inr ⟨i, u⟩, hu⟩
    have hdegRoot : P.finalDegree center P.root = k + parentEdges center := by
      simpa [P] using ParentTree.join_finalDegree_root Q center
    have hdegInternal (i : Fin k) (v : A i) :
        P.finalDegree center (.inr ⟨i, v⟩) = (Q i).finalDegree false v :=
      ParentTree.join_finalDegree_inr Q center i v
    refine ⟨⟨Unit ⊕ Sigma A, inferInstance, P, ?_, ?_, hlevelMax, ?_, ?_, ?_, ?_⟩⟩
    · have hcs (i : Fin k) : Fintype.card (A i) = (children i).1.val := (R i).card_eq
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, hcs]
      omega
    · rintro (_ | ⟨i, v⟩)
      · exact Nat.zero_le _
      · have hv := (R i).level_le v
        change (Q i).level v + 1 ≤ height
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hv (hlt i))
    · intro he
      have ht : 2 ≤ tall.card := by simpa [he] using hc.2.2.1
      have hnon : tall.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp ht
      obtain ⟨i, hi, j, hj, hij⟩ := hnon
      obtain ⟨u, hu⟩ := hfind i hi
      obtain ⟨v, hv⟩ := hfind j hj
      refine ⟨.inr ⟨i, u⟩, .inr ⟨j, v⟩, hu, hv, ?_⟩
      rw [ParentTree.join_dist_branches Q i j hij u v, hu, hv]
    · rintro (u0 | ⟨i, v⟩)
      · cases u0
        change P.finalDegree center P.root ≤ delta
        rw [hdegRoot]
        exact hd.2
      · rw [hdegInternal]
        exact (R i).degree_le v
    · have hr : reached = ((k + parentEdges center == delta) ||
          (List.ofFn fun i : Fin k => (children i).2.2).any id) := hc.2.2.2
      rw [hr]
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_ofFn, id_eq]
      constructor
      · rintro (h | ⟨v, ⟨i, he⟩, hv⟩)
        · exact ⟨P.root, hdegRoot.trans h⟩
        · obtain ⟨x, hx⟩ := (R i).degree_eq.mp (he.trans hv)
          exact ⟨.inr ⟨i, x⟩, (hdegInternal i x).trans hx⟩
      · rintro ⟨u0 | ⟨i, v⟩, h⟩
        · cases u0
          left
          change P.finalDegree center P.root = delta at h
          rwa [hdegRoot] at h
        · right
          exact ⟨_, ⟨i, rfl⟩, (R i).degree_eq.mpr ⟨v, (hdegInternal i v).symm.trans h⟩⟩
    · simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, PUnit.default_eq_unit]
      change rootCost radius (depth + P.level P.root) (P.finalDegree center P.root) a b +
        (∑ i : Fin k, ∑ v : A i, rootCost radius (depth + P.level (.inr ⟨i, v⟩))
          (P.finalDegree center (.inr ⟨i, v⟩)) a b) =
          rootCost radius depth (k + parentEdges center) a b + ∑ i, values i
      rw [(P.level_zero P.root).mpr rfl, add_zero, hdegRoot]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hl (v : A i) : P.level (.inr ⟨i, v⟩) = (Q i).level v + 1 := rfl
      simp only [hl, hdegInternal]
      convert (R i).cost_eq using 1
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      change depth + ((Q i).level v + 1) = depth + 1 + (Q i).level v
      omega


end MinimumDEI

namespace MinimumDEI
open SimpleGraph

namespace ParentTree

variable {A B : Type*} (L : ParentTree A) (R : ParentTree B) [DecidableEq B]

def joinEdge : ParentTree (A ⊕ B) where
  root := Sum.inl L.root
  level := Sum.elim L.level (fun v => R.level v + 1)
  level_zero := by
    rintro (v | v)
    · simpa using L.level_zero v
    · simp
  parent := Sum.elim (Sum.inl ∘ L.parent) (fun v =>
    if v = R.root then Sum.inl L.root else Sum.inr (R.parent v))
  parent_step := by
    rintro (v | v) hv
    · exact L.parent_step v (fun h => hv (congrArg Sum.inl h))
    · by_cases hr : v = R.root
      · have hl := (L.level_zero L.root).mpr rfl
        have hh := (R.level_zero R.root).mpr rfl
        simp [hr, hl, hh]
      · simp [hr, R.parent_step v hr]

theorem joinEdge_adj_inl (u v : A) :
    (joinEdge L R).graph.Adj (.inl u) (.inl v) ↔ L.graph.Adj u v := by
  simp [graph, joinEdge]

theorem joinEdge_adj_inr (u v : B) :
    (joinEdge L R).graph.Adj (.inr u) (.inr v) ↔ R.graph.Adj u v := by
  change (((Sum.inr u : A ⊕ B) ≠ Sum.inl L.root ∧
      (if u = R.root then Sum.inl L.root else Sum.inr (R.parent u)) = Sum.inr v) ∨
    ((Sum.inr v : A ⊕ B) ≠ Sum.inl L.root ∧
      (if v = R.root then Sum.inl L.root else Sum.inr (R.parent v)) = Sum.inr u)) ↔ _
  by_cases hu : u = R.root <;> by_cases hv : v = R.root <;> simp [graph, hu, hv]

theorem joinEdge_adj_cross (u : A) (v : B) :
    (joinEdge L R).graph.Adj (.inl u) (.inr v) ↔ u = L.root ∧ v = R.root := by
  change (((Sum.inl u : A ⊕ B) ≠ Sum.inl L.root ∧ Sum.inl (L.parent u) = Sum.inr v) ∨
    ((Sum.inr v : A ⊕ B) ≠ Sum.inl L.root ∧
      (if v = R.root then Sum.inl L.root else Sum.inr (R.parent v)) = Sum.inl u)) ↔ _
  by_cases hv : v = R.root <;> simp [hv, eq_comm]

private def rightHom : R.graph →g (joinEdge L R).graph where
  toFun := Sum.inr
  map_rel' := (joinEdge_adj_inr L R _ _).mpr

theorem joinEdge_dist_right_root (v : B) :
    (joinEdge L R).graph.dist (.inr R.root) (.inr v) = R.level v := by
  have hRoot : (joinEdge L R).graph.dist (.inl L.root) (.inr R.root) = 1 :=
    dist_eq_one_iff_adj.mpr ((joinEdge_adj_cross L R L.root R.root).mpr ⟨rfl, rfl⟩)
  have hTot : (joinEdge L R).graph.dist (.inl L.root) (.inr v) = R.level v + 1 :=
    (joinEdge L R).dist_root_level (.inr v)
  have hTri := (joinEdge L R).connected.dist_triangle (u := Sum.inl L.root)
    (v := Sum.inr R.root) (w := Sum.inr v)
  rw [hRoot, hTot] at hTri
  obtain ⟨p, hp⟩ := R.exists_walk v
  have hUp := (joinEdge L R).graph.dist_le (p.map (rightHom L R))
  rw [Walk.length_map, hp] at hUp
  change (joinEdge L R).graph.dist (.inr R.root) (.inr v) ≤ R.level v at hUp
  omega

private def edgeLevel : A ⊕ B → ℤ :=
  Sum.elim (fun u => -((L.level u : ℤ))) (fun v => (R.level v : ℤ) + 1)

theorem joinEdge_dist_cross (u : A) (v : B) :
    (joinEdge L R).graph.dist (.inl u) (.inr v) = L.level u + R.level v + 1 := by
  let P := joinEdge L R
  have hlo := dist_lower_of_potential P.connected (edgeLevel L R) (by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hh := (joinEdge_adj_inl L R x y).mp h
        rcases hh with ⟨hx, he⟩ | ⟨hy, he⟩
        · have hd := L.parent_step x hx
          rw [he] at hd
          dsimp [edgeLevel]
          rw [abs_of_nonpos (by omega)]
          omega
        · have hd := L.parent_step y hy
          rw [he] at hd
          dsimp [edgeLevel]
          rw [abs_of_nonneg (by omega)]
          omega
      | inr y =>
        obtain ⟨hx, hy⟩ := (joinEdge_adj_cross L R x y).mp h
        have h1 := (L.level_zero x).mpr hx
        have h2 := (R.level_zero y).mpr hy
        norm_num [edgeLevel, h1, h2]
    | inr x =>
      cases y with
      | inl y =>
        have h' : (joinEdge L R).graph.Adj (Sum.inr x) (Sum.inl y) := h
        obtain ⟨hy, hx⟩ := (joinEdge_adj_cross L R y x).mp h'.symm
        have h1 := (L.level_zero y).mpr hy
        have h2 := (R.level_zero x).mpr hx
        norm_num [edgeLevel, h1, h2]
      | inr y =>
        have hh := (joinEdge_adj_inr L R x y).mp h
        rcases hh with ⟨hx, he⟩ | ⟨hy, he⟩
        · have hd := R.parent_step x hx
          rw [he] at hd
          dsimp [edgeLevel]
          rw [abs_of_nonneg (by omega)]
          omega
        · have hd := R.parent_step y hy
          rw [he] at hd
          dsimp [edgeLevel]
          rw [abs_of_nonpos (by omega)]
          omega) (Sum.inl u) (Sum.inr v)
  dsimp [edgeLevel, P] at hlo
  rw [abs_of_nonpos (by omega)] at hlo
  have hhi := P.connected.dist_triangle (u := Sum.inl u) (v := Sum.inl L.root) (w := Sum.inr v)
  change P.graph.dist (Sum.inl u) (Sum.inr v) ≤
    P.graph.dist (Sum.inl u) P.root + P.graph.dist P.root (Sum.inr v) at hhi
  rw [P.graph.dist_comm (u := Sum.inl u) (v := P.root), P.dist_root_level, P.dist_root_level] at hhi
  change (joinEdge L R).graph.dist (.inl u) (.inr v) ≤ L.level u + (R.level v + 1) at hhi
  omega

private noncomputable def leftNeighbors (u : A) :
    ((joinEdge L R).graph.neighborSet (.inl u)) ≃
      L.graph.neighborSet u ⊕ {_unit : Unit // u = L.root} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨w | w, hw⟩
    · exact .inl ⟨w, (joinEdge_adj_inl L R u w).mp hw⟩
    · exact .inr ⟨(), ((joinEdge_adj_cross L R u w).mp hw).1⟩
  · rintro (⟨w, hw⟩ | ⟨_, hu⟩)
    · exact ⟨.inl w, (joinEdge_adj_inl L R u w).mpr hw⟩
    · exact ⟨.inr R.root, (joinEdge_adj_cross L R u R.root).mpr ⟨hu, rfl⟩⟩
  · rintro ⟨w | w, hw⟩
    · exact Subtype.ext rfl
    · exact Subtype.ext (congrArg Sum.inr ((joinEdge_adj_cross L R u w).mp hw).2.symm)
  · rintro (w | ⟨w, hw⟩)
    · rfl
    · cases w
      rfl

private noncomputable def rightNeighbors (v : B) :
    ((joinEdge L R).graph.neighborSet (.inr v)) ≃
      R.graph.neighborSet v ⊕ {_unit : Unit // v = R.root} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨w | w, hw⟩
    · have h : (joinEdge L R).graph.Adj (Sum.inr v) (Sum.inl w) := hw
      exact .inr ⟨(), ((joinEdge_adj_cross L R w v).mp h.symm).2⟩
    · exact .inl ⟨w, (joinEdge_adj_inr L R v w).mp hw⟩
  · rintro (⟨w, hw⟩ | ⟨_, hv⟩)
    · exact ⟨.inr w, (joinEdge_adj_inr L R v w).mpr hw⟩
    · exact ⟨.inl L.root, ((joinEdge_adj_cross L R L.root v).mpr ⟨rfl, hv⟩).symm⟩
  · rintro ⟨w | w, hw⟩
    · have h : (joinEdge L R).graph.Adj (Sum.inr v) (Sum.inl w) := hw
      exact Subtype.ext (congrArg Sum.inl ((joinEdge_adj_cross L R w v).mp h.symm).1.symm)
    · exact Subtype.ext rfl
  · rintro (w | ⟨w, hw⟩)
    · rfl
    · cases w
      rfl

private theorem natCard_unit_if {p : Prop} [Decidable p] :
    Nat.card {_unit : Unit // p} = if p then 1 else 0 := by
  by_cases h : p
  · simp [h]
  · let : IsEmpty {_unit : Unit // p} := ⟨fun u => h u.2⟩
    simp [h]

theorem joinEdge_degree_inl [Finite A] [Finite B] (u : A) :
    TreeDegree (joinEdge L R).graph (.inl u) = L.finalDegree false u := by
  classical
  unfold TreeDegree finalDegree
  simp only [parentEdges, Bool.false_eq_true, ite_false]
  simp only [TreeDegree, ← Nat.card_coe_set_eq]
  rw [Nat.card_congr (leftNeighbors L R u), Nat.card_sum, natCard_unit_if]

theorem joinEdge_degree_inr [Finite A] [Finite B] (v : B) :
    TreeDegree (joinEdge L R).graph (.inr v) = R.finalDegree false v := by
  classical
  unfold TreeDegree finalDegree
  simp only [parentEdges, Bool.false_eq_true, ite_false]
  simp only [TreeDegree, ← Nat.card_coe_set_eq]
  rw [Nat.card_congr (rightNeighbors L R v), Nat.card_sum, natCard_unit_if]
  split <;> simp_all

end ParentTree
end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem natEccent_eq_of_max [Finite V] (hc : G.Connected) (u : V) (m : ℕ)
    (upper : ∀ v, G.dist u v ≤ m) (hit : ∃ v, G.dist u v = m) :
    (G.eccent u).toNat = m := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  obtain ⟨w, hw⟩ := hit
  rw [← hv, ← (hc u v).coe_dist_eq_edist, ENat.toNat_natCast]
  refine le_antisymm (upper v) ?_
  have h := G.edist_le_eccent (u := u) (v := w)
  rw [← hv, ← (hc u w).coe_dist_eq_edist, ← (hc u v).coe_dist_eq_edist, hw] at h
  exact_mod_cast h

private theorem even_realized_eccent {n delta r : ℕ} {a b cost : ℝ}
    (B : RealizedBranch delta r n r 0 true true a b cost) (v : B.Vert) :
    (B.tree.graph.eccent v).toNat = r + B.tree.level v := by
  let : Fintype B.Vert := B.finite
  let P := B.tree
  have ht : P.graph.IsTree := P.graph_isTree
  obtain ⟨x, y, hx, hy, hxy⟩ := B.level_separated rfl
  have hdmax (v w : B.Vert) : P.graph.dist v w ≤ P.level v + P.level w := by
    have h := P.connected.dist_triangle (u := v) (v := P.root) (w := w)
    rwa [P.graph.dist_comm (u := v) (v := P.root), P.dist_root_level, P.dist_root_level] at h
  have hD : P.graph.dist x y = P.graph.diam := by
    let : Nonempty B.Vert := ⟨P.root⟩
    obtain ⟨u, w, hd⟩ := P.graph.exists_dist_eq_diam
    have h1 := hdmax u w
    have h2 := B.level_le u
    have h3 := B.level_le w
    have h4 := P.graph.dist_le_diam (connected_iff_ediam_ne_top.mp ht.connected) (u := x) (v := y)
    change P.level u ≤ r at h2
    change P.level w ≤ r at h3
    change P.graph.dist x y = r + r at hxy
    omega
  obtain ⟨q, hq, hlen⟩ := P.connected.exists_path_of_dist x y
  have hrd : P.graph.diam = 2 * r := by
    change P.graph.dist x y = r + r at hxy
    omega
  have hd := hlen.trans hD
  have hx' : P.graph.dist x P.root = r := by
    rw [P.graph.dist_comm, P.dist_root_level]
    exact hx
  have hy' : P.graph.dist P.root y = r := P.dist_root_level y |>.trans hy
  obtain ⟨s, hs, hsl⟩ := P.connected.exists_path_of_dist x P.root
  obtain ⟨t, ht', htl⟩ := P.connected.exists_path_of_dist P.root y
  have happ : (s.append t).length = P.graph.dist x y := by
    rw [Walk.length_append, hsl, htl, hx', hy', hxy]
  have hq' : q = s.append t :=
    (ht.existsUnique_path _ _).unique hq ((s.append t).isPath_of_length_eq_dist happ)
  have hmid : q.getVert r = P.root := by
    have hslen := hsl.trans hx'
    calc
      q.getVert r = (s.append t).getVert s.length := by rw [hq', hslen]
      _ = P.root := by simp [Walk.getVert_append]
  rw [even_diametral_center ht hq hd hrd, hmid, P.graph.dist_comm, P.dist_root_level]

private theorem odd_realized_eccent {A B : Type*} [Finite A] [Finite B] [DecidableEq B]
    (L : ParentTree A) (R : ParentTree B) {r : ℕ}
    (hL : ∀ v, L.level v ≤ r) (hR : ∀ v, R.level v ≤ r)
    (hL' : ∃ v, L.level v = r) (hR' : ∃ v, R.level v = r) :
    ∀ v : A ⊕ B, ((L.joinEdge R).graph.eccent v).toNat =
      r + 1 + Sum.elim L.level R.level v := by
  let P := L.joinEdge R
  have hl (x : A) : P.graph.dist (Sum.inl L.root) (Sum.inl x) = L.level x :=
    P.dist_root_level _
  have hr (x : B) : P.graph.dist (Sum.inr R.root) (Sum.inr x) = R.level x :=
    L.joinEdge_dist_right_root R x
  have hcross (x : A) (y : B) : P.graph.dist (Sum.inl x) (Sum.inr y) =
      L.level x + R.level y + 1 := L.joinEdge_dist_cross R x y
  rintro (u | u)
  · apply natEccent_eq_of_max P.connected
    · rintro (v | v)
      · have h := P.connected.dist_triangle (u := Sum.inl u) (v := Sum.inl L.root) (w := Sum.inl v)
        rw [P.graph.dist_comm (u := Sum.inl u) (v := Sum.inl L.root), hl, hl] at h
        have hh := hL v
        dsimp
        omega
      · rw [hcross]
        have hh := hR v
        dsimp
        omega
    · obtain ⟨v, hv⟩ := hR'
      exact ⟨Sum.inr v, by rw [hcross, hv]; simp; omega⟩
  · apply natEccent_eq_of_max P.connected
    · rintro (v | v)
      · rw [P.graph.dist_comm (u := Sum.inr u) (v := Sum.inl v), hcross]
        have hh := hL v
        dsimp
        omega
      · have h := P.connected.dist_triangle (u := Sum.inr u) (v := Sum.inr R.root) (w := Sum.inr v)
        rw [P.graph.dist_comm (u := Sum.inr u) (v := Sum.inr R.root), hr, hr] at h
        have hh := hR v
        dsimp
        omega
    · obtain ⟨v, hv⟩ := hL'
      exact ⟨Sum.inl v, by rw [P.graph.dist_comm (u := Sum.inr u) (v := Sum.inl v), hcross, hv]; simp; omega⟩

private theorem iso_edist {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (hc : G.Connected) (v w : V) : G.edist v w = H.edist (e v) (e w) := by
  have hH := e.connected_iff.mp hc
  rw [← (hc v w).coe_dist_eq_edist, ← (hH (e v) (e w)).coe_dist_eq_edist]
  congr 1
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (e v) (e w)
    have h := G.dist_le (p.map e.symm.toHom)
    simpa [hp] using h
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v w
    have h := H.dist_le (p.map e.toHom)
    simpa [hp] using h

private theorem iso_eccent {W : Type*} {H : SimpleGraph W} (e : G ≃g H)
    (hc : G.Connected) (v : V) : G.eccent v = H.eccent (e v) := by
  simp only [eccent, iso_edist e hc]
  exact e.toEquiv.iSup_comp

theorem label_tree [Fintype V] {n delta : ℕ} {a b cost : ℝ} (G : SimpleGraph V)
    (hT : G.IsTree) (hn : Fintype.card V = n)
    (hdegree : ∀ v, TreeDegree G v ≤ delta) (hmax : ∃ v, TreeDegree G v = delta)
    (hcost : (∑ v : V, rootCost 0 ((G.eccent v).toNat) (TreeDegree G v) a b) = cost) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta ∧ index T a b = cost := by
  let e := Fintype.equivFinOfCardEq hn
  let T := G.map e
  let classicalAdj : DecidableRel T.Adj := fun u v => Classical.propDecidable _
  let i : G ≃g T := Iso.map e G
  have hd (v : V) : TreeDegree G v = T.degree (i v) := by
    unfold TreeDegree
    rw [← Nat.card_coe_set_eq, Nat.card_congr (i.mapNeighborSet v),
      Nat.card_coe_set_eq, T.ncard_neighborSet]
  have hmax' : T.maxDegree = delta := by
    apply le_antisymm
    · apply T.maxDegree_le_of_forall_degree_le
      intro v
      obtain ⟨u, rfl⟩ := i.toEquiv.surjective v
      exact (hd u).symm.trans_le (hdegree u)
    · obtain ⟨v, hv⟩ := hmax
      rw [← hv, hd]
      exact T.degree_le_maxDegree _
  refine ⟨T, i.isTree_iff.mp hT, ?_, ?_⟩
  · exact (congrArg (fun d : DecidableRel T.Adj => @maxDegree (Fin n) T _ d)
      (Subsingleton.elim _ classicalAdj)).symm.trans hmax'
  · rw [← hcost]
    unfold index
    exact (Fintype.sum_equiv i.toEquiv _ _ (fun v => by
      rw [rootCost, zero_add, iso_eccent i hT.connected]
      congr 2
      apply congrArg (fun d : ℕ => (d : ℝ))
      change TreeDegree G v = @degree (Fin n) T (i v) _
      exact (hd v).trans (congrArg (fun inst => @degree (Fin n) T (i v) inst)
        (Subsingleton.elim _ _)))).symm

theorem tree_of_centerWitness {n delta : ℕ} {a b cost : ℝ}
    (h : CenterWitness n delta a b cost) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta ∧ index T a b = cost := by
  obtain ⟨r, hr, he | ⟨size, hs, left, right, hf, x, y, hx, hy, rfl⟩⟩ := h
  · let B := Classical.choice (realize_branch he)
    let : Fintype B.Vert := B.finite
    have hd (v : B.Vert) : B.tree.finalDegree true v = TreeDegree B.tree.graph v := by
      simp [ParentTree.finalDegree, parentEdges]
    refine label_tree B.tree.graph B.tree.graph_isTree B.card_eq
      (fun v => hd v ▸ B.degree_le v) ?_ ?_
    · obtain ⟨v, hv⟩ := B.degree_eq.mp rfl
      exact ⟨v, (hd v).symm.trans hv⟩
    · refine Eq.trans ?_ B.cost_eq
      apply Finset.sum_congr rfl
      intro v _
      simp [rootCost, hd, even_realized_eccent B v]
  · let L := Classical.choice (realize_branch hx)
    let R := Classical.choice (realize_branch hy)
    let : Fintype L.Vert := L.finite
    let : Fintype R.Vert := R.finite
    let P := L.tree.joinEdge R.tree
    have hl (v : L.Vert) : TreeDegree P.graph (.inl v) = L.tree.finalDegree false v :=
      L.tree.joinEdge_degree_inl R.tree v
    have hh (v : R.Vert) : TreeDegree P.graph (.inr v) = R.tree.finalDegree false v :=
      L.tree.joinEdge_degree_inr R.tree v
    have hcard : Fintype.card (L.Vert ⊕ R.Vert) = n := by
      rw [Fintype.card_sum, L.card_eq, R.card_eq]
      have h := (Finset.mem_Icc.mp hs).2
      omega
    have hE := odd_realized_eccent L.tree R.tree L.level_le R.level_le L.level_max R.level_max
    have hr' : r - 1 + 1 = r := by
      have h := (Finset.mem_Icc.mp hr).1
      omega
    refine label_tree P.graph P.graph_isTree hcard ?_ ?_ ?_
    · rintro (v | v)
      · rw [hl]
        exact L.degree_le v
      · rw [hh]
        exact R.degree_le v
    · rcases (Bool.or_eq_true (a := left) (b := right)).mp hf with hl' | hr'
      · obtain ⟨v, hv⟩ := L.degree_eq.mp hl'
        exact ⟨.inl v, (hl v).trans hv⟩
      · obtain ⟨v, hv⟩ := R.degree_eq.mp hr'
        exact ⟨.inr v, (hh v).trans hv⟩
    · rw [Fintype.sum_sum_type]
      apply congrArg₂ (· + ·)
      all_goals first | refine Eq.trans ?_ L.cost_eq | refine Eq.trans ?_ R.cost_eq
      · apply Finset.sum_congr rfl
        intro v _
        rw [hl]
        have he := hE (.inl v)
        change (P.graph.eccent (.inl v)).toNat = r - 1 + 1 + L.tree.level v at he
        simp [rootCost, he, hr']
      · apply Finset.sum_congr rfl
        intro v _
        rw [hh]
        have he := hE (.inr v)
        change (P.graph.eccent (.inr v)).toNat = r - 1 + 1 + R.tree.level v at he
        simp [rootCost, he, hr']


end MinimumDEI

namespace MinimumDEI
open SimpleGraph

private def broom {n delta : ℕ} (hn : 0 < n) (hdelta : 0 < delta) :
    ParentTree (Fin n) where
  root := ⟨0, hn⟩
  level v := if v.val = 0 then 0 else max 1 (v.val + 1 - delta)
  level_zero := by
    intro v
    by_cases hv : v.val = 0
    · simpa [hv] using (Fin.ext hv : v = ⟨0, hn⟩)
    · have hne : v ≠ (⟨0, hn⟩ : Fin n) := fun h => hv (congrArg Fin.val h)
      simp [hv, hne]
  parent v := if v.val ≤ delta then ⟨0, hn⟩ else ⟨v.val - 1, by omega⟩
  parent_step := by
    intro v hv
    have hne : v.val ≠ 0 := fun h => hv (Fin.ext h)
    by_cases hd : v.val ≤ delta
    · simp [hd, hne]
      omega
    · have h2 : v.val - 1 ≠ 0 := by omega
      simp [hd, hne, h2]
      omega

private noncomputable def broomChildren {n delta : ℕ} (hn : 0 < n) (hdelta : 0 < delta)
    (hlim : delta < n) :
    Children (broom hn hdelta).graph (broom hn hdelta).root (broom hn hdelta).root ≃ Fin delta := by
  let P := broom hn hdelta
  have hc (v : Fin n) : Child P.graph P.root P.root v ↔ 0 < v.val ∧ v.val ≤ delta := by
    rw [ParentTree.child_iff]
    have hne : v ≠ P.root ↔ 0 < v.val := by
      constructor
      · intro h
        apply Nat.pos_of_ne_zero
        exact fun hz => h (Fin.ext hz)
      · intro h he
        have hz := congrArg Fin.val he
        change v.val = 0 at hz
        omega
    rw [hne]
    by_cases hd : v.val ≤ delta
    · simp [P, broom, hd]
    · have hh : 0 < v.val - 1 := by omega
      have ih : (⟨v.val - 1, by omega⟩ : Fin n) ≠ P.root := fun e => by
        have hz := congrArg Fin.val e
        change v.val - 1 = 0 at hz
        omega
      simp [P, broom, hd, show v.val - 1 ≠ 0 by omega, Fin.ext_iff]
  refine ⟨fun v => ⟨v.val.val - 1, by have h := (hc _).mp v.2; omega⟩,
    fun i => by
      have hi := i.isLt
      let v : Fin n := ⟨i.val + 1, by omega⟩
      exact ⟨v, (hc v).mpr ⟨by change 0 < i.val + 1; omega,
        by change i.val + 1 ≤ delta; omega⟩⟩, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    apply Fin.ext
    have hp := ((hc _).mp v.2).1
    change v.val.val - 1 + 1 = v.val.val
    omega
  · intro i
    apply Fin.ext
    change i.val + 1 - 1 = i.val
    omega

private theorem broomChildren_subsingleton {n delta : ℕ} (hn : 0 < n) (hdelta : 0 < delta)
    (x : Fin n) (hx : x ≠ (broom hn hdelta).root) :
    Subsingleton (Children (broom hn hdelta).graph (broom hn hdelta).root x) := by
  let P := broom hn hdelta
  have hstep (v : Children P.graph P.root x) : v.val.val - 1 = x.val := by
    have hp := (ParentTree.child_iff.mp v.2).2
    have hd : ¬ v.val.val ≤ delta := by
      intro h
      exact hx (hp.symm.trans (by simp [P, broom, h]))
    have hh := congrArg Fin.val hp
    simpa [P, broom, hd] using hh
  refine ⟨fun u v => Subtype.ext (Fin.ext ?_)⟩
  have hu := hstep u
  have hv := hstep v
  have hxu : 0 < x.val := by
    apply Nat.pos_of_ne_zero
    exact fun hz => hx (Fin.ext hz)
  omega

open scoped Classical in
theorem exists_tree_maxDegree {n delta : ℕ} (hn : 2 ≤ n)
    (hdelta : 1 ≤ delta) (hlim : delta ≤ n - 1) (hm : n = 2 ∨ 2 ≤ delta) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta := by
  have hn' : 0 < n := by omega
  let P := broom hn' hdelta
  let G := P.graph
  have hT : G.IsTree := P.graph_isTree
  have hdroot : TreeDegree G P.root = delta := by
    change (G.neighborSet P.root).ncard = delta
    rw [degree_eq_card_children hT P.root P.root, ite_eq_left (by rfl), add_zero,
      Nat.card_congr (broomChildren hn' hdelta (by omega)), Nat.card_fin]
  have hdegree (v : Fin n) : TreeDegree G v ≤ delta := by
    by_cases hv : v = P.root
    · simpa [hv] using hdroot.le
    · change (G.neighborSet v).ncard ≤ delta
      rw [degree_eq_card_children hT P.root v, ite_eq_right hv]
      rcases hm with ht | ht
      · have h := G.degree_lt_card_verts v
        rw [Fintype.card_fin, ← G.ncard_neighborSet] at h
        rw [degree_eq_card_children hT P.root v, ite_eq_right hv] at h
        omega
      · let : Subsingleton (Children G P.root v) := broomChildren_subsingleton hn' hdelta v hv
        have hh : Nat.card (Children G P.root v) ≤ 1 := by
          let : Fintype (Children G P.root v) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card]
          exact (Fintype.card_le_one_iff_subsingleton (α := Children G P.root v)).mpr ‹_›
        omega
  refine ⟨G, hT, ?_⟩
  apply le_antisymm
  · exact G.maxDegree_le_of_forall_degree_le delta
      (fun v => (G.ncard_neighborSet v).symm.trans_le (hdegree v))
  · exact (hdroot.symm.trans (G.ncard_neighborSet P.root)).trans_le (G.degree_le_maxDegree P.root)

end MinimumDEI
