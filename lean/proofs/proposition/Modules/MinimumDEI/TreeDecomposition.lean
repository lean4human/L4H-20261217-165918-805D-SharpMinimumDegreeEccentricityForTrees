import MinimumDEI.Recurrence

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem tree_path_length {u v : V} (hG : G.IsTree) {p : G.Walk u v}
    (hp : p.IsPath) : p.length = G.dist u v := by
  obtain ⟨q, hq, hd⟩ := hG.connected.exists_path_of_dist u v
  rw [(hG.existsUnique_path u v).unique hp hq, hd]

theorem tree_dist_add_of_mem {u v w : V} (hG : G.IsTree) [DecidableEq V]
    {p : G.Walk u v} (hp : p.IsPath) (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  rw [← tree_path_length hG (hp.takeUntil hw), ← tree_path_length hG (hp.dropUntil hw),
    ← Walk.length_append, Walk.take_spec, tree_path_length hG hp]

private theorem first_hit {u v : V} (p : G.Walk u v) (S : Set V) (hv : v ∈ S) :
    ∃ w, ∃ pre : G.Walk u w, ∃ post : G.Walk w v,
      p = pre.append post ∧ w ∈ S ∧ ∀ z ∈ pre.support.dropLast, z ∉ S := by
  classical
  induction p with
  | @nil y => exact ⟨y, .nil, .nil, rfl, hv, by simp⟩
  | @cons u z v adj tail ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, .nil, .cons adj tail, rfl, hu, by simp⟩
    · obtain ⟨w, pre, post, ht, hw, hpre⟩ := ih hv
      refine ⟨w, .cons adj pre, post, by simp [ht], hw, ?_⟩
      intro y hy
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil pre.support_ne_nil] at hy
      rcases List.mem_cons.mp hy with he | he
      · exact he ▸ hu
      · exact hpre y he

theorem subpath_between_mem [DecidableEq V] {a b w x : V} {q : G.Walk a b}
    (hq : q.IsPath) (hw : w ∈ q.support) (hx : x ∈ q.support) :
    ∃ s : G.Walk w x, s.IsPath ∧ s.support ⊆ q.support := by
  by_cases hx' : x ∈ (q.dropUntil w hw).support
  · exact ⟨_, (hq.dropUntil hw).takeUntil hx',
      fun _ hy => Walk.support_dropUntil_subset_support _ hw
        (Walk.support_takeUntil_subset_support _ hx' hy)⟩
  · have hxp : x ∈ (q.takeUntil w hw).reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      rw [← q.take_spec hw, Walk.support_append, List.mem_append] at hx
      exact hx.resolve_right (fun h => hx' (List.mem_of_mem_tail h))
    refine ⟨_, (hq.takeUntil hw).reverse.takeUntil hxp, ?_⟩
    intro y hy
    have hym := Walk.support_takeUntil_subset_support _ hxp hy
    rw [Walk.support_reverse, List.mem_reverse] at hym
    exact Walk.support_takeUntil_subset_support _ hw hym

theorem tree_path_attachment [DecidableEq V] {a b : V} (hG : G.IsTree)
    {q : G.Walk a b} (hq : q.IsPath) (u : V) :
    ∃ w ∈ q.support, ∀ x ∈ q.support, G.dist u x = G.dist u w + G.dist w x := by
  obtain ⟨p, hp, _⟩ := hG.connected.exists_path_of_dist u a
  obtain ⟨w, pre, post, h, hw, hd⟩ :=
    first_hit p {y | y ∈ q.support} q.start_mem_support
  have hpre : pre.IsPath := (h ▸ hp : (pre.append post).IsPath).of_append_left
  refine ⟨w, hw, fun x hx => ?_⟩
  obtain ⟨s, hs, hsub⟩ := subpath_between_mem hq hw hx
  have hps : (pre.append s).IsPath := by
    refine (Walk.isPath_append' _ _).2 ⟨hpre.dropLast, hs, ?_⟩
    exact List.disjoint_left.mpr fun y hy hy' => hd y hy (hsub hy')
  rw [← tree_path_length hG hps, Walk.length_append, tree_path_length hG hpre,
    tree_path_length hG hs]

theorem tree_dist_getVert {a b : V} (hG : G.IsTree) {q : G.Walk a b}
    (hq : q.IsPath) {i : ℕ} (hi : i ≤ q.length) :
    G.dist a (q.getVert i) = i := by
  rw [← tree_path_length hG (hq.take i), Walk.take_length, min_eq_left hi]

theorem tree_dist_getVert_pair {a b : V} (hG : G.IsTree) {q : G.Walk a b}
    (hq : q.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ q.length) :
    G.dist (q.getVert i) (q.getVert j) = j - i := by
  classical
  have hm : q.getVert i ∈ (q.take j).support := by
    rw [Walk.support_take, Walk.getVert_eq_support_getElem q (hij.trans hj)]
    have hi' : i < (q.support.take (j + 1)).length := by
      simp [List.length_take, Walk.length_support]; omega
    rw [← List.getElem_take (h := hi')]
    exact List.getElem_mem hi'
  have h := tree_dist_add_of_mem hG (hq.take j) hm
  rw [tree_dist_getVert hG hq (hij.trans hj), tree_dist_getVert hG hq hj] at h
  omega

theorem tree_path_coordinate [DecidableEq V] {a b w : V} (hG : G.IsTree)
    {q : G.Walk a b} (hq : q.IsPath) (hw : w ∈ q.support) :
    ∃ j ≤ G.dist a b, q.getVert j = w ∧ G.dist a w = j ∧
      G.dist w b = G.dist a b - j := by
  obtain ⟨j, hjw, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hlen := tree_path_length hG hq
  have hj' := tree_dist_getVert hG hq hj
  rw [hjw] at hj'
  have hadd := tree_dist_add_of_mem hG hq hw
  exact ⟨j, by omega, hjw, hj', by omega⟩

theorem tree_eccent_eq_max_diametral [Finite V] {a b : V} (hG : G.IsTree)
    (hd : G.dist a b = G.diam) (u : V) :
    (G.eccent u).toNat = max (G.dist u a) (G.dist u b) := by
  classical
  let : Nonempty V := ⟨a⟩
  have hdmax : ∀ y z, G.dist y z ≤ G.dist a b := fun y z =>
    hd ▸ G.dist_le_diam (connected_iff_ediam_ne_top.mp hG.connected)
  obtain ⟨q, hq, hlen⟩ := hG.connected.exists_path_of_dist a b
  obtain ⟨w, hw, huw⟩ := tree_path_attachment hG hq u
  obtain ⟨j, hj, hjw, haj, hjb⟩ := tree_path_coordinate hG hq hw
  have Hua := huw a q.start_mem_support
  have Hub := huw b q.end_mem_support
  rw [G.dist_comm (u := w) (v := a), haj] at Hua
  rw [hjb] at Hub
  obtain ⟨x, hx⟩ := G.exists_edist_eq_eccent_of_finite u
  rw [← hx, ← (hG.connected u x).coe_dist_eq_edist, ENat.toNat_natCast]
  apply le_antisymm
  · obtain ⟨y, hy, hxy⟩ := tree_path_attachment hG hq x
    obtain ⟨k, hk, hky, hak, hkb⟩ := tree_path_coordinate hG hq hy
    have Hxa := hxy a q.start_mem_support
    have Hxb := hxy b q.end_mem_support
    rw [G.dist_comm (u := y) (v := a), hak] at Hxa
    rw [hkb] at Hxb
    have hxDa := hdmax x a
    have hxDb := hdmax x b
    have hux := hG.connected.dist_triangle (u := u) (v := w) (w := x)
    have hwx := hG.connected.dist_triangle (u := w) (v := y) (w := x)
    rw [G.dist_comm (u := y) (v := x)] at hwx
    rcases le_total j k with hjk | hkj
    · have hwy := tree_dist_getVert_pair hG hq hjk (by omega)
      rw [hjw, hky] at hwy
      omega
    · have hyw := tree_dist_getVert_pair hG hq hkj (by omega)
      rw [hky, hjw, G.dist_comm (u := y) (v := w)] at hyw
      omega
  · apply max_le
    · have h := G.edist_le_eccent (u := u) (v := a)
      rw [← hx, ← (hG.connected u a).coe_dist_eq_edist,
        ← (hG.connected u x).coe_dist_eq_edist] at h
      exact_mod_cast h
    · have h := G.edist_le_eccent (u := u) (v := b)
      rw [← hx, ← (hG.connected u b).coe_dist_eq_edist,
        ← (hG.connected u x).coe_dist_eq_edist] at h
      exact_mod_cast h

end MinimumDEI

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem tree_dist_getVert_symm {a b : V} (hG : G.IsTree) {q : G.Walk a b}
    (hq : q.IsPath) {i j : ℕ} (hi : i ≤ q.length) (hj : j ≤ q.length) :
    G.dist (q.getVert i) (q.getVert j) = max i j - min i j := by
  rcases le_total i j with hij | hji
  · simpa [max_eq_right hij, min_eq_left hij] using tree_dist_getVert_pair hG hq hij hj
  · rw [G.dist_comm]
    simpa [max_eq_left hji, min_eq_right hji] using tree_dist_getVert_pair hG hq hji hi

theorem even_diametral_center [Finite V] {a b : V} (hG : G.IsTree)
    {q : G.Walk a b} (hq : q.IsPath) (hd : q.length = G.diam)
    {r : ℕ} (hr : G.diam = 2 * r) :
    ∀ u : V, (G.eccent u).toNat = r + G.dist u (q.getVert r) := by
  classical
  intro u
  have hab := (tree_path_length hG hq).symm.trans hd
  have hlen := hd.trans hr
  obtain ⟨w, hw, huw⟩ := tree_path_attachment hG hq u
  obtain ⟨j, hj, hjw, haj, hjb⟩ := tree_path_coordinate hG hq hw
  have ha := huw a q.start_mem_support
  have hb := huw b q.end_mem_support
  have hc := huw (q.getVert r) (q.getVert_mem_support r)
  have hdist := tree_dist_getVert_symm hG hq (i := j) (j := r) (by omega) (by omega)
  rw [hjw] at hdist
  rw [G.dist_comm (u := w) (v := a), haj] at ha
  rw [hjb] at hb
  rw [hdist] at hc
  rw [tree_eccent_eq_max_diametral hG hab, ha, hb, hc]
  omega

theorem odd_diametral_center [Finite V] {a b : V} (hG : G.IsTree)
    {q : G.Walk a b} (hq : q.IsPath) (hd : q.length = G.diam)
    {r : ℕ} (hr : G.diam = 2 * r + 1) :
    G.Adj (q.getVert r) (q.getVert (r + 1)) ∧
    ∀ u : V, (G.eccent u).toNat = r + 1 +
      min (G.dist u (q.getVert r)) (G.dist u (q.getVert (r + 1))) := by
  classical
  have hab := (tree_path_length hG hq).symm.trans hd
  have hlen := hd.trans hr
  refine ⟨q.adj_getVert_succ (by omega), fun u => ?_⟩
  obtain ⟨w, hw, huw⟩ := tree_path_attachment hG hq u
  obtain ⟨j, hj, hjw, haj, hjb⟩ := tree_path_coordinate hG hq hw
  have ha := huw a q.start_mem_support
  have hb := huw b q.end_mem_support
  have hc := huw (q.getVert r) (q.getVert_mem_support r)
  have hd' := huw (q.getVert (r + 1)) (q.getVert_mem_support (r + 1))
  have hdist := tree_dist_getVert_symm hG hq (i := j) (j := r) (by omega) (by omega)
  have hdist' := tree_dist_getVert_symm hG hq (i := j) (j := r + 1) (by omega) (by omega)
  rw [hjw] at hdist hdist'
  rw [G.dist_comm (u := w) (v := a), haj] at ha
  rw [hjb] at hb
  rw [hdist] at hc
  rw [hdist'] at hd'
  rw [tree_eccent_eq_max_diametral hG hab, ha, hb, hc, hd']
  omega


end MinimumDEI

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def rootPath (hG : G.IsTree) (r x : V) : G.Walk r x :=
  (hG.existsUnique_path r x).exists.choose

theorem rootPath_isPath (hG : G.IsTree) (r x : V) :
    (rootPath hG r x).IsPath :=
  (hG.existsUnique_path r x).exists.choose_spec

theorem rootPath_length (hG : G.IsTree) (r x : V) :
    (rootPath hG r x).length = G.dist r x :=
  tree_path_length hG (rootPath_isPath hG r x)

def Ancestor (hG : G.IsTree) (r x y : V) : Prop :=
  x ∈ (rootPath hG r y).support

def Child (G : SimpleGraph V) (r x y : V) : Prop :=
  G.Adj x y ∧ G.dist r y = G.dist r x + 1

theorem ancestor_refl (hG : G.IsTree) (r x : V) : Ancestor hG r x x :=
  (rootPath hG r x).end_mem_support

theorem root_ancestor (hG : G.IsTree) (r x : V) : Ancestor hG r r x :=
  (rootPath hG r x).start_mem_support

theorem depth_ancestor (hG : G.IsTree) {r x y : V} (h : Ancestor hG r x y) :
    G.dist r x + G.dist x y = G.dist r y := by
  classical
  exact tree_dist_add_of_mem hG (rootPath_isPath hG r y) h

theorem rootPath_takeUntil (hG : G.IsTree) [DecidableEq V] {r x y : V}
    (h : Ancestor hG r x y) :
    (rootPath hG r y).takeUntil x h = rootPath hG r x :=
  (hG.existsUnique_path r x).unique ((rootPath_isPath hG r y).takeUntil h)
    (rootPath_isPath hG r x)

theorem ancestor_trans (hG : G.IsTree) {r x y z : V} (hxy : Ancestor hG r x y)
    (hyz : Ancestor hG r y z) : Ancestor hG r x z := by
  classical
  have hh := rootPath_takeUntil hG hyz
  exact Walk.support_takeUntil_subset_support _ hyz (hh ▸ hxy)

theorem child_path_concat (hG : G.IsTree) {r x y : V} (hy : Child G r x y) :
    rootPath hG r y = (rootPath hG r x).concat hy.1 := by
  have hnot : y ∉ (rootPath hG r x).support := by
    intro h
    have hle := depth_ancestor hG (r := r) (x := y) (y := x) h
    have hstep := hy.2
    omega
  exact (hG.existsUnique_path r y).unique (rootPath_isPath hG r y)
    ((rootPath_isPath hG r x).concat hnot hy.1)

theorem child_ancestor (hG : G.IsTree) {r x y : V} (hy : Child G r x y) :
    Ancestor hG r x y := by
  unfold Ancestor
  rw [child_path_concat hG hy]
  exact (rootPath hG r x).support_subset_support_concat _ (rootPath hG r x).end_mem_support

private theorem ancestor_at_depth (hG : G.IsTree) {r x y : V}
    (h : Ancestor hG r x y) : (rootPath hG r y).getVert (G.dist r x) = x := by
  classical
  rw [← rootPath_length hG r x, ← rootPath_takeUntil hG h]
  exact Walk.getVert_length_takeUntil h

theorem ancestor_eq_of_depth_eq (hG : G.IsTree) {r x y z : V} (hx : Ancestor hG r x z)
    (hy : Ancestor hG r y z) (h : G.dist r x = G.dist r y) : x = y := by
  rw [← ancestor_at_depth hG hx, h, ancestor_at_depth hG hy]

theorem existsUnique_parent (hG : G.IsTree) {r y : V} (hy : y ≠ r) :
    ∃! x, Child G r x y := by
  let p := rootPath hG r y
  have hp : ¬ p.Nil := Walk.not_nil_of_ne hy.symm
  let x := p.penultimate
  have hadj : G.Adj x y := p.adj_penultimate hp
  have hd : G.dist r x + 1 = G.dist r y := by
    have hen : p.length - 1 ≤ p.length := Nat.sub_le _ _
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp
    have h := tree_dist_getVert hG (rootPath_isPath hG r y) hen
    change G.dist r x = p.length - 1 at h
    have hl := rootPath_length hG r y
    change p.length = G.dist r y at hl
    omega
  refine ⟨x, ⟨hadj, hd.symm⟩, fun z hz => ?_⟩
  exact ancestor_eq_of_depth_eq hG (child_ancestor hG hz)
    (child_ancestor hG ⟨hadj, hd.symm⟩) (by have hstep := hz.2; omega)

theorem descendant_child (hG : G.IsTree) {r x z : V} (h : Ancestor hG r x z)
    (hne : x ≠ z) : ∃! y, Child G r x y ∧ Ancestor hG r y z := by
  let p := rootPath hG r z
  have hd := depth_ancestor hG h
  have hpos := hG.connected.pos_dist_of_ne hne
  have hl : p.length = G.dist r z := rootPath_length hG r z
  have hi : G.dist r x < p.length := by omega
  let y := p.getVert (G.dist r x + 1)
  have hy : Ancestor hG r y z := p.getVert_mem_support _
  have hi' : G.dist r x + 1 ≤ p.length := hi
  have hyDepth : G.dist r y = G.dist r x + 1 :=
    tree_dist_getVert hG (rootPath_isPath hG r z) hi'
  have hxy : G.Adj x y := by
    have ha := p.adj_getVert_succ hi
    change G.Adj ((rootPath hG r z).getVert (G.dist r x)) y at ha
    rwa [ancestor_at_depth hG h] at ha
  refine ⟨y, ⟨⟨hxy, hyDepth⟩, hy⟩, ?_⟩
  intro w hw
  exact ancestor_eq_of_depth_eq hG hw.2 hy (hw.1.2.trans hyDepth.symm)


end MinimumDEI

open scoped BigOperators

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

abbrev Descendants (hG : G.IsTree) (r x : V) := {z // Ancestor hG r x z}
abbrev Children (G : SimpleGraph V) (r x : V) := {y // Child G r x y}

/-- The descendants consist of the vertex and the disjoint descendant sets of its children. -/
noncomputable def descEquiv (hG : G.IsTree) (r x : V) :
    (Unit ⊕ Σ y : Children G r x, Descendants hG r y.1) ≃ Descendants hG r x :=
  Equiv.ofBijective
    (fun v => match v with
      | .inl _ => ⟨x, ancestor_refl hG r x⟩
      | .inr ⟨y, z⟩ => ⟨z, ancestor_trans hG (child_ancestor hG y.2) z.2⟩) <| by
    have hne (y : Children G r x) (z : Descendants hG r y.1) : z.1 ≠ x := by
      intro he
      have h1 := depth_ancestor hG z.2
      have h2 := y.2.2
      rw [he] at h1
      omega
    constructor
    · intro u v h
      cases u with
      | inl u =>
        cases v with
        | inl v => simp
        | inr v =>
          exact (hne v.1 v.2 (Subtype.ext_iff.mp h).symm).elim
      | inr u =>
        cases v with
        | inl v =>
          exact (hne u.1 u.2 (Subtype.ext_iff.mp h)).elim
        | inr v =>
          have hu : u.2.val = v.2.val := Subtype.ext_iff.mp h
          obtain ⟨y, hy, huy⟩ := descendant_child hG
            (ancestor_trans hG (child_ancestor hG u.1.2) u.2.2) (hne u.1 u.2).symm
          have he : u.1 = v.1 := Subtype.ext
            ((huy _ ⟨u.1.2, u.2.2⟩).trans ((huy _ ⟨v.1.2, hu.symm ▸ v.2.2⟩).symm))
          obtain ⟨i, xu⟩ := u
          obtain ⟨j, xv⟩ := v
          change i = j at he
          subst j
          exact congrArg Sum.inr (congrArg (Sigma.mk i) (Subtype.ext hu))
    · intro z
      by_cases h : z.val = x
      · exact ⟨.inl (), Subtype.ext h.symm⟩
      · obtain ⟨y, hy, _⟩ := descendant_child hG z.2 (Ne.symm h)
        exact ⟨.inr ⟨⟨y, hy.1⟩, ⟨z, hy.2⟩⟩, Subtype.ext rfl⟩

private lemma adj_child_or_parent (hG : G.IsTree) {r x y : V} (hxy : G.Adj x y) :
    Child G r x y ∨ Child G r y x := by
  rcases hG.dist_eq_dist_add_one_of_adj r hxy with hdown | hup
  · exact Or.inr ⟨hxy.symm, hdown⟩
  · exact Or.inl ⟨hxy, hup⟩

theorem degree_eq_card_children [Finite V] [DecidableEq V] (hG : G.IsTree) (r x : V) :
    (G.neighborSet x).ncard = Nat.card (Children G r x) + (if x = r then 0 else 1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let down : Finset V := Finset.univ.filter (fun y => Child G r x y)
  let up : Finset V := Finset.univ.filter (fun y => Child G r y x)
  have hd : down.card = Nat.card (Children G r x) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe down]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => by simp [down])
  have hu : up.card = (if x = r then 0 else 1) := by
    by_cases hx : x = r
    · have hu0 : up = ∅ := by
        ext y
        simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
        exact iff_false_intro fun h => by simpa [hx] using h.2
      simp [hu0, hx]
    · obtain ⟨y, hy, huniq⟩ := existsUnique_parent hG hx
      have hu1 : up = {y} := by
        ext z
        simp only [up, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hz => huniq z hz, fun hz => hz.symm ▸ hy⟩
      simp [hu1, hx]
  have hdis : Disjoint down up := by
    refine Finset.disjoint_left.mpr fun y hyu hyd => ?_
    have h1 := (Finset.mem_filter.mp hyu).2.2
    have h2 := (Finset.mem_filter.mp hyd).2.2
    omega
  have heq : G.neighborFinset x = down ∪ up := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_union, down, up, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_child_or_parent hG, fun h => h.elim And.left (fun h => h.1.symm)⟩
  rw [G.ncard_neighborSet, ← G.card_neighborFinset_eq_degree, heq,
    Finset.card_union_of_disjoint hdis, hd, hu]

end MinimumDEI

open scoped BigOperators

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def subtreeHeight [Finite V] (hG : G.IsTree) (r x : V) : ℕ := by
  classical
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  exact (Finset.univ.image fun z : Descendants hG r x => G.dist x z.val).sup id

theorem dist_le_subtreeHeight [Finite V] (hG : G.IsTree) {r x z : V}
    (h : Ancestor hG r x z) : G.dist x z ≤ subtreeHeight hG r x := by
  classical
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  unfold subtreeHeight
  apply Finset.le_sup (f := id)
  exact Finset.mem_image.mpr ⟨⟨z, h⟩, Finset.mem_univ _, rfl⟩

theorem exists_subtreeHeight_vertex [Finite V] (hG : G.IsTree) (r x : V) :
    ∃ z, Ancestor hG r x z ∧ G.dist x z = subtreeHeight hG r x := by
  classical
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  have hne : (Finset.univ.image fun z : Descendants hG r x => G.dist x z.val).Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨⟨x, ancestor_refl hG r x⟩, Finset.mem_univ _, rfl⟩⟩
  unfold subtreeHeight
  obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hv
  exact ⟨z, z.2, hz.trans hv'.symm⟩

theorem dist_via_child (hG : G.IsTree) {r x y z : V} (hy : Child G r x y)
    (hz : Ancestor hG r y z) : G.dist x z = G.dist y z + 1 := by
  have hstep := hy.2
  have hdist := depth_ancestor hG hz
  have hdist' := depth_ancestor hG (ancestor_trans hG (child_ancestor hG hy) hz)
  omega

theorem child_height_lt [Finite V] (hG : G.IsTree) {r x y : V} (hy : Child G r x y) :
    subtreeHeight hG r y < subtreeHeight hG r x := by
  obtain ⟨z, hz, hdz⟩ := exists_subtreeHeight_vertex hG r y
  have hmax := dist_le_subtreeHeight hG (ancestor_trans hG (child_ancestor hG hy) hz)
  have hdist := dist_via_child hG hy hz
  omega

theorem subtreeHeight_eq_zero_or_exists_child [Finite V] (hG : G.IsTree) (r x : V) :
    subtreeHeight hG r x = 0 ∨
      ∃ y, Child G r x y ∧ subtreeHeight hG r y + 1 = subtreeHeight hG r x := by
  obtain ⟨z, hz, hdz⟩ := exists_subtreeHeight_vertex hG r x
  by_cases he : x = z
  · left
    simpa [← he] using hdz.symm
  · right
    obtain ⟨y, ⟨hy, haz⟩, _⟩ := descendant_child hG hz he
    refine ⟨y, hy, ?_⟩
    have hle := dist_le_subtreeHeight hG haz
    have hb := child_height_lt hG hy
    have hdist := dist_via_child hG hy haz
    omega

end MinimumDEI

open scoped BigOperators

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable def descSum [Finite V] (hG : G.IsTree) (r x : V) (f : V → ℝ) : ℝ := by
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  exact ∑ z : Descendants hG r x, f z.val

noncomputable def indexedChildren [Finite V] (G : SimpleGraph V) (r x : V) :
    Fin (Nat.card (Children G r x)) ≃ Children G r x :=
  (Finite.equivFin _).symm

theorem desc_card_pos [Finite V] (hG : G.IsTree) (r x : V) :
    0 < Nat.card (Descendants hG r x) := by
  let : Nonempty (Descendants hG r x) := ⟨⟨x, ancestor_refl hG r x⟩⟩
  exact Nat.card_pos

theorem desc_card_eq [Finite V] (hG : G.IsTree) (r x : V) :
    Nat.card (Descendants hG r x) = 1 +
      ∑ i : Fin (Nat.card (Children G r x)),
        Nat.card (Descendants hG r (indexedChildren G r x i).val) := by
  classical
  let : Fintype (Children G r x) := Fintype.ofFinite _
  let : ∀ y : Children G r x, Fintype (Descendants hG r y.val) := fun _ => Fintype.ofFinite _
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  rw [← Nat.card_congr (descEquiv hG r x)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
  congr 1
  apply Fintype.sum_equiv (indexedChildren G r x).symm
  intro i
  simp

theorem desc_sum_eq [Finite V] (hG : G.IsTree) (r x : V) (f : V → ℝ) :
    descSum hG r x f = f x +
      ∑ i : Fin (Nat.card (Children G r x)), descSum hG r (indexedChildren G r x i).val f := by
  classical
  let : Fintype (Children G r x) := Fintype.ofFinite _
  let : ∀ y : Children G r x, Fintype (Descendants hG r y.val) := fun _ => Fintype.ofFinite _
  let : Fintype (Descendants hG r x) := Fintype.ofFinite _
  unfold descSum
  calc
    _ = ∑ z : Unit ⊕ Σ y : Children G r x, Descendants hG r y.val, f (descEquiv hG r x z).val :=
      (Fintype.sum_equiv (descEquiv hG r x) _ _ (fun _ => rfl)).symm
    _ = f x + ∑ y : Children G r x, ∑ z : Descendants hG r y.val, f z.val := by
      simp [Fintype.sum_sum_type, Fintype.sum_sigma, descEquiv, Equiv.ofBijective]
    _ = _ := by
      congr 1
      apply Fintype.sum_equiv (indexedChildren G r x).symm
      intro i
      exact congrArg (fun y : Children G r x =>
        ∑ z : Descendants hG r y.val, f z.val)
        ((indexedChildren G r x).apply_symm_apply i).symm

end MinimumDEI

open scoped BigOperators

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

noncomputable abbrev TreeDegree (G : SimpleGraph V) (v : V) := (G.neighborSet v).ncard

noncomputable def reachesDegree (hG : G.IsTree) (r x : V) (delta : ℕ) : Bool :=
  @decide (∃ z, Ancestor hG r x z ∧ TreeDegree G z = delta) (Classical.propDecidable _)

theorem reachesDegree_true (hG : G.IsTree) (r x : V) (delta : ℕ) :
    reachesDegree hG r x delta = true ↔ ∃ z, Ancestor hG r x z ∧ TreeDegree G z = delta := by
  simp [reachesDegree]

private theorem child_desc_card_le [Finite V] (hG : G.IsTree) {r x y : V}
    (hy : Child G r x y) :
    Nat.card (Descendants hG r y) ≤ Nat.card (Descendants hG r x) := by
  exact Nat.card_le_card_of_injective
    (fun z => ⟨z.val, ancestor_trans hG (child_ancestor hG hy) z.2⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : Descendants hG r x => z.val) h))

theorem rootedBranchWitness [Finite V] [DecidableEq V] (hG : G.IsTree)
    (r : V) (delta radius : ℕ) (a b : ℝ) (E : V → ℕ)
    (hdegree : ∀ v, 0 < TreeDegree G v ∧ TreeDegree G v ≤ delta) :
    ∀ x : V, ∀ depth : ℕ,
      (∀ z, Ancestor hG r x z → E z = radius + depth + G.dist x z) →
      (x = r → ∃ y z, y ≠ z ∧ Child G r x y ∧ Child G r x z ∧
        subtreeHeight hG r y + 1 = subtreeHeight hG r x ∧
        subtreeHeight hG r z + 1 = subtreeHeight hG r x) →
      BranchWitness delta radius a b (Nat.card (Descendants hG r x))
        (subtreeHeight hG r x) depth (reachesDegree hG r x delta) (decide (x = r))
        (descSum hG r x (fun z => Real.rpow (TreeDegree G z : ℝ) a * Real.rpow (E z : ℝ) b)) := by
  classical
  let f : V → ℝ := fun z => Real.rpow (TreeDegree G z : ℝ) a * Real.rpow (E z : ℝ) b
  intro x
  induction x using (measure fun x => subtreeHeight hG r x).wf.induction with
  | h x ih =>
    intro depth hE htop
    let size := Nat.card (Descendants hG r x)
    let height := subtreeHeight hG r x
    let k := Nat.card (Children G r x)
    let e : Fin k ≃ Children G r x := indexedChildren G r x
    let children : ChildStates k size height := fun i =>
      (⟨Nat.card (Descendants hG r (e i).val), Nat.lt_succ_of_le (child_desc_card_le hG (e i).2)⟩,
        ⟨subtreeHeight hG r (e i).val, (child_height_lt hG (e i).2).trans_le (Nat.le_succ _)⟩,
        reachesDegree hG r (e i).val delta)
    have hdeg : k + parentEdges (decide (x = r)) = TreeDegree G x := by
      change _ = (G.neighborSet x).ncard
      rw [degree_eq_card_children hG r x]
      by_cases h : x = r <;> simp [k, parentEdges, h]
    have hr : f x = rootCost radius depth (k + parentEdges (decide (x = r))) a b := by
      simp [f, rootCost, hdeg, hE x (ancestor_refl hG r x)]
    have hnroot (i : Fin k) : (e i).val ≠ r := by
      intro h
      have hd := (e i).2.2
      rw [h, G.dist_self] at hd
      omega
    have hvalid : ValidChildren delta (reachesDegree hG r x delta) (decide (x = r)) children := by
      unfold ValidChildren
      refine ⟨?_, ?_, ?_, ?_⟩
      · have he := desc_card_eq hG r x
        change size = 1 + ∑ i : Fin k, Nat.card (Descendants hG r (e i).val) at he
        change (∑ i : Fin k, Nat.card (Descendants hG r (e i).val)) = size - 1
        omega
      · exact fun i => ⟨desc_card_pos hG r (e i).val, child_height_lt hG (e i).2⟩
      · let tall : Finset (Fin k) := Finset.univ.filter (fun i => subtreeHeight hG r (e i).val + 1 = height)
        change (if decide (x = r) then 2 ≤ tall.card else height = 0 ∨ 1 ≤ tall.card)
        have memTall {y : V} (hy : Child G r x y) (hhy : subtreeHeight hG r y + 1 = height) :
            e.symm ⟨y, hy⟩ ∈ tall := by
          simpa [tall] using hhy
        by_cases hx : x = r
        · simp only [hx, decide_true]
          obtain ⟨y, z, hyz, hy, hz, hhy, hhz⟩ := htop hx
          exact (show tall.Nontrivial from
            ⟨_, memTall hy hhy, _, memTall hz hhz,
              fun h => hyz (Subtype.ext_iff.mp (e.symm.injective h))⟩).two_le_card
        · simp only [hx, decide_false]
          rcases subtreeHeight_eq_zero_or_exists_child hG r x with h | ⟨y, hy, hhy⟩
          · exact Or.inl h
          · exact Or.inr (Finset.one_le_card.mpr ⟨_, memTall hy hhy⟩)
      · apply Bool.eq_iff_iff.mpr
        simp only [reachesDegree_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
          List.mem_ofFn, hdeg]
        constructor
        · rintro ⟨z, hz, hd⟩
          by_cases he : x = z
          · exact Or.inl (he ▸ hd)
          · obtain ⟨y, ⟨hy, hay⟩, _⟩ := descendant_child hG hz he
            right
            refine ⟨reachesDegree hG r y delta, ⟨e.symm ⟨y, hy⟩, ?_⟩, ?_⟩
            · change reachesDegree hG r (e (e.symm ⟨y, hy⟩)).val delta = reachesDegree hG r y delta
              rw [Equiv.apply_symm_apply]
            · exact (reachesDegree_true hG r y delta).mpr ⟨z, hay, hd⟩
        · rintro (h | ⟨v, ⟨i, hi⟩, hv⟩)
          · exact ⟨x, ancestor_refl hG r x, h⟩
          · change reachesDegree hG r (e i).val delta = v at hi
            obtain ⟨z, hz, hd⟩ := (reachesDegree_true hG r (e i).val delta).mp (hi.trans hv)
            exact ⟨z, ancestor_trans hG (child_ancestor hG (e i).2) hz, hd⟩
    change BranchWitness delta radius a b size height depth _ _ (descSum hG r x f)
    rw [desc_sum_eq hG r x f, hr]
    have hd : ValidDegree delta (decide (x = r)) k := by
      unfold ValidDegree
      rw [hdeg]
      exact hdegree x
    refine BranchWitness.node (k := k) (desc_card_pos hG r x) hd
      children hvalid (fun i => descSum hG r (e i).val f) ?_
    intro i
    have hh := ih (e i).val (child_height_lt hG (e i).2) (depth + 1)
      (fun z hz => by
        have he := hE z (ancestor_trans hG (child_ancestor hG (e i).2) hz)
        have hd := dist_via_child hG (e i).2 hz
        omega) (fun h => (hnroot i h).elim)
    simpa [children, hnroot, f] using hh


end MinimumDEI

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem edge_ancestor_iff (hG : G.IsTree) {c d v : V} (hcd : G.Adj c d) :
    Ancestor hG c d v ↔ G.dist v c = G.dist v d + 1 := by
  constructor
  · intro h
    have hpath := depth_ancestor hG h
    rw [dist_eq_one_iff_adj.mpr hcd, G.dist_comm (u := c) (v := v),
      G.dist_comm (u := d) (v := v)] at hpath
    omega
  · intro h
    by_contra hn
    have hpath := tree_path_length hG ((rootPath_isPath hG c v).cons hn (h := hcd.symm))
    rw [Walk.length_cons, rootPath_length, G.dist_comm (u := c) (v := v),
      G.dist_comm (u := d) (v := v)] at hpath
    omega

theorem edge_side_partition (hG : G.IsTree) {c d : V} (hcd : G.Adj c d) (v : V) :
    Ancestor hG d c v ↔ ¬ Ancestor hG c d v := by
  rw [edge_ancestor_iff hG hcd.symm, edge_ancestor_iff hG hcd]
  have h := hG.dist_eq_dist_add_one_of_adj v hcd
  omega

theorem diam_le_card_sub_one [Fintype V] (hG : G.IsTree) :
    G.diam ≤ Fintype.card V - 1 := by
  classical
  let : Nonempty V := hG.connected.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨q, hq, hq'⟩ := hG.connected.exists_path_of_dist a b
  have hc := List.toFinset_card_of_nodup hq.support_nodup
  have hle := Finset.card_le_univ q.support.toFinset
  rw [hc, Walk.length_support, hq', hab] at hle
  omega

private theorem dist_le_nat_eccent [Finite V] (hG : G.IsTree) (u v : V) :
    G.dist u v ≤ (G.eccent u).toNat := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite u
  have h := G.edist_le_eccent (u := u) (v := v)
  rw [← hw, ← (hG.connected u v).coe_dist_eq_edist,
    ← (hG.connected u w).coe_dist_eq_edist] at h
  rw [← hw, ← (hG.connected u w).coe_dist_eq_edist, ENat.toNat_natCast]
  exact_mod_cast h

theorem center_height_even [Finite V] {a b : V} (hG : G.IsTree) {q : G.Walk a b}
    (hq : q.IsPath) (hd : q.length = G.diam) {r : ℕ} (hr : G.diam = 2 * r) (hr0 : 0 < r) :
    let c := q.getVert r
    subtreeHeight hG c c = r ∧
      ∃ y z, y ≠ z ∧ Child G c c y ∧ Child G c c z ∧
        subtreeHeight hG c y + 1 = r ∧ subtreeHeight hG c z + 1 = r := by
  classical
  let c := q.getVert r
  change subtreeHeight hG c c = r ∧ _
  have hlen := hd.trans hr
  have hab := (tree_path_length hG hq).symm.trans hlen
  have hac : G.dist a c = r := tree_dist_getVert hG hq (by omega)
  have hcb : G.dist c b = r := by
    have h := tree_dist_add_of_mem hG hq (q.getVert_mem_support r)
    change G.dist a c + G.dist c b = _ at h
    omega
  have hca : G.dist c a = r := G.dist_comm.trans hac
  have hmax (v : V) : G.dist c v ≤ r := by
    have he := even_diametral_center hG hq hd hr c
    change (G.eccent c).toNat = r + G.dist c c at he
    simpa [he] using dist_le_nat_eccent hG c v
  have hht : subtreeHeight hG c c = r := by
    obtain ⟨v, _, hv⟩ := exists_subtreeHeight_vertex hG c c
    exact le_antisymm (hv ▸ hmax v) (hca ▸ dist_le_subtreeHeight hG (root_ancestor hG c a))
  have hca' : c ≠ a := by
    intro h
    rw [h, G.dist_self] at hca
    omega
  have hcb' : c ≠ b := by
    intro h
    rw [h, G.dist_self] at hcb
    omega
  obtain ⟨y, ⟨hy, hya⟩, _⟩ := descendant_child hG (root_ancestor hG c a) hca'
  obtain ⟨z, ⟨hz, hzb⟩, _⟩ := descendant_child hG (root_ancestor hG c b) hcb'
  have hdy := dist_via_child hG hy hya
  have hdz := dist_via_child hG hz hzb
  refine ⟨hht, y, z, ?_, hy, hz, ?_, ?_⟩
  · intro he
    have h := hG.connected.dist_triangle (u := a) (v := z) (w := b)
    rw [G.dist_comm (u := a) (v := z)] at h
    rw [he] at hdy
    omega
  · change subtreeHeight hG c y + 1 = r
    have ho := child_height_lt hG hy
    have hp := dist_le_subtreeHeight hG hya
    omega
  · change subtreeHeight hG c z + 1 = r
    have ho := child_height_lt hG hz
    have hp := dist_le_subtreeHeight hG hzb
    omega

theorem side_height_odd [Finite V] {a b : V} (hG : G.IsTree) {q : G.Walk a b}
    (hq : q.IsPath) (hd : q.length = G.diam) {r : ℕ} (hr : G.diam = 2 * r + 1) :
    let c := q.getVert r
    let d := q.getVert (r + 1)
    subtreeHeight hG d c = r ∧ subtreeHeight hG c d = r := by
  classical
  let c := q.getVert r
  let d := q.getVert (r + 1)
  change subtreeHeight hG d c = r ∧ subtreeHeight hG c d = r
  have hlen := hd.trans hr
  have hac : G.dist a c = r := tree_dist_getVert hG hq (by omega)
  have had : G.dist a d = r + 1 := tree_dist_getVert hG hq (by omega)
  have hcd : G.Adj c d := q.adj_getVert_succ (by omega)
  have hcb : G.dist b c = r + 1 := by
    have h := tree_dist_add_of_mem hG hq (q.getVert_mem_support r)
    change G.dist a c + G.dist c b = G.dist a b at h
    rw [G.dist_comm (u := c) (v := b), ← tree_path_length hG hq] at h
    omega
  have hdb : G.dist b d = r := by
    have h := tree_dist_add_of_mem hG hq (q.getVert_mem_support (r + 1))
    change G.dist a d + G.dist d b = G.dist a b at h
    rw [G.dist_comm (u := d) (v := b), ← tree_path_length hG hq] at h
    omega
  have ha := (edge_ancestor_iff hG hcd.symm (v := a)).mpr (had.trans (congrArg (· + 1) hac.symm))
  have hb := (edge_ancestor_iff hG hcd (v := b)).mpr (hcb.trans (congrArg (· + 1) hdb.symm))
  constructor
  · apply le_antisymm
    · obtain ⟨x, hx, hxd⟩ := exists_subtreeHeight_vertex hG d c
      have ht := (edge_ancestor_iff hG hcd.symm).mp hx
      have hfar := tree_eccent_eq_max_diametral hG ((tree_path_length hG hq).symm.trans hd) d
      rw [G.dist_comm (u := d) (v := a), G.dist_comm (u := d) (v := b), had, hdb] at hfar
      have hdist := dist_le_nat_eccent hG d x
      rw [G.dist_comm (u := d) (v := x), ht,
        G.dist_comm (u := x) (v := c), hxd, hfar] at hdist
      omega
    · have h := dist_le_subtreeHeight hG ha
      rwa [G.dist_comm (u := c) (v := a), hac] at h
  · apply le_antisymm
    · obtain ⟨x, hx, hxd⟩ := exists_subtreeHeight_vertex hG c d
      have ht := (edge_ancestor_iff hG hcd).mp hx
      have hfar := tree_eccent_eq_max_diametral hG ((tree_path_length hG hq).symm.trans hd) c
      rw [G.dist_comm (u := c) (v := a), G.dist_comm (u := c) (v := b), hac, hcb] at hfar
      have hdist := dist_le_nat_eccent hG c x
      rw [G.dist_comm (u := c) (v := x), ht,
        G.dist_comm (u := x) (v := d), hxd, hfar] at hdist
      omega
    · have h := dist_le_subtreeHeight hG hb
      rwa [G.dist_comm (u := d) (v := b), hdb] at h

end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private noncomputable def allDescendants (hG : G.IsTree) (c : V) :
    Descendants hG c c ≃ V :=
  ⟨Subtype.val, fun v => ⟨v, root_ancestor hG c v⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩

private noncomputable def sidesEquiv (hG : G.IsTree) {c d : V} (hcd : G.Adj c d) :
    (Descendants hG d c ⊕ Descendants hG c d) ≃ V := by
  classical
  refine ⟨Sum.elim Subtype.val Subtype.val, ?_, ?_, ?_⟩
  · intro v
    exact if hv : Ancestor hG c d v then .inr ⟨v, hv⟩
      else .inl ⟨v, (edge_side_partition hG hcd v).mpr hv⟩
  · intro v
    cases v with
    | inl v =>
      have hv := (edge_side_partition hG hcd v.val).mp v.2
      simp [hv]
    | inr v => simp [v.2]
  · intro v
    by_cases h : Ancestor hG c d v <;> simp [h]

private theorem treeDegree_eq [Fintype V] [DecidableRel G.Adj] (v : V) :
    TreeDegree G v = G.degree v := by
  exact G.ncard_neighborSet v

theorem centerWitness_of_tree {n delta : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hΔ : T.maxDegree = delta) :
    CenterWitness n delta a b (index T a b) := by
  let E := fun v => (T.eccent v).toNat
  let f := fun v => Real.rpow (TreeDegree T v : ℝ) a * Real.rpow (E v : ℝ) b
  have hsum : index T a b = ∑ v : Fin n, f v := by
    unfold index
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (fun d : ℕ => Real.rpow (d : ℝ) a * Real.rpow (E v : ℝ) b)
      (treeDegree_eq v).symm
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let : Nonempty (Fin n) := hT.connected.nonempty
  have hdegree (v : Fin n) : 0 < TreeDegree T v ∧ TreeDegree T v ≤ delta := by
    rw [treeDegree_eq]
    exact ⟨hT.connected.preconnected.minDegree_pos_of_nontrivial.trans_le (T.minDegree_le_degree v),
      hΔ ▸ T.degree_le_maxDegree v⟩
  obtain ⟨w, hw⟩ := T.exists_maximal_degree_vertex
  have hw' : TreeDegree T w = delta := (treeDegree_eq w).trans (hw.symm.trans hΔ)
  have hdmax := diam_le_card_sub_one hT
  rw [Fintype.card_fin] at hdmax
  have hdpos : 0 < T.diam :=
    Nat.pos_of_ne_zero (connected_iff_diam_ne_zero.mp hT.connected)
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist u v
  have hd := hlen.trans huv
  let r := T.diam / 2
  have hrs : T.diam = 2 * r ∨ T.diam = 2 * r + 1 := by
    dsimp [r]
    omega
  rcases hrs with he | ho
  · let c := q.getVert r
    have hr : r ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr0 : 0 < r := by omega
    have ⟨hht, ht⟩ := center_height_even hT hq hd he hr0
    change subtreeHeight hT c c = r at hht
    have hTop : c = c → ∃ y z, y ≠ z ∧ Child T c c y ∧ Child T c c z ∧
        subtreeHeight hT c y + 1 = subtreeHeight hT c c ∧
        subtreeHeight hT c z + 1 = subtreeHeight hT c c := by
      intro _
      rw [hht]
      exact ht
    have hecc : ∀ z, Ancestor hT c c z → E z = r + 0 + T.dist c z := by
      intro z _
      simpa [E, c, T.dist_comm (u := z) (v := c)] using even_diametral_center hT hq hd he z
    have hbranch := rootedBranchWitness hT c delta r a b E hdegree c 0 hecc hTop
    have hsize : Nat.card (Descendants hT c c) = n := by
      rw [Nat.card_congr (allDescendants hT c), Nat.card_eq_fintype_card, Fintype.card_fin]
    have hreach := (reachesDegree_true hT c c delta).mpr ⟨w, root_ancestor hT c w, hw'⟩
    have hcost : descSum hT c c f = index T a b := by
      rw [hsum]
      unfold descSum
      let : Fintype (Descendants hT c c) := Fintype.ofFinite _
      exact Fintype.sum_equiv (allDescendants hT c) (fun z => f z.val) f (fun _ => rfl)
    change BranchWitness delta r a b _ _ _ _ _ (descSum hT c c f) at hbranch
    rw [hsize, hht, hreach, hcost] at hbranch
    exact ⟨r, hr, Or.inl (by simpa using hbranch)⟩
  · let c := q.getVert r
    let d := q.getVert (r + 1)
    have ⟨hcd, hecc⟩ := odd_diametral_center hT hq hd ho
    change T.Adj c d at hcd
    have hr : r + 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ⟨hc, hdd⟩ := side_height_odd hT hq hd ho
    change subtreeHeight hT d c = r at hc
    change subtreeHeight hT c d = r at hdd
    have hleft : ∀ z, Ancestor hT d c z → E z = r + 1 + 0 + T.dist c z := by
      intro z hz
      have hh := (edge_ancestor_iff hT hcd.symm).mp hz
      have h := hecc z
      change E z = r + 1 + min (T.dist z c) (T.dist z d) at h
      rw [min_eq_left (by omega), T.dist_comm (u := z) (v := c)] at h
      simpa using h
    have hright : ∀ z, Ancestor hT c d z → E z = r + 1 + 0 + T.dist d z := by
      intro z hz
      have hh := (edge_ancestor_iff hT hcd).mp hz
      have h := hecc z
      change E z = r + 1 + min (T.dist z c) (T.dist z d) at h
      rw [min_eq_right (by omega), T.dist_comm (u := z) (v := d)] at h
      simpa using h
    have hl := rootedBranchWitness hT d delta (r + 1) a b E hdegree c 0 hleft
      (fun h => (hcd.ne h).elim)
    have hh := rootedBranchWitness hT c delta (r + 1) a b E hdegree d 0 hright
      (fun h => (hcd.ne h.symm).elim)
    let A := Descendants hT d c
    let B := Descendants hT c d
    let s := Nat.card A
    let : Fintype A := Fintype.ofFinite _
    let : Fintype B := Fintype.ofFinite _
    have hA : 0 < s := desc_card_pos hT d c
    have hB : 0 < Nat.card B := desc_card_pos hT c d
    have hsize : s + Nat.card B = n := by
      have h := Nat.card_congr (sidesEquiv hT hcd)
      simpa [s, A, B, Nat.card_eq_fintype_card, Fintype.card_sum] using h
    have hrightSize : Nat.card B = n - s := by omega
    have hs : s ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hflags : (reachesDegree hT d c delta || reachesDegree hT c d delta) = true := by
      rw [Bool.or_eq_true, reachesDegree_true, reachesDegree_true]
      by_cases hwR : Ancestor hT c d w
      · exact Or.inr ⟨w, hwR, hw'⟩
      · exact Or.inl ⟨w, (edge_side_partition hT hcd w).mpr hwR, hw'⟩
    have hcost : index T a b = descSum hT d c f + descSum hT c d f := by
      rw [hsum]
      unfold descSum
      let : Fintype (Descendants hT d c) := Fintype.ofFinite _
      let : Fintype (Descendants hT c d) := Fintype.ofFinite _
      simpa [Fintype.sum_sum_type, sidesEquiv] using
        (Fintype.sum_equiv (sidesEquiv hT hcd) (fun z => f (sidesEquiv hT hcd z)) f
          (fun _ => rfl)).symm
    refine ⟨r + 1, hr, Or.inr ⟨s, hs, _, _, hflags, _, _, ?_, ?_, hcost⟩⟩
    · change BranchWitness delta (r + 1) a b s _ 0 _ _ (descSum hT d c f) at hl
      simpa [hc, hcd.ne] using hl
    · change BranchWitness delta (r + 1) a b (Nat.card B) _ 0 _ _ (descSum hT c d f) at hh
      rw [hrightSize, hdd] at hh
      simpa [hcd.ne.symm] using hh


end MinimumDEI
