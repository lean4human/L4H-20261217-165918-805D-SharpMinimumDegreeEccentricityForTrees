import Target

namespace MinimumDEI

private noncomputable def chooseSmaller (left right : Option ℝ) : Option ℝ :=
  match left, right with
  | some x, some y => some (min x y)
  | none, entry => entry
  | best, none => best

private theorem fold_minimum (entries : List (Option ℝ)) (start : Option ℝ) :
    let result := entries.foldl chooseSmaller start
    (∀ x : ℝ, result = some x ↔
      some x ∈ start :: entries ∧ ∀ y : ℝ, some y ∈ start :: entries → x ≤ y) ∧
    (result = none ↔ ∀ y : ℝ, some y ∉ start :: entries) := by
  induction entries generalizing start with
  | nil =>
    cases start <;> simp; grind
  | cons entry tail ih =>
    have hstep (x : ℝ) : some x ∈ chooseSmaller start entry :: tail →
        some x ∈ start :: entry :: tail := by
      cases start <;> cases entry <;> simp [chooseSmaller, min_def]; grind
    have hdom (x : ℝ) : (∀ y : ℝ, some y ∈ chooseSmaller start entry :: tail → x ≤ y) ↔
        (∀ y : ℝ, some y ∈ start :: entry :: tail → x ≤ y) := by
      cases start <;> cases entry <;> simp [chooseSmaller, and_assoc]
    have hnone : (∀ x : ℝ, some x ∉ chooseSmaller start entry :: tail) ↔
        (∀ x : ℝ, some x ∉ start :: entry :: tail) := by
      cases start <;> cases entry <;> simp [chooseSmaller]
      grind
    obtain ⟨hi, hn⟩ := ih (chooseSmaller start entry)
    refine ⟨fun x => ?_, hn.trans hnone⟩
    rw [List.foldl_cons, hi x, hdom x]
    refine ⟨fun ⟨hm, hl⟩ => ⟨hstep x hm, hl⟩, fun ⟨hm, hl⟩ => ⟨?_, hl⟩⟩
    cases start <;> cases entry <;> simp [chooseSmaller] at hm ⊢ <;> grind

/-- The option-valued minimum is attained, and it bounds every present entry. -/
theorem best_eq_some_iff (entries : List (Option ℝ)) (x : ℝ) :
    best entries = some x ↔
      some x ∈ entries ∧ ∀ y : ℝ, some y ∈ entries → x ≤ y := by
  change entries.foldl chooseSmaller none = some x ↔ _
  simpa only [List.mem_cons, Option.some_ne_none, false_or] using (fold_minimum entries none).1 x

/-- The option-valued minimum fails only when all entries are absent. -/
theorem best_eq_none_iff (entries : List (Option ℝ)) :
    best entries = none ↔ ∀ y : ℝ, some y ∉ entries := by
  change entries.foldl chooseSmaller none = none ↔ _
  simpa only [List.mem_cons, Option.some_ne_none, false_or] using (fold_minimum entries none).2


end MinimumDEI

namespace MinimumDEI

/-- Adding entries produces a sum exactly when every entry has a value. -/
theorem add_fold_eq_some {entries : List (Option ℝ)} {start result : ℝ} :
    entries.foldl add (some start) = some result ↔
      ∃ values : List ℝ, entries = values.map some ∧ result = start + values.sum := by
  have none_absorbs (xs : List (Option ℝ)) : xs.foldl add none = none := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, show add none x = none by cases x <;> rfl]
      exact ih
  induction entries generalizing start with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, by simpa using h.symm⟩
    · rintro ⟨xs, h, rfl⟩
      cases xs <;> simp_all
  | cons entry entries ih =>
    cases entry with
    | none =>
      rw [List.foldl_cons, show add (some start) none = none by rfl, none_absorbs]
      constructor
      · simp
      · rintro ⟨xs, h, _⟩
        cases xs <;> simp_all
    | some x =>
      rw [List.foldl_cons, show add (some start) (some x) = some (start + x) by rfl]
      constructor
      · intro h
        obtain ⟨xs, hx, hv⟩ := (ih (start := start + x)).mp h
        exact ⟨x :: xs, by simp [hx], by rw [hv, List.sum_cons, add_assoc]⟩
      · rintro ⟨xs, hx, hv⟩
        cases xs with
        | nil => simp at hx
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at hx
          exact (ih (start := start + x)).mpr ⟨ys, hx.2, by rw [hv, List.sum_cons, ← hx.1, add_assoc]⟩

theorem best_some_of_mem {entries : List (Option ℝ)} {x : ℝ} (h : some x ∈ entries) :
    ∃ bestValue, best entries = some bestValue ∧ bestValue ≤ x := by
  cases hentry : best entries with
  | none => exact ((best_eq_none_iff entries).mp hentry x h).elim
  | some value => exact ⟨value, rfl, ((best_eq_some_iff _ _).mp hentry).2 x h⟩


end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

/-- A finite family of available entries has the specified sum. -/
theorem add_children {k : ℕ} {entries : Fin k → Option ℝ} {start result : ℝ} :
    (List.ofFn entries).foldl add (some start) = some result ↔
      ∃ values : Fin k → ℝ, (∀ i, entries i = some (values i)) ∧ result = start + ∑ i, values i := by
  have hmap (values : Fin k → ℝ) : (List.ofFn values).map some = List.ofFn (fun i => some (values i)) := by
    apply List.ext_get
    · simp
    · intro i h₁ h₂
      simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  rw [add_fold_eq_some]
  constructor
  · rintro ⟨values, hv, hresult⟩
    have hlen : values.length = k := by
      simpa only [List.length_map, List.length_ofFn] using (congrArg List.length hv).symm
    let v (i : Fin k) := values[i.val]'(hlen.symm ▸ i.isLt)
    have hv' : List.ofFn v = values := by
      apply List.ext_get
      · simp [hlen]
      · intro i h₁ h₂
        simp only [List.get_eq_getElem, List.getElem_ofFn, v]
    have hEq : List.ofFn entries = List.ofFn (fun i => some (v i)) := by
      rw [← hmap, hv', hv]
    exact ⟨v, congrFun (List.ofFn_inj.mp hEq), by rw [hresult, ← List.sum_ofFn, hv']⟩
  · rintro ⟨values, hv, hresult⟩
    exact ⟨List.ofFn values, (congrArg List.ofFn (funext hv)).trans (hmap values).symm,
      by simpa only [List.sum_ofFn] using hresult⟩


end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

/-- The child states enumerated by a single application of the recurrence. -/
abbrev ChildStates (k size height : ℕ) := Fin k → Fin (size + 1) × Fin (height + 1) × Bool

def parentEdges (vertexCenter : Bool) : ℕ := if vertexCenter then 0 else 1

def ValidChildren {k size height : ℕ} (delta : ℕ) (reached vertexCenter : Bool)
    (children : ChildStates k size height) : Prop :=
  let childSize := fun i : Fin k => (children i).1.val
  let childHeight := fun i : Fin k => (children i).2.1.val
  let childReached := fun i : Fin k => (children i).2.2
  let tallest := (Finset.univ.filter fun i : Fin k => childHeight i + 1 = height).card
  (∑ i : Fin k, childSize i) = size - 1 ∧
    (∀ i : Fin k, 0 < childSize i ∧ childHeight i < height) ∧
    (if vertexCenter then 2 ≤ tallest else height = 0 ∨ 1 ≤ tallest) ∧
    reached = ((k + parentEdges vertexCenter == delta) ||
      (List.ofFn childReached).any (fun value => value))

noncomputable def rootCost (radius depth degree : ℕ) (a b : ℝ) : ℝ :=
  Real.rpow (degree : ℝ) a * Real.rpow ((radius + depth : ℕ) : ℝ) b

noncomputable def childrenCandidate (delta radius : ℕ) (a b : ℝ)
    (fuel depth : ℕ) (reached vertexCenter : Bool) {k size height : ℕ}
    (children : ChildStates k size height) : Option ℝ :=
  if ValidChildren delta reached vertexCenter children then
    (List.ofFn fun i => branch delta radius a b fuel (children i).1.val
      (children i).2.1.val (depth + 1) (children i).2.2 false).foldl add
      (some (rootCost radius depth (k + parentEdges vertexCenter) a b))
  else none

noncomputable def branchCandidate (delta radius : ℕ) (a b : ℝ)
    (fuel size height depth : ℕ) (reached vertexCenter : Bool) (k : ℕ) : Option ℝ :=
  if k + parentEdges vertexCenter = 0 ∨ delta < k + parentEdges vertexCenter then none
  else best ((Finset.univ : Finset (ChildStates k size height)).toList.map
    (childrenCandidate delta radius a b fuel depth reached vertexCenter))

theorem branch_succ_eq (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) :
    branch delta radius a b (fuel + 1) size height depth reached vertexCenter =
    if size = 0 ∨ fuel < height then none else
      best ((Finset.range (delta + 1)).toList.map
        (branchCandidate delta radius a b fuel size height depth reached vertexCenter)) := by
  rw [branch.eq_2]
  unfold branchCandidate childrenCandidate ValidChildren rootCost parentEdges
  split
  · rfl
  · dsimp only
    congr 1
    apply List.map_congr_left
    intro k _
    split
    · rfl
    · dsimp only

end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

def ValidDegree (delta : ℕ) (vertexCenter : Bool) (k : ℕ) : Prop :=
  0 < k + parentEdges vertexCenter ∧ k + parentEdges vertexCenter ≤ delta

def HasBranchCost (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) (cost : ℝ) : Prop :=
  ∃ (k : ℕ) (children : ChildStates k size height) (values : Fin k → ℝ),
    ValidDegree delta vertexCenter k ∧ ValidChildren delta reached vertexCenter children ∧
    (∀ i, branch delta radius a b fuel (children i).1.val (children i).2.1.val
      (depth + 1) (children i).2.2 false = some (values i)) ∧
    cost = rootCost radius depth (k + parentEdges vertexCenter) a b + ∑ i, values i

private theorem mem_child_candidates (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) (k : ℕ) (value : ℝ) :
      some value ∈ ((Finset.univ : Finset (ChildStates k size height)).toList.map
        (childrenCandidate delta radius a b fuel depth reached vertexCenter)) ↔
      ∃ (children : ChildStates k size height) (values : Fin k → ℝ),
        ValidChildren delta reached vertexCenter children ∧
        (∀ i, branch delta radius a b fuel (children i).1.val (children i).2.1.val
          (depth + 1) (children i).2.2 false = some (values i)) ∧
        value = rootCost radius depth (k + parentEdges vertexCenter) a b + ∑ i, values i := by
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨children, he⟩
    unfold childrenCandidate at he
    split at he
    · rename_i hvalid
      obtain ⟨values, hv, he'⟩ := add_children.mp he
      exact ⟨children,values,hvalid,hv,he'⟩
    · contradiction
  · rintro ⟨children, values, hvalid, hv, he⟩
    refine ⟨children,?_⟩
    unfold childrenCandidate
    rw [ite_eq_left hvalid]
    exact add_children.mpr ⟨values,hv,he⟩

private theorem validDegree_iff (delta : ℕ) (vertexCenter : Bool) (k : ℕ) : ¬ (k + parentEdges vertexCenter = 0 ∨ delta < k + parentEdges vertexCenter) ↔
      ValidDegree delta vertexCenter k := by
  unfold ValidDegree
  omega

private theorem mem_branch_candidates_le (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) (value : ℝ) :
      HasBranchCost delta radius a b fuel size height depth reached vertexCenter value →
      ∃ y, some y ∈ ((Finset.range (delta + 1)).toList.map
        (branchCandidate delta radius a b fuel size height depth reached vertexCenter)) ∧ y ≤ value := by
  rintro ⟨k,children,values,hd,hv,hvalues,hcostEq⟩
  obtain ⟨y,hy,hY⟩ := best_some_of_mem ((mem_child_candidates delta radius a b fuel size height depth reached vertexCenter k value).mpr ⟨children,values,hv,hvalues,hcostEq⟩)
  have hk : k < delta + 1 := by
    have hh := hd.2
    omega
  refine ⟨y,List.mem_map.mpr ⟨k,by simpa using hk,?_⟩,hY⟩
  unfold branchCandidate
  rw [ite_eq_right ((validDegree_iff delta vertexCenter k).mpr hd)]
  exact hy

/-- Every present allocation is considered, and the recurrence chooses the
least sum of the available child minima. -/
theorem branch_succ_some_iff (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) (cost : ℝ) :
    branch delta radius a b (fuel + 1) size height depth reached vertexCenter = some cost ↔
    size ≠ 0 ∧ height ≤ fuel ∧
    HasBranchCost delta radius a b fuel size height depth reached vertexCenter cost ∧
    ∀ value, HasBranchCost delta radius a b fuel size height depth reached vertexCenter value →
      cost ≤ value := by
  rw [branch_succ_eq]
  by_cases hbad : size = 0 ∨ fuel < height
  · rw [ite_eq_left hbad]
    constructor
    · intro h
      contradiction
    · intro h
      exact (hbad.elim h.1 (not_lt_of_ge h.2.1)).elim
  rw [ite_eq_right hbad]
  let candidates := (Finset.range (delta + 1)).toList.map
    (branchCandidate delta radius a b fuel size height depth reached vertexCenter)
  have hmem (value : ℝ) : some value ∈ candidates →
      HasBranchCost delta radius a b fuel size height depth reached vertexCenter value := by
    intro hv
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hv
    unfold branchCandidate at hk
    split at hk
    · contradiction
    · rename_i hvalid
      obtain ⟨children,values,hh,hv,he⟩ := (mem_child_candidates delta radius a b fuel size height depth reached vertexCenter k value).mp ((best_eq_some_iff _ _).mp hk).1
      exact ⟨k,children,values,(validDegree_iff delta vertexCenter k).mp hvalid,hh,hv,he⟩
  change best candidates = some cost ↔ _
  rw [best_eq_some_iff]
  constructor
  · rintro ⟨hm,hle⟩
    refine ⟨fun hz => hbad (Or.inl hz),le_of_not_gt fun hh => hbad (Or.inr hh),hmem _ hm,?_⟩
    intro y hy
    obtain ⟨z,hz,hzy⟩ := mem_branch_candidates_le delta radius a b fuel size height depth reached vertexCenter y hy
    exact (hle z hz).trans hzy
  · rintro ⟨_,_,hc,hlen⟩
    obtain ⟨z,hz,hzc⟩ := mem_branch_candidates_le delta radius a b fuel size height depth reached vertexCenter cost hc
    have hEq := le_antisymm hzc (hlen z (hmem z hz))
    exact ⟨hEq ▸ hz,fun y hy => hlen y (hmem y hy)⟩


theorem branch_some_of_cost (delta radius : ℕ) (a b : ℝ) (fuel size height depth : ℕ)
    (reached vertexCenter : Bool) (cost : ℝ) (hs : size ≠ 0) (hh : height ≤ fuel)
    (hc : HasBranchCost delta radius a b fuel size height depth reached vertexCenter cost) :
    ∃ value, branch delta radius a b (fuel + 1) size height depth reached vertexCenter = some value ∧
      value ≤ cost := by
  rw [branch_succ_eq, ite_eq_right (by omega : ¬ (size = 0 ∨ fuel < height))]
  obtain ⟨available, hm, hle⟩ := mem_branch_candidates_le delta radius a b fuel size height depth reached vertexCenter cost hc
  obtain ⟨value, hv, hbest⟩ := best_some_of_mem hm
  exact ⟨value, hv, hbest.trans hle⟩


end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

/-- A finite rooted allocation gives each vertex its degree and depth cost. -/
inductive BranchWitness (delta radius : ℕ) (a b : ℝ) :
    ℕ → ℕ → ℕ → Bool → Bool → ℝ → Prop
  | node {size height depth k : ℕ} {reached vertexCenter : Bool}
      (sizePositive : 0 < size) (degree : ValidDegree delta vertexCenter k)
      (children : ChildStates k size height)
      (valid : ValidChildren delta reached vertexCenter children)
      (values : Fin k → ℝ)
      (subtrees : ∀ i, BranchWitness delta radius a b (children i).1.val
        (children i).2.1.val (depth + 1) (children i).2.2 false (values i)) :
      BranchWitness delta radius a b size height depth reached vertexCenter
        (rootCost radius depth (k + parentEdges vertexCenter) a b + ∑ i, values i)

/-- The recurrence attains its value on a rooted allocation and bounds
every allocation whose height fits in the available fuel. -/
theorem branch_witness_spec (delta radius : ℕ) (a b : ℝ) (fuel : ℕ) :
    (∀ size height depth reached vertexCenter value,
      branch delta radius a b fuel size height depth reached vertexCenter = some value →
      BranchWitness delta radius a b size height depth reached vertexCenter value) ∧
    (∀ size height depth reached vertexCenter value, height < fuel →
      BranchWitness delta radius a b size height depth reached vertexCenter value →
      ∃ least, branch delta radius a b fuel size height depth reached vertexCenter = some least ∧
        least ≤ value) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ h => by rw [branch.eq_1] at h; contradiction,
      fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ fuel ih =>
    constructor
    · intro size height depth reached center value hValue
      obtain ⟨hs,_,⟨k,children,values,hd,hvalid,hvalues,rfl⟩,_⟩ :=
        (branch_succ_some_iff delta radius a b fuel size height depth reached center value).mp hValue
      exact .node (Nat.pos_of_ne_zero hs) hd children hvalid values
        (fun i => ih.1 _ _ _ _ _ _ (hvalues i))
    · intro size height depth reached center value hFuel hWitness
      cases hWitness with
      | @node _ _ _ k _ _ hs hd children hvalid values hSub =>
        have hchildHeight : ∀ i : Fin k, (children i).2.1.val < height := fun i => (hvalid.2.1 i).2
        have hChild (i : Fin k) :=
          ih.2 _ _ _ _ _ _ ((hchildHeight i).trans_le (Nat.lt_succ_iff.mp hFuel)) (hSub i)
        choose costs hcosts hbounds using hChild
        let cost := rootCost radius depth (k + parentEdges center) a b + ∑ i, costs i
        have hc : HasBranchCost delta radius a b fuel size height depth reached center cost :=
          ⟨k,children,costs,hd,hvalid,hcosts,rfl⟩
        obtain ⟨least,hLeast,hLe⟩ := branch_some_of_cost delta radius a b fuel size height depth
          reached center cost hs.ne' (Nat.lt_succ_iff.mp hFuel) hc
        exact ⟨least,hLeast,hLe.trans (add_le_add_right (Finset.sum_le_sum fun i _ => hbounds i) _)⟩


end MinimumDEI

open scoped BigOperators Classical

namespace MinimumDEI

/-- The unlabelled allocations of the two possible center types. -/
def CenterWitness (n delta : ℕ) (a b cost : ℝ) : Prop :=
  ∃ radius ∈ Finset.Icc 1 (n - 1),
    BranchWitness delta radius a b n radius 0 true true cost ∨
    ∃ size ∈ Finset.Icc 1 (n - 1), ∃ left right : Bool, (left || right) = true ∧
      ∃ x y : ℝ, BranchWitness delta radius a b size (radius - 1) 0 left false x ∧
        BranchWitness delta radius a b (n - size) (radius - 1) 0 right false y ∧ cost = x + y

private def centerFlags : List (Bool × Bool) := [(true, true), (true, false), (false, true)]

private noncomputable def oddCandidate (n delta radius size : ℕ) (a b : ℝ)
    (flags : Bool × Bool) : Option ℝ :=
  add (branch delta radius a b n size (radius - 1) 0 flags.1 false)
    (branch delta radius a b n (n - size) (radius - 1) 0 flags.2 false)

private noncomputable def radiusCandidate (n delta radius : ℕ) (a b : ℝ) : Option ℝ :=
  best [branch delta radius a b n n radius 0 true true,
    best ((Finset.Icc 1 (n - 1)).toList.map fun size =>
      best (centerFlags.map (oddCandidate n delta radius size a b)))]

private theorem minimum_eq (n delta : ℕ) (a b : ℝ) :
    minimum n delta a b = best ((Finset.Icc 1 (n - 1)).toList.map
      (fun radius => radiusCandidate n delta radius a b)) := rfl

private theorem flags_mem (left right : Bool) :
    (left,right) ∈ centerFlags ↔ (left || right) = true := by
  cases left <;> cases right <;> decide

private theorem oddCandidate_some_iff (n delta radius size : ℕ) (a b cost : ℝ)
    (flags : Bool × Bool) :
    oddCandidate n delta radius size a b flags = some cost ↔ ∃ x y : ℝ,
      branch delta radius a b n size (radius - 1) 0 flags.1 false = some x ∧
      branch delta radius a b n (n - size) (radius - 1) 0 flags.2 false = some y ∧ cost = x + y := by
  unfold oddCandidate
  cases branch delta radius a b n size (radius - 1) 0 flags.1 false <;>
    cases branch delta radius a b n (n - size) (radius - 1) 0 flags.2 false <;> simp [add, eq_comm]

/-- A returned global minimum comes from one of the two center decompositions. -/
theorem minimum_has_center_witness {n delta : ℕ} {a b cost : ℝ}
    (hm : minimum n delta a b = some cost) : CenterWitness n delta a b cost := by
  rw [minimum_eq] at hm
  obtain ⟨radius,hr,hval⟩ := List.mem_map.mp ((best_eq_some_iff _ _).mp hm).1
  refine ⟨radius,Finset.mem_toList.mp hr,?_⟩
  have hv := (best_eq_some_iff _ _).mp hval |>.1
  change some cost ∈ [branch delta radius a b n n radius 0 true true, _] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq_comm (a := some cost)] at hv
  rcases hv with hv | hv
  · exact Or.inl ((branch_witness_spec delta radius a b n).1 _ _ _ _ _ _ hv)
  · right
    obtain ⟨size,hs,hsize⟩ := List.mem_map.mp ((best_eq_some_iff _ _).mp hv).1
    obtain ⟨flags,hflags,hflag⟩ := List.mem_map.mp ((best_eq_some_iff _ _).mp hsize).1
    obtain ⟨x,y,hx,hy,hxy⟩ := (oddCandidate_some_iff n delta radius size a b cost flags).mp hflag
    exact ⟨size,Finset.mem_toList.mp hs,flags.1,flags.2,(flags_mem _ _).mp (by simpa using hflags),
      x,y,(branch_witness_spec delta radius a b n).1 _ _ _ _ _ _ hx,
      (branch_witness_spec delta radius a b n).1 _ _ _ _ _ _ hy,hxy⟩

/-- Any feasible center allocation supplies a present candidate no larger
than its cost, and the global minimum is bounded by that candidate. -/
theorem minimum_le_center_witness {n delta : ℕ} {a b cost : ℝ}
    (hw : CenterWitness n delta a b cost) :
    ∃ least, minimum n delta a b = some least ∧ least ≤ cost := by
  obtain ⟨radius,hr,hcenter⟩ := hw
  have hrn : radius < n := by
    have hh := (Finset.mem_Icc.mp hr)
    omega
  have hbranch := (branch_witness_spec delta radius a b n).2
  let even := branch delta radius a b n n radius 0 true true
  let odd := best ((Finset.Icc 1 (n-1)).toList.map fun s =>
    best (centerFlags.map (oddCandidate n delta radius s a b)))
  have hCandidate :
      ∃ value, radiusCandidate n delta radius a b = some value ∧ value ≤ cost := by
    rcases hcenter with hEven | ⟨size,hs,left,right,hflags,x,y,hx,hy,rfl⟩
    · obtain ⟨candidate,hc,hle⟩ := hbranch _ _ _ _ _ _ hrn hEven
      have hm : some candidate ∈ [even, odd] := by simp [even,hc]
      obtain ⟨value,hv,hvle⟩ := best_some_of_mem hm
      exact ⟨value,hv,hvle.trans hle⟩
    · obtain ⟨x',hx',hxle⟩ := hbranch _ _ _ _ _ _ (by omega) hx
      obtain ⟨y',hy',hyle⟩ := hbranch _ _ _ _ _ _ (by omega) hy
      have ho := (oddCandidate_some_iff n delta radius size a b (x'+y') (left,right)).mpr
        ⟨x',y',hx',hy',rfl⟩
      have hm : some (x'+y') ∈ centerFlags.map (oddCandidate n delta radius size a b) :=
        List.mem_map.mpr ⟨(left,right),(flags_mem _ _).mpr hflags,ho⟩
      obtain ⟨flagValue,hFlag,hfl⟩ := best_some_of_mem hm
      have hs' : some flagValue ∈ ((Finset.Icc 1 (n - 1)).toList.map fun s =>
          best (centerFlags.map (oddCandidate n delta radius s a b))) :=
        List.mem_map.mpr ⟨size,Finset.mem_toList.mpr hs,hFlag⟩
      obtain ⟨oddValue,hOdd,hOl⟩ := best_some_of_mem hs'
      have hn : some oddValue ∈ [even, odd] := by simp [odd,hOdd]
      obtain ⟨value,hv,hvle⟩ := best_some_of_mem hn
      exact ⟨value,hv,hvle.trans (hOl.trans (hfl.trans (add_le_add hxle hyle)))⟩
  obtain ⟨value,hv,hvc⟩ := hCandidate
  rw [minimum_eq]
  have hm : some value ∈ ((Finset.Icc 1 (n-1)).toList.map
      (fun r => radiusCandidate n delta r a b)) :=
    List.mem_map.mpr ⟨radius,Finset.mem_toList.mpr hr,hv⟩
  obtain ⟨least,hLeast,hle⟩ := best_some_of_mem hm
  exact ⟨least,hLeast,hle.trans hvc⟩


end MinimumDEI
