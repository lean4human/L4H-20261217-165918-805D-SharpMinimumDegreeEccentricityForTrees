import Mathlib

open scoped BigOperators Classical

noncomputable def MinimumDEI.index {n : ℕ} (T : SimpleGraph (Fin n)) (a b : ℝ) : ℝ :=
  ∑ v : Fin n, Real.rpow (T.degree v : ℝ) a * Real.rpow ((T.eccent v).toNat : ℝ) b

noncomputable def MinimumDEI.best (entries : List (Option ℝ)) : Option ℝ :=
  entries.foldl (fun best entry =>
    match best, entry with
    | some x, some y => some (min x y)
    | none, entry => entry
    | best, none => best) none

noncomputable def MinimumDEI.add (left right : Option ℝ) : Option ℝ :=
  match left, right with
  | some x, some y => some (x + y)
  | _, _ => none

noncomputable def MinimumDEI.branch (delta radius : ℕ) (a b : ℝ) :
    ℕ → ℕ → ℕ → ℕ → Bool → Bool → Option ℝ
  | 0, _, _, _, _, _ => none
  | fuel + 1, size, height, depth, reached, vertexCenter =>
      if size = 0 ∨ fuel < height then none else
      let parentEdges : ℕ := if vertexCenter then 0 else 1
      let childCounts := (Finset.range (delta + 1)).toList
      MinimumDEI.best (childCounts.map fun k =>
        let degree := k + parentEdges
        if degree = 0 ∨ delta < degree then none else
        let states := (Finset.univ :
          Finset (Fin k → Fin (size + 1) × Fin (height + 1) × Bool)).toList
        MinimumDEI.best (states.map fun children =>
          let childSize := fun i : Fin k => (children i).1.val
          let childHeight := fun i : Fin k => (children i).2.1.val
          let childReached := fun i : Fin k => (children i).2.2
          let tallest := (Finset.univ.filter fun i : Fin k => childHeight i + 1 = height).card
          if (∑ i : Fin k, childSize i) = size - 1 ∧
              (∀ i : Fin k, 0 < childSize i ∧ childHeight i < height) ∧
              (if vertexCenter then 2 ≤ tallest else height = 0 ∨ 1 ≤ tallest) ∧
              reached = (decide (degree = delta) ||
                decide (0 < (Finset.univ.filter fun i : Fin k => childReached i = true).card)) then
            let rootCost := Real.rpow (degree : ℝ) a * Real.rpow ((radius + depth : ℕ) : ℝ) b
            (List.ofFn fun i : Fin k =>
              MinimumDEI.branch delta radius a b fuel (childSize i) (childHeight i) (depth + 1)
                (childReached i) false).foldl MinimumDEI.add (some rootCost)
          else none))

noncomputable def MinimumDEI.minimum (n delta : ℕ) (a b : ℝ) : Option ℝ :=
  let radii := (Finset.Icc 1 (n - 1)).toList
  let flags : List (Bool × Bool) := [(true, true), (true, false), (false, true)]
  MinimumDEI.best (radii.map fun radius =>
    let even := MinimumDEI.branch delta radius a b n n radius 0 true true
    let sizes := (Finset.Icc 1 (n - 1)).toList
    let odd := MinimumDEI.best (sizes.map fun size =>
      MinimumDEI.best (flags.map fun flags =>
        MinimumDEI.add
          (MinimumDEI.branch delta radius a b n size (radius - 1) 0 flags.1 false)
          (MinimumDEI.branch delta radius a b n (n - size) (radius - 1) 0 flags.2 false)))
    MinimumDEI.best [even, odd])

def wishpool_target_prop : Prop :=
  ∀ (n delta : ℕ) (a b : ℝ), 2 ≤ n → 1 ≤ delta → delta ≤ n - 1 →
    (n = 2 ∨ 2 ≤ delta) →
    a < 0 → 0 < b →
      ∃ value : ℝ, MinimumDEI.minimum n delta a b = some value ∧
        (∀ T : SimpleGraph (Fin n), T.IsTree → T.maxDegree = delta →
          value ≤ MinimumDEI.index T a b) ∧
        (∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = delta ∧
          MinimumDEI.index T a b = value)
