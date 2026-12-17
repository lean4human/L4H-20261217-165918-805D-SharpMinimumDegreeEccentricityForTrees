import Target
import MinimumDEI.TreeConstruction

open MinimumDEI

/-- The recurrence computes the exact minimum and realizes it on a tree. -/
theorem wishpool_solution : wishpool_target_prop := by
  intro n delta a b hn hdelta hlim hm _ _
  obtain ⟨S, hS, hSD⟩ := exists_tree_maxDegree hn hdelta hlim hm
  obtain ⟨value, hvalue, _⟩ :=
    minimum_le_center_witness (centerWitness_of_tree hn a b S hS hSD)
  refine ⟨value, hvalue, ?_, tree_of_centerWitness (minimum_has_center_witness hvalue)⟩
  intro T hT hTD
  obtain ⟨least, hleast, hle⟩ :=
    minimum_le_center_witness (centerWitness_of_tree hn a b T hT hTD)
  exact (Option.some.inj (hvalue.symm.trans hleast)) ▸ hle
