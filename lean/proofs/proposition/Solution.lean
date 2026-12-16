import Target
import Erdos111Strict

open scoped Cardinal

universe u

private theorem strict_proof : wishpool_target_prop.{u} := by
  intro ε hε
  obtain ⟨V, G, hcard, hdelete⟩ := Erdos111.exists_strict_bipartization.{u} ε hε
  refine ⟨V, G, ?_, hdelete⟩
  have hEq : erdos111ChromaticCardinal G = SimpleGraph.chromaticCardinal G := by
    unfold erdos111ChromaticCardinal SimpleGraph.chromaticCardinal
    congr 1
    ext κ
    constructor
    · rintro ⟨α, heq, hc⟩
      exact ⟨α, heq, hc⟩
    · rintro ⟨α, heq, hc⟩
      exact ⟨α, heq, hc⟩
  rw [hEq, hcard]

theorem wishpool_solution : wishpool_target_prop := strict_proof
