import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.LiftParts
import LargeCharacteristic.Descent.LiftApprox
import LargeCharacteristic.Excellent.Descent.LiftCompletion

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem invariantLift_exists_approx (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x₀ : Fin m → Completion O) (Y₀ : Fin e → Completion O)
    (u₀ : Fin f → Completion O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) x₀ Y₀ u₀ w) :
    ∃ (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O),
      (∀ i, algebraMap O (Completion O) (x i) - x₀ i ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g 1) ∧
      (∀ j, algebraMap O (Completion O) (Y j) - Y₀ j ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g (w j)) ∧
      (∀ i, algebraMap O (Completion O) (u i) - u₀ i ∈ maximalIdeal (Completion O) ^ 2) := by
  exact liftApprox_exists g hdesc x₀ Y₀ u₀ w hL

theorem invariantLift_of_completion (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
    {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) (fun i => algebraMap O (Completion O) (u i)) w) :
    IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  exact isInvariantLift_of_map_completion g hg hO x Y u w hL

end Descent

end LargeCharacteristic.Excellent

end
