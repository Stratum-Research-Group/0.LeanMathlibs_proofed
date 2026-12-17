import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.LiftCompletion
import LargeCharacteristic.Descent.LiftPerturb
import LargeCharacteristic.Descent.LiftClassDD
import LargeCharacteristic.Descent.LiftApprox

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section ClassDD

variable {D : Type*} [CommRing D] [IsLocalRing D] {p : ℕ} [Fact p.Prime] [CharP D p]
  [CharP (ResidueField D) p] {N : ℕ} [NeZero N]

theorem invariantLift_exists_of_isClassDD (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) :
    ∃ (m e f : ℕ) (x : Fin m → D) (Y : Fin e → D) (u : Fin f → D) (w : Fin e → ℚ),
      IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  exact liftClassDD_exists hD g hg hdim

theorem invariantLift_of_sub_mem (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) {m e f : ℕ} (x₀ x : Fin m → D) (Y₀ Y : Fin e → D)
    (u₀ u : Fin f → D) (w : Fin e → ℚ)
    (hL : IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x₀ Y₀ u₀ w)
    (hx : ∀ i, x i - x₀ i ∈ maximalIdeal D * ClassDD.dIdeal D g 1)
    (hY : ∀ j, Y j - Y₀ j ∈ maximalIdeal D * ClassDD.dIdeal D g (w j))
    (hu : ∀ i, u i - u₀ i ∈ maximalIdeal D ^ 2) :
    IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  exact liftPerturb_isInvariantLift hD g x₀ x Y₀ Y u₀ u w hL hx hY hu

end ClassDD

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem invariantLift_exists_approx (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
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

theorem invariantLift_of_completion (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
    {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) (fun i => algebraMap O (Completion O) (u i)) w) :
    IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  exact isInvariantLift_of_map_completion g hg hO x Y u w hL

end Descent

end LargeCharacteristic

end
