import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

universe u

theorem jacobianMinorNormLe (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : JacobianMinorNormLe Λ p κ red s t φ := by
  intro _ D _ O _ _ _ V N c jΛ b ξ F q sel hCy hξ
  rw [← (hCy ξ hξ).1]
  have hdet : Ideal.Quotient.mk (Ideal.span {ξ}) (teichmullerEval jΛ b (jacobianMinor D F sel)) =
      Matrix.det (Matrix.of fun a k => gradientVector V ξ (teichmullerEval jΛ b) D (F k) (q k) (Fin.succ (sel a))) := by
    rw [jacobianMinor, ← RingHom.comp_apply, RingHom.map_det]
    congr 1
  rw [hdet]
  exact Finset.le_sup (f := fun s : Fin c → Fin (e + m + N + 1) =>
    untiltRingNorm V ξ (Matrix.det (Matrix.of fun a k => gradientVector V ξ (teichmullerEval jΛ b) D (F k) (q k) (s a))))
    (Finset.mem_univ (fun a => Fin.succ (sel a)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
