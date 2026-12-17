import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedUntiltPointImage
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoordsUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.EvalContinuityOfCoeffsBounded
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (adjoinCoords chartAlgebraMap mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords mvPolynomialEvalCoords_C coord_mem_adjoinCoords)
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] {mm : ℕ} {tt : Fin mm → Λ}
variable {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K tt) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ} (z : Fin n → Kh)
  [IsDomain (UntiltRing V P.ξ)]

theorem apply_mvPolynomialEvalCoords_of_eq_on_base (RR : Subalgebra Λ Kh) (η' : RR →+* UntiltField V P.ξ) (hL : adjoinCoords A z ≤ RR)
    (hη : ∀ (a : A) (ha : algebraMap K Kh a ∈ RR), η' ⟨_, ha⟩ = P.η ⟨a, hA a.2⟩) (m : MvPolynomial (Fin n) A) :
    η' ⟨mvPolynomialEvalCoords A z m, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z m)⟩ =
      MvPolynomial.eval₂ (untiltHomRestrict P A hA) (fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩) m := by
  induction m using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, untiltHomRestrict_apply]
    have e : (⟨mvPolynomialEvalCoords A z (MvPolynomial.C a), hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ : RR) = ⟨algebraMap K Kh a, by
        rw [← mvPolynomialEvalCoords_C A z a]; exact hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ := Subtype.ext (mvPolynomialEvalCoords_C A z a)
    rw [e, hη]
  | add f g hf hg =>
    have e : (⟨mvPolynomialEvalCoords A z (f + g), hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ : RR) =
        ⟨mvPolynomialEvalCoords A z f, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ + ⟨mvPolynomialEvalCoords A z g, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, hf, hg, MvPolynomial.eval₂_add]
  | mul_X f i hf =>
    have e : (⟨mvPolynomialEvalCoords A z (f * MvPolynomial.X i), hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ : RR) =
        ⟨mvPolynomialEvalCoords A z f, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)⟩ * ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.mk_mul_mk, map_mul]
      congr 1
      show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.X i) = _
      rw [MvPolynomial.eval₂Hom_X']
    rw [e, map_mul, hf, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
