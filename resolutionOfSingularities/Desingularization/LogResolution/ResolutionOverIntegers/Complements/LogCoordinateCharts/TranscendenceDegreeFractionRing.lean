import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.DimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Cardinal
universe u

theorem isAlgebraic_of_mul_eq_algebraMap {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {y : A} (c x : R) (hc : c ≠ 0)
    (h : algebraMap R A c * y = algebraMap R A x) : IsAlgebraic R y := by
  refine ⟨Polynomial.C c * Polynomial.X - Polynomial.C x, fun h0 => hc ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h0
    simpa [Polynomial.coeff_C] using this
  · simp [h]

theorem trdeg_fractionRing_eq (Λ : Type u) [CommRing Λ] [IsDomain Λ] (X : Type u) [Field X] [Algebra Λ X]
    [FaithfulSMul Λ X] :
    letI := FractionRing.liftAlgebra Λ X
    Algebra.trdeg Λ X = Algebra.trdeg (FractionRing Λ) X := by
  let _ := FractionRing.liftAlgebra Λ X
  have : FaithfulSMul (FractionRing Λ) X :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (FractionRing Λ) X).injective
  have : Algebra.IsAlgebraic Λ (FractionRing Λ) := IsLocalization.isAlgebraic _ (nonZeroDivisors Λ)
  have e := trdeg_add_eq Λ (FractionRing Λ) (A := X)
  rw [trdeg_eq_zero (R := Λ) (A := FractionRing Λ), zero_add] at e
  exact e.symm

theorem trdeg_eq_one_of_adjoin_transcendental (K L : Type u) [Field K] [Field L] [Algebra K L] (T : L) (hT : Transcendental K T)
    (hadj : IntermediateField.adjoin K {T} = ⊤) : Algebra.trdeg K L = 1 := by
  have hind : AlgebraicIndependent K (fun _ : PUnit.{u+1} => T) :=
    (algebraicIndependent_unique_type_iff (x := fun _ : PUnit.{u+1} => T)).2 hT
  have hb : IsTranscendenceBasis K (fun _ : PUnit.{u+1} => T) := by
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    refine ⟨fun y => ?_⟩
    have hy : (y : L) ∈ IntermediateField.adjoin K {T} := by rw [hadj]; trivial
    have hr : Set.range (fun _ : PUnit.{u+1} => T) = {T} := Set.range_const
    obtain ⟨r, hr', s, hs, e⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [← hr] at hr' hs
    by_cases hs0 : s = 0
    · rw [hs0, div_zero] at e
      rw [e]; exact isAlgebraic_zero
    refine isAlgebraic_of_mul_eq_algebraMap ⟨s, hs⟩ ⟨r, hr'⟩ (fun h => hs0 (congrArg Subtype.val h)) ?_
    change s * y = r
    rw [e, mul_div_cancel₀ _ hs0]
  have := hb.cardinalMk_eq_trdeg
  rw [← this]; simp

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
