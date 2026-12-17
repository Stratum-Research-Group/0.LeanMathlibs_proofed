import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.GaussValue
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValuationExtension
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValue

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {l : ℕ} (v : Fin l → K')
  (hv : AlgebraicIndependent K v) (hadj : IntermediateField.adjoin K (Set.range v) = ⊤)
  (w : AddValuation K (WithTop ℤ)) (u : Fin l → ℤ)

noncomputable def equivAdjoinRange : K' ≃ₐ[K] ↥(IntermediateField.adjoin K (Set.range v)) :=
  ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv).symm

theorem coe_equivAdjoinRange (x : K') : ((equivAdjoinRange v hadj x : ↥(IntermediateField.adjoin K (Set.range v))) : K') = x := by
  have h : (equivAdjoinRange v hadj).symm (equivAdjoinRange v hadj x) = x := (equivAdjoinRange v hadj).symm_apply_apply x
  conv_rhs => rw [← h]
  rfl

noncomputable def gaussMulValuation : Valuation (MvPolynomial (Fin l) K) (Multiplicative (WithTop ℤ)ᵒᵈ) := gaussValuation w u

theorem nonZeroDivisors_le_supp_primeCompl : nonZeroDivisors (MvPolynomial (Fin l) K) ≤ (gaussMulValuation w u).supp.primeCompl := by
  intro x hx
  change x ∉ AddValuation.supp (gaussValuation w u)
  rw [AddValuation.mem_supp_iff, gaussValuation_apply, gaussValue_eq_top_iff]
  exact nonZeroDivisors.ne_zero hx

noncomputable def gaussValuationFractionRing : AddValuation (FractionRing (MvPolynomial (Fin l) K)) (WithTop ℤ) :=
  Valuation.extendToLocalization (gaussMulValuation w u) (nonZeroDivisors_le_supp_primeCompl w u) (FractionRing (MvPolynomial (Fin l) K))

theorem gaussValuationFractionRing_algebraMap (P : MvPolynomial (Fin l) K) :
    gaussValuationFractionRing w u (algebraMap _ (FractionRing (MvPolynomial (Fin l) K)) P) = gaussValue w u P :=
  Valuation.extendToLocalization_apply_map_apply (gaussMulValuation w u) (nonZeroDivisors_le_supp_primeCompl w u) _ P

noncomputable def gaussValuationExtension (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (hadj : IntermediateField.adjoin K (Set.range v) = ⊤) (w : AddValuation K (WithTop ℤ)) (u : Fin l → ℤ) : AddValuation K' (WithTop ℤ) :=
  (gaussValuationFractionRing w u).comap ((hv.aevalEquivField.symm.toRingEquiv.toRingHom).comp (equivAdjoinRange v hadj).toRingEquiv.toRingHom)

theorem gaussValuationExtension_aeval (hv : AlgebraicIndependent K v) (P : MvPolynomial (Fin l) K) : gaussValuationExtension v hv hadj w u (MvPolynomial.aeval v P) = gaussValue w u P := by
  have h : hv.aevalEquivField.symm (equivAdjoinRange v hadj (MvPolynomial.aeval v P)) =
      algebraMap _ (FractionRing (MvPolynomial (Fin l) K)) P := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [coe_equivAdjoinRange, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
  show gaussValuationFractionRing w u (hv.aevalEquivField.symm (equivAdjoinRange v hadj (MvPolynomial.aeval v P))) = _
  rw [h]
  exact gaussValuationFractionRing_algebraMap w u P

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.GaussValuationExtension
