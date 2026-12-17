import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPointEstimates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FittingDistances
import Desingularization.FunctorialResolution.JetTubes.JetSetup.SymmetryOfActionRelation
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra MvPolynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem n_generators_norm_eq_of_charts (hρ : IsRepresentation S.ρ) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ]
    (hκ : IsAlgClosed κ)
    {h : MvPolynomial (Fin S.L) k} {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    (hL : S.IsCoordinateCompatible h φ) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hD0 : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (hb𝔟 : b ∈ 𝔟)
    {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)} (hJJ : S.IsFittingIdealPair h φ 𝔞 b n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))}
    (hL' : S.IsCoordinateCompatible h' φ') {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')} (hD0' : S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') {b' : S.DilatationPolynomialRing h'}
    (hb𝔟' : b' ∈ 𝔟') {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')} (hJJ' : S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf')
    (z₁ : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (z₂ : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (hu₁ : IsUnit (ξ₁ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hu₂ : IsUnit (ξ₂ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))))
    (hc₁ : ∀ x : S.DilatationPolynomialRing h, z₁.toAlgHom (S.toNormalizedChart h 𝔞 b x) = (IsLocalization.Away.lift _ hu₁).comp φ x)
    (hc₂ : ∀ x : S.DilatationPolynomialRing h', z₂.toAlgHom (S.toNormalizedChart h' 𝔞' b' x) = (IsLocalization.Away.lift _ hu₂).comp φ' x)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hT : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hC : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (hX : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx) :
    supNorm z₂ (nf' : Set (S.normalizedChart h' 𝔞' b')) = supNorm z₁ (nf : Set (S.normalizedChart h 𝔞 b)) := by
  classical
  have hfit₀ : S.fittingExponent < S.innerBound - S.fittingExponent := (exponents_lt S).1
  have E₁ := (chart_point_estimates (S := S)) T6 hκ h φ hL 𝔞 𝔟 hD0 b hb𝔟 z₁ ξ₁ hu₁ hc₁
  cases' E₁ with ht₁ E₁
  cases' E₁ with P₁ E₁
  cases' E₁ with D₁ E₁
  cases' E₁ with n₁ E₁
  cases' E₁ with n₁' E₁
  cases' E₁ with a₁ E₁
  cases' E₁ with a₂ E₁
  cases' E₁ with g₁ E₁
  cases' E₁ with g₂ E₁
  cases' E₁ with hP₁ E₁
  cases' E₁ with hpar₁ E₁
  cases' E₁ with hcst₁ E₁
  cases' E₁ with hd₁ E₁
  cases' E₁ with hfv₁ hall₁
  have E₂ := (chart_point_estimates (S := S)) T6 hκ h' φ' hL' 𝔞' 𝔟' hD0' b' hb𝔟' z₂ ξ₂ hu₂ hc₂
  cases' E₂ with ht₂ E₂
  cases' E₂ with P₂ E₂
  cases' E₂ with D₂ E₂
  cases' E₂ with m₁ E₂
  cases' E₂ with m₁' E₂
  cases' E₂ with c₁ E₂
  cases' E₂ with c₂ E₂
  cases' E₂ with e₁ E₂
  cases' E₂ with e₂ E₂
  cases' E₂ with hP₂ E₂
  cases' E₂ with hpar₂ E₂
  cases' E₂ with hcst₂ E₂
  cases' E₂ with hd₂ E₂
  cases' E₂ with hfv₂ hall₂
  have E₃ := action_relation_symmetric S hρ (HahnRing κ) ξ₁ ξ₂ g₀ u v t₁ tx hT hC hX
  cases' E₃ with g₀' E₃
  cases' E₃ with u' E₃
  cases' E₃ with v' E₃
  cases' E₃ with t₁' E₃
  cases' E₃ with tx' E₃
  cases' E₃ with hT' E₃
  cases' E₃ with hC' hX'
  have hne₁ : S.tValue ξ₁ ≠ 0 := ht₁ ▸ z₁.parameter_ne_zero
  have hne₂ : S.tValue ξ₂ ≠ 0 := ht₂ ▸ z₂.parameter_ne_zero
  have hlt₁ : hahnNorm (S.tValue ξ₁) < 1 := ht₁ ▸ z₁.hahnNorm_parameter_lt_one
  have hlt₂ : hahnNorm (S.tValue ξ₂) < 1 := ht₂ ▸ z₂.hahnNorm_parameter_lt_one
  have hpos₁ : 0 < hahnNorm (S.tValue ξ₁) := by
    rw [HahnNorm.hahnNorm_of_ne_zero hne₁]; exact Real.exp_pos _
  have hpos₂ : 0 < hahnNorm (S.tValue ξ₂) := by
    rw [HahnNorm.hahnNorm_of_ne_zero hne₂]; exact Real.exp_pos _
  have hclose₁ : S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P₁) (S.arcSectionValues ξ₁)
      (S.formalPointSectionValues P₁) < hahnNorm (S.tValue ξ₁) ^ S.fittingExponent :=
    lt_of_le_of_lt hd₁ (pow_lt_pow_right_of_lt_one₀ hpos₁ hlt₁ hfit₀)
  have hclose₂ : S.jetDistance (S.arcCoordinates ξ₂) (S.formalPointCoordinates P₂) (S.arcSectionValues ξ₂)
      (S.formalPointSectionValues P₂) < hahnNorm (S.tValue ξ₂) ^ S.fittingExponent :=
    lt_of_le_of_lt hd₂ (pow_lt_pow_right_of_lt_one₀ hpos₂ hlt₂ hfit₀)
  have hD₁ : D₁ = 0 ∨ fittingValueAtArc k P₁ g₁ g₂ hP₁ (D₁ - 1) = 0 :=
    (Nat.eq_zero_or_pos D₁).elim Or.inl (fun h0 => Or.inr ((hall₁ P₁ hpar₁ hcst₁ hclose₁ g₁ g₂ hP₁).2 h0))
  have hD₂ : D₂ = 0 ∨ fittingValueAtArc k P₂ e₁ e₂ hP₂ (D₂ - 1) = 0 :=
    (Nat.eq_zero_or_pos D₂).elim Or.inl (fun h0 => Or.inr ((hall₂ P₂ hpar₂ hcst₂ hclose₂ e₁ e₂ hP₂).2 h0))
  have hF₁ :=
    hJJ.2.2.2.2 κ hκ z₁ ξ₁ hu₁ hc₁ P₁ hpar₁ hcst₁ hclose₁ D₁ g₁ g₂ hP₁ hfv₁ hD₁
  have hF₂ :=
    hJJ'.2.2.2.2 κ hκ z₂ ξ₂ hu₂ hc₂ P₂ hpar₂ hcst₂ hclose₂ D₂ e₁ e₂ hP₂ hfv₂ hD₂
  have hjj : supNorm z₂ (jj' : Set (S.normalizedChart h' 𝔞' b')) = supNorm z₁ (jj : Set (S.normalizedChart h 𝔞 b)) :=
    (j_generators_norm_eq (S := S)) hL63b T6 hκ hL hD0 hb𝔟 hJJ hL' hD0' hb𝔟' hJJ' z₁ z₂ ξ₁ ξ₂ hu₁ hu₂ hc₁ hc₂
      g₀ u v t₁ tx hT hC hX
  have htn : hahnNorm (S.tValue ξ₂) = hahnNorm (S.tValue ξ₁) := by
    rw [hT, HahnNorm.hahnNorm_mul, HahnSeriesPoints.norm_unit, one_mul]
  have hle₁ := max_fittingDistance_le S hL63b hκ ξ₁ ξ₂ g₀ u v t₁ tx hpos₁ hlt₁ hT hC hX P₁ hpar₁ hcst₁ hd₁
  have hle₂ := max_fittingDistance_le S hL63b hκ ξ₂ ξ₁ g₀' u' v' t₁' tx' hpos₂ hlt₂ hT' hC' hX' P₂ hpar₂ hcst₂ hd₂
  rw [htn] at hle₂
  have hmax : max (S.formalFiberDistance ξ₂) (hahnNorm (S.tValue ξ₂) ^ S.M) =
      max (S.formalFiberDistance ξ₁) (hahnNorm (S.tValue ξ₁) ^ S.M) := by
    rw [htn]; exact le_antisymm hle₁ hle₂
  exact hF₂.2.trans ((congrArg₂ (· * ·) (hF₂.1.symm.trans (hjj.trans hF₁.1)) hmax).trans hF₁.2.symm)

def NGeneratorsNormEq : Prop :=
  ∀ (_hρ : IsRepresentation S.ρ) (_hL63b : S.NearbyFormalPointsTransport) (_T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ]
    (_hκ : IsAlgClosed κ)
    {h : MvPolynomial (Fin S.L) k} {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    (_hL : S.IsCoordinateCompatible h φ) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (_hD0 : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (_hb𝔟 : b ∈ 𝔟)
    {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)} (_hJJ : S.IsFittingIdealPair h φ 𝔞 b n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))}
    (_hL' : S.IsCoordinateCompatible h' φ') {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')} (_hD0' : S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') {b' : S.DilatationPolynomialRing h'}
    (_hb𝔟' : b' ∈ 𝔟') {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')} (_hJJ' : S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf')
    (z₁ : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (z₂ : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (hu₁ : IsUnit (ξ₁ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hu₂ : IsUnit (ξ₂ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))))
    (_hc₁ : ∀ x : S.DilatationPolynomialRing h, z₁.toAlgHom (S.toNormalizedChart h 𝔞 b x) = (IsLocalization.Away.lift _ hu₁).comp φ x)
    (_hc₂ : ∀ x : S.DilatationPolynomialRing h', z₂.toAlgHom (S.toNormalizedChart h' 𝔞' b' x) = (IsLocalization.Away.lift _ hu₂).comp φ' x)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (_hT : S.tValue ξ₂ = u * S.tValue ξ₁)
    (_hC : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (_hX : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx),
    supNorm z₂ (nf' : Set (S.normalizedChart h' 𝔞' b')) = supNorm z₁ (nf : Set (S.normalizedChart h 𝔞 b))

theorem n_generators_norm_eq : S.NGeneratorsNormEq := by
  intro hρ hL63b T6 κ _ _ hκ h φ hL 𝔞 𝔟 hD0 b hb𝔟 n jj nf hJJ h' φ' hL' 𝔞' 𝔟' hD0' b' hb𝔟' n' jj' nf' hJJ'
    z₁ z₂ ξ₁ ξ₂ hu₁ hu₂ hc₁ hc₂ g₀ u v t₁ tx hT hC hX
  exact n_generators_norm_eq_of_charts hρ hL63b T6 hκ hL hD0 hb𝔟 hJJ hL' hD0' hb𝔟' hJJ' z₁ z₂ ξ₁ ξ₂ hu₁ hu₂
    hc₁ hc₂ g₀ u v t₁ tx hT hC hX

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
