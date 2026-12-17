import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartValuations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeNormBound
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

set_option maxHeartbeats 1600000 in
private theorem exists_valuation_subalgebra (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (h : MvPolynomial (Fin S.L) k)
    (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (hL : S.IsCoordinateCompatible h φ)
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (hch : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟)
    (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) :
    ∃ (P : Q.FibrePoint (HahnRing κ)) (Dim : ℕ) (n₁ n₁' : ℕ) (a₁ a₂ : K) (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0))
      (h₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (hP : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))), P.HasParameter (S.tValue ξ) ∧
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent ∧
      hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P h₁ h₂ hP Dim ∧ (Dim = 0 ∨ fittingValueAtArc k P h₁ h₂ hP (Dim - 1) = 0) := by
  obtain ⟨htv, ⟨i, j, a', b', hi, hj, hxu⟩, hI⟩ := S.pointConditions (κ := κ) h φ hL.1 𝔞 𝔟 hch b hb y ξ hu hc
  have ht0 : S.tValue ξ ≠ 0 := by
    rw [htv]
    exact y.parameter_ne_zero
  have ht1 : hahnNorm (S.tValue ξ) < 1 := by
    rw [htv]
    exact y.hahnNorm_parameter_lt_one
  have h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0) := by
    rw [← hi]
    exact S.isJetOf.1 i
  have h₂ : S.jetElements j ∈ Q.piece (0, b' + 1) := by
    rw [← hj]
    exact S.isJetOf.1 j
  obtain ⟨hJ, hfit, -, P₀, hPar, hconst, hdist, -⟩ :=
    S.tube_norm_bound T6 hκ ξ ht0 ht1 hi hj h₁ h₂ hxu (hI T6 hi hj h₁ h₂ hxu ht0 ht1)
  have hpos : 0 < hahnNorm (S.tValue ξ) := TruncatedLifts.norm_pos_of_ne_zero ht0
  have hexp : S.fittingExponent < S.innerBound - S.fittingExponent := by
    have hce := S.consts
    simp only [AdmissibleExponents] at hce
    omega
  have hlt : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ)
      (S.formalPointSectionValues P₀) < hahnNorm (S.tValue ξ) ^ S.fittingExponent :=
    lt_of_le_of_lt hdist (pow_lt_pow_right_of_lt_one₀ hpos ht1 hexp)
  have hP : IsUnit (P₀.eval (Q.generator h₁ * Q.generator h₂)) :=
    isUnit_chart_of_jetDistance_lt_one S hi hj h₁ h₂ ξ hxu P₀
      (lt_of_lt_of_le hlt (pow_le_one₀ hpos.le ht1.le))
  obtain ⟨heq, hprev⟩ := hfit P₀ hPar hconst hlt h₁ h₂ hP
  refine ⟨P₀, (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension, a', b', S.jetElements i, S.jetElements j,
    h₁, h₂, hP, hPar, hconst, hlt, ?_, ?_⟩
  · rw [heq]
    exact hJ
  · rcases Nat.eq_zero_or_pos (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (hprev h0)

def ValuationsAgree : Prop :=
  ∀ {h h' : MvPolynomial (Fin S.L) k}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (_ : S.IsCoordinateCompatible h φ)
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))}
    {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (_ : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (_ : b ∈ 𝔟)
    {𝔞' : Ideal (S.DilatationPolynomialRing h')} {b' : S.DilatationPolynomialRing h'} {n n' : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')} (_ : S.IsFittingIdealPair h φ 𝔞 b n jj nf) (_ : S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf')
    {κ : Type u} [Field κ] [Algebra k κ] (_ : IsAlgClosed κ)
    (y1 : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (y2 : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
    (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')))),
    (∀ z, y1.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) →
    (∀ z, y2.toAlgHom (S.toNormalizedChart h' 𝔞' b' z) = (IsLocalization.Away.lift _ hu').comp φ' z) →
    supNorm y1 (jj : Set (S.normalizedChart h 𝔞 b)) = supNorm y2 (jj' : Set (S.normalizedChart h' 𝔞' b')) ∧
      supNorm y1 (nf : Set (S.normalizedChart h 𝔞 b)) = supNorm y2 (nf' : Set (S.normalizedChart h' 𝔞' b'))

set_option maxHeartbeats 8000000 in
theorem valuations_agree (T6 : S.TubeCover) : S.ValuationsAgree := by
  intro h h' φ hL φ' 𝔞 𝔟 hch b hb 𝔞' b' n n' jj nf jj' nf' hF hF' κ _ _ hκ y1 y2 ξ hu hu' hc1 hc2
  obtain ⟨P, Dim, n₁, n₁', a₁, a₂, h₁, h₂, hP, hrest⟩ :=
    exists_valuation_subalgebra T6 hκ h φ hL 𝔞 𝔟 hch b hb y1 ξ hu hc1
  have e1 := hF.2.2.2.2 κ hκ y1 ξ hu hc1 P hrest.1 hrest.2.1 hrest.2.2.1 Dim h₁ h₂ hP hrest.2.2.2.1 hrest.2.2.2.2
  have e2 := hF'.2.2.2.2 κ hκ y2 ξ hu' hc2 P hrest.1 hrest.2.1 hrest.2.2.1 Dim h₁ h₂ hP hrest.2.2.2.1 hrest.2.2.2.2
  exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
