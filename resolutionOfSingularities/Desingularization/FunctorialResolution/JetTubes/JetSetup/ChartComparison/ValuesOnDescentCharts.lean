import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartComparison.TubeConditionAtCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Polynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {κ : Type u} [Field κ] [Algebra k κ]

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}

theorem ChartComparison.values_on_descent_chart (hκ : IsAlgClosed κ) {h : MvPolynomial (Fin S.L) k}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hL : S.IsCoordinateCompatible h φ)
    {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hch : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (hb : b ∈ 𝔟) {n : ℕ}
    {jj nf : Ideal (S.normalizedChart h 𝔞 b)} (hJJ : S.IsFittingIdealPair h φ 𝔞 b n jj nf)
    (y' : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y'.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z)
    (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1)) (TA : S.TubeChart i j h₁ h₂)
    (hxu : IsUnit (S.uValues ξ i * S.uValues ξ j)) (yE : HahnArc k κ (S.TubeRing i j) TA.embeddingData.parameter)
    (hyX : ∀ l, yE.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l))) = S.uValues ξ l)
    (hyC : ∀ c, yE.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) = S.baseMap ξ c)
    (hyN : yE.toAlgHom (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X none)) = S.tValue ξ) :
    S.tValue ξ = y'.toAlgHom (S.normalizedChartParameter h 𝔞 b) ∧ _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm yE (TA.embeddingData.vanishingIdeal S.innerBound) ≤ hahnNorm (S.tValue ξ) ^ S.innerBound ∧
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y' (jj : Set (S.normalizedChart h 𝔞 b)) = _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm yE (TA.embeddingData.jacobianIdeal S.tubeLevel) ∧
      _root_.Desingularization.FunctorialResolution.FormalTubes.supNorm y' (nf : Set (S.normalizedChart h 𝔞 b)) =
        max (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm yE (TA.embeddingData.newtonIdeal S.tubeLevel)) (_root_.Desingularization.FunctorialResolution.FormalTubes.supNorm yE (TA.embeddingData.jacobianIdeal S.tubeLevel) * hahnNorm (S.tValue ξ) ^ S.M) := by
  have hInFF := S.fiberConditionAtPoint h φ hL.1 𝔞 𝔟 hch b hb y' ξ hu hc
  have htv := S.parameterAtPoint h φ hL.1 𝔞 b y' ξ hu hc
  have ht1 : hahnNorm (S.tValue ξ) < 1 := htv ▸ y'.hahnNorm_parameter_lt_one
  have ht0 : S.tValue ξ ≠ 0 := htv ▸ y'.parameter_ne_zero
  have hI := ChartComparison.tube_condition_at_chart S ξ ht1 hInFF hi hj TA hxu yE hyX hyC hyN
  have hC := ChartComparison.chart_point_at_tube S hκ ξ hi hj TA hxu yE hyX hyC hyN hI
  obtain ⟨hge, hclose, hnnn, P₀, hP₀T, hP₀k, hP₀d, -⟩ := hC
  have hτ : 0 < hahnNorm (S.tValue ξ) :=
    lt_of_le_of_ne (HahnNorm.hahnNorm_nonneg _) (fun h0 => ht0 (HahnNorm.hahnNorm_eq_zero_iff.1 h0.symm))
  have hhM : S.fittingExponent < S.innerBound - S.fittingExponent := by have := S.consts.1; omega
  have hd : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) < hahnNorm (S.tValue ξ) ^ S.fittingExponent :=
    lt_of_le_of_lt hP₀d (pow_lt_pow_right_of_lt_one₀ hτ ht1 hhM)
  have hdl : S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) < 1 :=
    hd.trans_le (pow_le_one₀ (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _))
  have huT : IsUnit (P₀.eval (Q.generator h₁ * Q.generator h₂)) := S.isUnit_chart_of_jetDistance_lt_one hi hj h₁ h₂ ξ hxu P₀ hdl
  have hcl := hclose P₀ hP₀T hP₀k hd h₁ h₂ huT
  have hfit : hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P₀ h₁ h₂ huT TA.fiberData.relativeDimension := by rw [hcl.1]; exact hge
  have hdim : TA.fiberData.relativeDimension = 0 ∨ fittingValueAtArc k P₀ h₁ h₂ huT (TA.fiberData.relativeDimension - 1) = 0 := by
    rcases Nat.eq_zero_or_pos TA.fiberData.relativeDimension with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (hcl.2 h0)
  have hJ := hJJ.2.2.2.2 κ hκ y' ξ hu hc P₀ hP₀T hP₀k hd TA.fiberData.relativeDimension h₁ h₂ huT hfit hdim
  refine ⟨htv, hI, ?_, ?_⟩
  · rw [hJ.1, hcl.1]
  · rw [hJ.2, hcl.1, hnnn]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
