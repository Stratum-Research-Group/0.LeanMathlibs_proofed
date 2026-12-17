import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.SpecializedParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

namespace SecondChartPoints

noncomputable def boundaryParamPreimage (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.R₁.r) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := by
  classical exact if h : ∃ f, Z.Qb f = Z.R₁.x j then h.choose else 0

noncomputable def preimageFinset (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) := by
  classical exact Finset.univ.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.boundaryParamPreimage Z)

theorem norm_boundaryCoord_eq (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) {L : IntermediateField k Ω}
    (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (hr : C'.r = Z.R₁.r) (hpsi : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.SpecializationTransports Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (hn : ∀ h ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.preimageFinset Z, ‖ϑ h‖ = ‖Z.Qb h‖) : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖ := by
  classical
  intro i
  obtain ⟨f, hf1, hf2⟩ := hpsi i
  have hex : ∃ f, Z.Qb f = Z.R₁.x (Fin.cast hr i) := ⟨f, hf1⟩
  have hpre : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.boundaryParamPreimage Z (Fin.cast hr i) = f := by
    have e : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.boundaryParamPreimage Z (Fin.cast hr i) = hex.choose := by simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.boundaryParamPreimage, dif_pos hex]
    rw [e]
    exact (Z.Qb : _ →+* Ω).injective (hex.choose_spec.trans hf1.symm)
  have hmem : f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.preimageFinset Z := by
    rw [← hpre]; simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.preimageFinset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← hf2, hn f hmem, hf1]

end SecondChartPoints

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints in
theorem henselianCommutesWithPoint_of_memHenselization (hL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselianFunctionValuesMemHenselization k Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨-, hΘ, -, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, -, -, hR1⟩ := hc
  have := hcs; have := hΩ; have := hk
  classical
  obtain ⟨γ₁, γ', hγ₁, hm, hnn⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.exists_monomial_norm_eq_secondScale_div_radiusVar Z
  obtain ⟨h₀, hh₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.exists_specialization_mem_localizationAtCenter Z H₀ hR1 hm
  refine ⟨insert h₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.preimageFinset Z), fun c ϑ C' S hG hn _ Q π hπ hP1 hPa hP2 hPt => ?_⟩
  obtain ⟨hTh, hCR, ⟨hr, hpsi⟩, hC2, hvl, hx2, hvm, hS⟩ := hG
  have hxn := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.norm_boundaryCoord_eq Z ϑ C' hr hpsi fun h hh => hn h (Finset.mem_insert_of_mem hh)
  have hmem : algebraMap k Ω γ₁ * ∏ i, C'.x i ^ γ' (Fin.cast hr i) ∈ C'.R := by
    choose f hf1 hf2 using hpsi
    have hq : Z.Qb (algebraMap k _ γ₁ * ∏ i, f i ^ γ' (Fin.cast hr i)) =
        algebraMap k Ω γ₁ * ∏ i, Z.R₁.x i ^ γ' i := by
      rw [map_mul, AlgHom.commutes, map_prod]
      congr 1
      refine Fintype.prod_equiv (finCongr hr) _ _ fun i => ?_
      rw [map_zpow₀, hf1, finCongr_apply]
    have h3 := hh₀ ϑ C'.R hCR (hn h₀ (Finset.mem_insert_self _ _)) _ hq
    rw [map_mul, AlgHom.commutes, map_prod] at h3
    simpa only [map_zpow₀, hf2] using h3
  have hνS := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.secondScale_div_radiusVar_mem Z C' S hS hr hxn hC2 hx2 hvm hγ₁ hmem hnn
  rw [hΘ]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SecondChartPoints.isPointOver_theta_specializedParam hL Z hj c ϑ C' S hTh hS hC2 hνS hvl hvm Q π hπ hP1 hPa hP2 hPt

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
