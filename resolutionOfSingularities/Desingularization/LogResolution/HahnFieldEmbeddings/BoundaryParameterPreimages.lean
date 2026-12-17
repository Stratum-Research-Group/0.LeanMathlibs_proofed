import Desingularization.LogResolution.HahnFieldEmbeddings.SpecializedParameterBound
import Desingularization.LogResolution.ValuationCharts.TrivialValuationCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace LocalHenselizationCharts

noncomputable def boundaryParamPreimage (Z : GaussExtension Y) (j : Fin Z.R₁.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  classical exact if h : ∃ f, Z.Qb f = Z.R₁.x j then h.choose else 0

noncomputable def boundaryParamPreimages (Z : GaussExtension Y) : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  classical exact Finset.univ.image (boundaryParamPreimage Z)

theorem norm_monomialCoords_eq (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (hr : C'.r = Z.R₁.r) (hpsi : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (hn : ∀ h ∈ boundaryParamPreimages Z, ‖ϑ h‖ = ‖Z.Qb h‖) : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖ := by
  classical
  intro i
  obtain ⟨f, hf1, hf2⟩ := hpsi i
  have hex : ∃ f, Z.Qb f = Z.R₁.x (Fin.cast hr i) := ⟨f, hf1⟩
  have hpre : boundaryParamPreimage Z (Fin.cast hr i) = f := by
    have e : boundaryParamPreimage Z (Fin.cast hr i) = hex.choose := by simp only [boundaryParamPreimage, dif_pos hex]
    rw [e]
    exact (Z.Qb : _ →+* Ω).injective (hex.choose_spec.trans hf1.symm)
  have hmem : f ∈ boundaryParamPreimages Z := by
    rw [← hpre]; simp only [boundaryParamPreimages]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← hf2, hn f hmem, hf1]

end LocalHenselizationCharts

open Desingularization.LogResolution.AdditiveWords.LocalHenselizationCharts in
theorem henselianCommutesWithPoint_of_henselianFunctionValues (_hL : HenselianFunctionValuesMemHenselization k Ω) : HenselianCommutesWithPoint (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨-, hΘ, -, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, -, -, -⟩ := hc
  have := hcs; have := hΩ; have := hk
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc0 => by ext; simpa using hB.triv c hc0
  have hM : Desingularization.LogResolution.LocalUniformizationCharts.ChartMonomialProperties k Ω (normValuation Ω) := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartMonomialProperties_of_isTrivialOn hw
  refine ⟨boundaryParamPreimages Z, fun c ϑ C' S hG hn _ Q π hπ hP1 hPa hP2 hPt => ?_⟩
  obtain ⟨hTh, ⟨-, hOK⟩, ⟨hr, hpsi⟩, hC2, hvl, hx2, hvm, hS⟩ := hG
  have hxn := norm_monomialCoords_eq Z ϑ C' hr hpsi hn
  have hνS := secondScale_div_gaussVariable_mem hM Z C' S hS hr hxn hC2 hx2 hvm
  rw [hΘ]
  exact isLiftedPoint_thetaMap hB Z hj c ϑ C' hOK S hTh hS hC2 hνS hvl hvm Q π hπ hP1 hPa hP2 hPt

end Desingularization.LogResolution.AdditiveWords
