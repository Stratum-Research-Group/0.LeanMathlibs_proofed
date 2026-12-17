import Desingularization.SemistableReduction.EquivariantFamilies.SpecializedParameter
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace LocalHenselizationBoundary

noncomputable def boundaryPreimage (Z : LaterGaussExtension Y) (j : Fin Z.R₁.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  classical exact if h : ∃ f, Z.Qb f = Z.R₁.x j then h.choose else 0

noncomputable def boundaryPreimages (Z : LaterGaussExtension Y) : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  classical exact Finset.univ.image (boundaryPreimage Z)

theorem norm_monomialCoordinates_eq (Z : LaterGaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) {L : IntermediateField k Ω}
    (C' : MonomialChart (normValuation Ω) L) (hr : C'.r = Z.R₁.r) (hpsi : ∀ i, PointMapsTo Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i))
    (hn : ∀ h ∈ boundaryPreimages Z, ‖ϑ h‖ = ‖Z.Qb h‖) : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖ := by
  classical
  intro i
  obtain ⟨f, hf1, hf2⟩ := hpsi i
  have hex : ∃ f, Z.Qb f = Z.R₁.x (Fin.cast hr i) := ⟨f, hf1⟩
  have hpre : boundaryPreimage Z (Fin.cast hr i) = f := by
    have e : boundaryPreimage Z (Fin.cast hr i) = hex.choose := by simp only [boundaryPreimage, dif_pos hex]
    rw [e]
    exact (Z.Qb : _ →+* Ω).injective (hex.choose_spec.trans hf1.symm)
  have hmem : f ∈ boundaryPreimages Z := by
    rw [← hpre]; simp only [boundaryPreimages]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [← hf2, hn f hmem, hf1]

end LocalHenselizationBoundary

open Desingularization.SemistableReduction.EquivariantActions.LocalHenselizationBoundary in
theorem thetaCommutesWithPoint_of_henselianValuesMemHenselization (hL : HenselianValuesMemHenselization k Ω) : ThetaCommutesWithPoint (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨-, hΘ, -, -, -, -, -, -, -, -, hB, hcs, hΩ, hk, -, -, -, -, -⟩ := hc
  have := hcs; have := hΩ; have := hk
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := fun c hc0 => by ext; simpa using hB.triv c hc0
  have hM : Desingularization.SemistableReduction.Charts.ChartMonomialProperties k Ω (normValuation Ω) := Desingularization.SemistableReduction.Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase hw
  refine ⟨boundaryPreimages Z, fun c ϑ C' S hG hn _ Q π hπ hP1 hPa hP2 hPt => ?_⟩
  obtain ⟨hTh, -, ⟨hr, hpsi⟩, hC2, hvl, hx2, hvm, hS⟩ := hG
  have hxn := norm_monomialCoordinates_eq Z ϑ C' hr hpsi hn
  have hνS := secondNormalizer_div_parameter_mem hM Z C' S hS hr hxn hC2 hx2 hvm
  rw [hΘ]
  exact isPointOverComp_actParameter_specializedParam hL hB Z hj c ϑ C' S hTh hS hC2 hνS hvl hvm Q π hπ hP1 hPa hP2 hPt

end Desingularization.SemistableReduction.EquivariantActions
