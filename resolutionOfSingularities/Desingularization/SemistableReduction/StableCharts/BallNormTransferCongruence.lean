import Desingularization.SemistableReduction.StableCharts.TorusWithMultipliersInverse
import Desingularization.SemistableReduction.StableCharts.IsometryOnVariables
import Desingularization.SemistableReduction.StableCharts.TorusActionExistence
import Desingularization.SemistableReduction.StableCharts.GenericBaseParameter
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem ballNormTransfer_congr {K' : IntermediateField k Ω} (R₀ : MonomialChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω)
    (h h' : Ω ≃ₐ[k] Ω) (hA : ∀ f ∈ A₀, h f = h' f) (H : BallNormTransfer R₀ A₀ S S₀ h') : BallNormTransfer R₀ A₀ S S₀ h := by
  intro π hπ
  obtain ⟨π'', hb, hn⟩ := H π hπ
  exact ⟨π'', hb, fun f hf f' f₀ e' e₀ => hn f hf f' f₀ (e'.trans (hA f hf)) e₀⟩

end
end AutomorphismPoints

open Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.AutomorphismPoints in
theorem ballNormTransferTori_of_baseParamGenericAtId {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
    {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}
    (hG : BaseParamGenericAtId (X := X) (Y := Y)) : BallNormTransferTori (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  obtain ⟨hL, hT, hTi, -, hE0, hE, hGn, hb, hsm, -, hBig, hC, hAC, hAk, hGa, -, -, -, htor, hBI, -, hA₀, hMono, hC2⟩ :=
    id hH
  haveI := hC; haveI := hAC; haveI := hAk
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hBig.triv
  have hw' : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => NNReal.eq (hBig.triv c hc)
  have hP1 : ExistsProductChart k Ω := existsProductChart hw'
  have hLF : ChartHenselizationClosed k Ω (normValuation Ω) := chartHenselizationClosed_of_chartsIntegrallyClosed hw' (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw')
  have hPointsExtend : PointsExtendToHenselization k Ω := pointsExtendToHenselization hw'
  have hStabilityCriteriaHold : StabilityCriteriaHold k Ω := stabilityCriteriaHold_of_valuation_algebraMap_eq_one hw'
  have hV : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]; exact varsMemHenselization_of_baseParamGenericAtId hLF hG Z D J R₀ A₀ hH i
  have hmul : ∀ i, ∃ c ∈ Algebra.adjoin k (Set.range a), ‖c‖ = 1 ∧ g (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i * c := by
    intro i
    have hz : TowerExtensions.parameterAndGaussVariables Z i ∈ insert Y.u (Set.range Z.b) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [TowerExtensions.parameterAndGaussVariables]
      · exact Set.mem_insert_of_mem _ ⟨j, by simp [TowerExtensions.parameterAndGaussVariables]⟩
    rcases hg.2.2.2 _ hz with h1 | ⟨l, hl⟩
    · exact ⟨1, one_mem _, norm_one, by rw [h1, mul_one]⟩
    · refine ⟨1 + a l, add_mem (one_mem _) (Algebra.subset_adjoin ⟨l, rfl⟩), ?_, hl⟩
      have := normValuation_one_add_of_isGaussTuple hGa l
      exact congrArg NNReal.toReal this
  choose c hcA hcn hcv using hmul
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by
    have := hcn i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hcT : ∀ i, c i ∈ localizationAtCenterAdjoinRange k a := fun i => Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.AutomorphismPoints.le_centerSubalgebra _ (hcA i)
  have hciT : ∀ i, (c i)⁻¹ ∈ localizationAtCenterAdjoinRange k a := fun i =>
    ⟨1, one_mem _, c i, hcA i, NNReal.eq (hcn i), by rw [one_div]⟩
  let w : Fin (Z.m + 1) → productChartRing X.C₁ a := fun i => ⟨c i, centerAdjoinRange_le_productChartRing a X.C₁ (hcT i)⟩
  let w' : Fin (Z.m + 1) → productChartRing X.C₁ a := fun i => ⟨(c i)⁻¹, centerAdjoinRange_le_productChartRing a X.C₁ (hciT i)⟩
  obtain ⟨g', hg'i, hg'K, hg'a, hg'v, hg's⟩ := exists_isometric_algEquiv_eq_on_variables hBig Z hGa g hg
  obtain ⟨g₁, hg₁T, hg₁v⟩ := exists_isTorusAction_range_embedding hBig Z hGa g hg
  have hst := htor g₁ hg₁T
  have hT1 : IsTorusWithMultipliers Z w g₁ := ⟨hg₁T.1, hg₁T.2.1, fun f => hg₁T.2.2.1 _ ⟨f, rfl⟩,
    fun i => by rw [hg₁v]; exact hcv i, hcT, ⟨fun f hf => (hst.1 f hf).1, hst.2⟩⟩
  have hT1' := isTorusWithMultipliers_symm hStabilityCriteriaHold hP1 hLF Z w w' g₁ hT1 hst (fun i => inv_mul_cancel₀ (hc0 i)) hciT
  have hsv : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → (∀ i, j (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i * c i) →
      ∀ i, j.symm (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i * (c i)⁻¹ := fun j ha hv i => by
    rw [AlgEquiv.symm_apply_eq, map_mul, hv, apply_eq_self_of_mem_centerAdjoinRange j ha _ (hciT i), mul_assoc, mul_inv_cancel₀ (hc0 i), mul_one]
  have hg'v' : ∀ i, g' (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i * c i := fun i => (hg'v i).trans (hcv i)
  have agree : ∀ j j' : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → (∀ f ∈ K, j' f = f) →
      (∀ i, j (TowerExtensions.parameterAndGaussVariables Z i) = j' (TowerExtensions.parameterAndGaussVariables Z i)) → ∀ f ∈ A₀, j f = j' f := by
    intro j j' hj hj' hv f hf
    have : X.C₁.R ⊔ Algebra.adjoin k (Set.range (TowerExtensions.parameterAndGaussVariables Z)) ≤
        AlgHom.equalizer (j : Ω →ₐ[k] Ω) (j' : Ω →ₐ[k] Ω) := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
      · show j x = j' x; rw [hj x (Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.AutomorphismPoints.mem_of_mem_localRing X.C₁ x hx), hj' x (Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.AutomorphismPoints.mem_of_mem_localRing X.C₁ x hx)]
      · rintro _ ⟨i, rfl⟩; exact hv i
    exact this (hA₀ hf)
  have symK : ∀ j : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → ∀ f ∈ K, j.symm f = f := fun j hj f hf => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj f hf).symm
  have symA : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → ∀ i, j.symm (a i) = a i := fun j hj i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj i).symm
  have symI : ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → ∀ z, ‖j.symm z‖ = ‖z‖ := fun j hj z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  have hgK : ∀ f ∈ K, g f = f := hg.2.2.1
  refine ⟨ballNormTransfer_congr R₀ A₀ S S₀ g g' (agree g g' hgK hg'K fun i => (hg'v i).symm)
    (ballNormTransfer_of_isTorusWithMultipliers hw hP1 hLF hPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
      (hG Z) g' hg'i hg'K hg'a hg's w hg'v' g₁ hT1), ?_⟩
  refine ballNormTransfer_congr R₀ A₀ S S₀ g.symm g'.symm (agree g.symm g'.symm (symK g hgK) (symK g' hg'K)
    fun i => by rw [hsv g hg.2.1 hcv i, hsv g' hg'a hg'v' i]) ?_
  exact ballNormTransfer_of_isTorusWithMultipliers hw hP1 hLF hPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
    (hG Z) g'.symm (symI g' hg'i) (symK g' hg'K) (symA g' hg'a)
    (fun i => by rw [AlgEquiv.symm_apply_eq]; exact (hg's i).symm) w' (hsv g' hg'a hg'v') g₁.symm hT1'

end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
