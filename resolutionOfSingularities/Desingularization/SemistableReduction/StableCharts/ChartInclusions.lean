import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.EvaluationAtZeroInclusion
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem algHom_comp_inclusion_eq_comp {A : Type u} [CommRing A] [Algebra k A] {B₀ B S' : Subalgebra k Ω} (π : S' →ₐ[k] A)
    (h₁ : B₀ ≤ B) (h₂ : B ≤ S') (h : B₀ ≤ S') :
    π.comp (Subalgebra.inclusion h) = (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) := by
  ext x
  rfl

theorem ringHom_comp_inclusion_comp_inclusion {L A : Type u} [Field L] [CommRing A] {R₀ R₁ R₂ : Subring L} (f : R₂ →+* A)
    (h₁ : R₀ ≤ R₁) (h₂ : R₁ ≤ R₂) :
    (f.comp (Subring.inclusion h₂)).comp (Subring.inclusion h₁) = f.comp (Subring.inclusion (h₁.trans h₂)) := by
  ext x
  rfl

theorem productChartRing_le_of_coe_eq_henselization {C : MonomialChart (normValuation Ω) K} (S' : Subalgebra k Ω) (hS' : (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a)) :
    productChartRing C a ≤ S' := by
  intro x hx
  change x ∈ (S' : Set Ω)
  rw [hS']
  exact LocalHenselizationToricRefinement.mem_localHenselization_of_mem hx

theorem ProductChartAtlas.pointRingHom_comp_inclusion_mem_centredPoints (S : ProductChartAtlas K a) {C : MonomialChart (normValuation Ω) K} (S' : Subalgebra k Ω) (hCS : productChartRing C a ≤ S') (π : S' →ₐ[k] Ω)
    (hπ : IsCentredPoint S' C.x π) : pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS)) ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
  (S.mem_centredPoints_iff_isCentredPoint_of_sameElements _ (S.sameElements_chartRing_productChartRing C) C.x (S.mem_monomialCoordinates_iff C) _).2 ⟨fun _ => hπ.1 _, fun l _ hg => hπ.2 l _ hg⟩

namespace ChartTowerData
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTowerData S TH Lt)

theorem chartIndex_isDominatedBy_of_isDominatedBy {C : MonomialChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) {l : ℕ} (hl : l ≤ 31) : S.𝒜.le (D.j l) (S.eA.symm C) := by
  refine S.𝒜.le_trans _ _ _ (D.isDominatedBy_chartIndex_of_le hl) (S.atlas_isDominatedBy_of_isDominatedBy ?_)
  rw [S.eA.apply_symm_apply]
  exact S.isDominatedBy_trans D.top hC

theorem mem_productChartRing_of_isDominatedBy {C : MonomialChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) : ∀ x ∈ productChartRing D.baseChart a, x ∈ productChartRing C a := by
  intro x hx
  have h1 := ((D.baseIdentification).mem ⟨x, mem_adjoinTuple_of_mem_productChartRing _ x hx⟩).2 hx
  have h2 := S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC (Nat.zero_le 31)) h1
  exact ((S.sameElements_chartRing_productChartRing C).mem _).1 h2

theorem phiLetterMap_comp_inclusion_apply : ∀ C : MonomialChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (S' : Subalgebra k Ω) (h : productChartRing D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ b t (f : productChartRing D.baseChart a) (f' : S'), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      D.familyAction b t (π.comp (Subalgebra.inclusion h)) f = π f' := by
  intro C hC S' h hS' π hπ b t f f' hf
  have hCS := productChartRing_le_of_coe_eq_henselization S' hS'
  have hle1 := D.chartIndex_isDominatedBy_of_isDominatedBy hC (l := 1) (by norm_num)
  have hp := S.pointRingHom_comp_inclusion_mem_centredPoints S' hCS π hπ
  set π₁ := (pointRingHom (S.sameElements_chartRing_productChartRing C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle1))
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hle1 hp
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (0 + 1)) := S.𝒜.le_R _ _ (D.hj 0)
  have hC1 : productChartRing D.baseChart a ≤ productChartRing C a := D.mem_productChartRing_of_isDominatedBy hC
  have eQ : pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [algHom_comp_inclusion_eq_comp π hC1 hCS h, pointRingHom_comp_inclusion D.baseIdentification (S.sameElements_chartRing_productChartRing C) hC1 (S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC (Nat.zero_le 31)))]
    simp only [π₁]
    rw [ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (familyLetterIndex n nA b t) 0 (by norm_num)
  rw [letterAt_phiIndex] at hT
  have hm' := hm h01 le_rfl π₁ hπ₁ (fun _ => 0) (fun _ => by simp)
  have e0 : (fun l : Fin e => π₁ ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by
    funext l
    simp
  rw [e0] at hm'
  have hlev : D.m (familyLetterIndex n nA b t) (fun _ => 0) (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))) ∈
      S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']
    exact ⟨le_rfl, _, hT.2.1 π₁ hπ₁ 0 (fun _ => by simp), rfl⟩
  have h1 := pointRingHom_toAlgHomOrDefault D.baseIdentification (D.isScalarCompatible_of_mem_level hlev) (π.comp (Subalgebra.inclusion h))
  have h2 := congrArg (fun g => g (D.baseIdentification.ringEquiv.symm f)) h1
  simp only [pointRingHom_apply, RingEquiv.apply_symm_apply] at h2
  change (D.familyAction b t (π.comp (Subalgebra.inclusion h))) f = π f'
  unfold ChartTowerData.familyAction
  rw [h2, eQ, hm']
  exact extension_phiLetter_evalPoint_zero_eq_centredPoint D.hB D.hG S Lt b t hT (S.𝒜.le_R _ _ hle1) S' hCS hS' π hπ (D.baseIdentification.ringEquiv.symm f) f'
    (by rw [hf]; rfl)

end ChartTowerData
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
