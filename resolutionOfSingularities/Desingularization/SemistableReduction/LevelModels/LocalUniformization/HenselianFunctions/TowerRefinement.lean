import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TowerEvaluationAtZeroOfLE
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem algHom_comp_inclusion_trans {A : Type u} [CommRing A] [Algebra k A] {B₀ B S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (π : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] A)
    (h₁ : B₀ ≤ B) (h₂ : B ≤ S') (h : B₀ ≤ S') :
    π.comp (Subalgebra.inclusion h) = (π.comp (Subalgebra.inclusion h₂)).comp (Subalgebra.inclusion h₁) := by
  ext x
  rfl

theorem ringHom_comp_inclusion_comp_inclusion {L A : Type u} [Field L] [CommRing A] {R₀ R₁ R₂ : Subring L} (f : R₂ →+* A)
    (h₁ : R₀ ≤ R₁) (h₂ : R₁ ≤ R₂) :
    (f.comp (Subring.inclusion h₂)).comp (Subring.inclusion h₁) = f.comp (Subring.inclusion (h₁.trans h₂)) := by
  ext x
  rfl

theorem productChartRing_le_of_eq_localHenselization {C : ValuationChart (normValuation Ω) K} (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS' : (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a)) :
    productChartRing C a ≤ S' := fun x hx => by
  change x ∈ (S' : Set Ω)
  rw [hS']
  exact HenselizationSubalgebra.mem_localHenselization hx

theorem ProductAtlas.toRingHom_comp_inclusion_mem_centredPoints (S : ProductAtlas K a) {C : ValuationChart (normValuation Ω) K} (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hCS : productChartRing C a ≤ S') (π : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsCentredPoint S' C.x π) : toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS)) ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
  (S.toRingHom_mem_centredPoints_iff _ (S.same_chart C) C.x (S.mem_X_iff_mem_range_boundaryCoord C) _).2 ⟨fun _ => hπ.1 _, fun l _ hg => hπ.2 l _ hg⟩

namespace TowerData
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi} (D : TowerData S TH Lt)

theorem chartIndex_le_of_isRefinedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsRefinedBy C) {l : ℕ} (hl : l ≤ 31) : S.𝒜.le (D.j l) (S.eA.symm C) := by
  refine S.𝒜.le_trans _ _ _ (D.chartIndex_mono hl) (S.le_of_isRefinedBy ?_)
  rw [S.eA.apply_symm_apply]
  exact S.isRefinedBy_trans D.top hC

theorem mem_productChartRing_of_isRefinedBy {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsRefinedBy C) : ∀ x ∈ productChartRing D.baseChart a, x ∈ productChartRing C a := by
  intro x hx
  have h1 := ((D.sameElementsBase).mem ⟨x, mem_adjoinParams_of_mem_productChartRing _ x hx⟩).2 hx
  have h2 := S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC (Nat.zero_le 31)) h1
  exact ((S.same_chart C).mem _).1 h2

theorem familyAction_apply_eq_of_localHenselization : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsRefinedBy C → ∀ (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : productChartRing D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization (normValuation Ω) (productChartRing C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ b t (f : productChartRing D.baseChart a) (f' : S'), (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) f →
      D.familyAction b t (π.comp (Subalgebra.inclusion h)) f = π f' := by
  intro C hC S' h hS' π hπ b t f f' hf
  have hCS := productChartRing_le_of_eq_localHenselization S' hS'
  have hle1 := D.chartIndex_le_of_isRefinedBy hC (l := 1) (by norm_num)
  have hp := S.toRingHom_comp_inclusion_mem_centredPoints S' hCS π hπ
  set π₁ := (toRingHom (S.same_chart C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle1))
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hle1 hp
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (0 + 1)) := S.𝒜.le_R _ _ (D.hj 0)
  have hC1 : productChartRing D.baseChart a ≤ productChartRing C a := D.mem_productChartRing_of_isRefinedBy hC
  have eQ : toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [algHom_comp_inclusion_trans π hC1 hCS h, toRingHom_comp_inclusion D.sameElementsBase (S.same_chart C) hC1 (S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC (Nat.zero_le 31)))]
    simp only [π₁]
    rw [ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (familyIndex n nA b t) 0 (by norm_num)
  rw [letters_familyIndex] at hT
  have hm' := hm h01 le_rfl π₁ hπ₁ (fun _ => 0) (fun _ => by simp)
  have e0 : (fun l : Fin e => π₁ ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by
    funext l
    simp
  rw [e0] at hm'
  have hlev : D.m (familyIndex n nA b t) (fun _ => 0) (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))) ∈
      S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']
    exact ⟨le_rfl, _, hT.2.1 π₁ hπ₁ 0 (fun _ => by simp), rfl⟩
  have h1 := toRingHom_ofRingHomOrDefault D.sameElementsBase (D.isGroundLinear_of_mem_extendablePoints hlev) (π.comp (Subalgebra.inclusion h))
  have h2 := congrArg (fun g => g (D.sameElementsBase.ringEquiv.symm f)) h1
  simp only [toRingHom_apply, RingEquiv.apply_symm_apply] at h2
  change (D.familyAction b t (π.comp (Subalgebra.inclusion h))) f = π f'
  unfold TowerData.familyAction
  rw [h2, eQ, hm']
  exact familyLetter_extension_evalPoint_zero_apply D.hB D.hG S Lt b t hT (S.𝒜.le_R _ _ hle1) S' hCS hS' π hπ (D.sameElementsBase.ringEquiv.symm f) f'
    (by rw [hf]; rfl)

end TowerData
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
