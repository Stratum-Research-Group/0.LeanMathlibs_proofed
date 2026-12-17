import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartRingRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaCompatibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace LevelZeroExtension
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi}

theorem action_eq_letterExtension_evalPoint (D : TowerData S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e')
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinParams K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    (ν : K) {Cν : ValuationChart (normValuation Ω) K} (hCν : D.Ctop.IsRefinedBy Cν) {C : ValuationChart (normValuation Ω) K} (hC : Cν.IsRefinedBy C)
    (hsee : (((levelZeroParameter D c : adjoinParams K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroParameter D c : adjoinParams K a) : Ω) ∈ productChartRing C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroParameter D c : adjoinParams K a) : Ω) / (ν : Ω) ∈ productChartRing C a))
    (hν : ν ∈ chartSubring C) {T : (MvPolynomial (Fin e') (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)} (hT : HenselianLetterExtension ℓ D.baseChart C ⟨ν, hν⟩ T)
    (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) (π : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsCentredPoint (productChartRing C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hsν : ∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) :
    restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.sameElementsBase (D.m c s (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ⟨ν, hν⟩ * s (idx i)) := by
  have hCt : D.Ctop.IsRefinedBy C := S.isRefinedBy_trans hCν hC
  have hC1 : S.𝒜.le (D.j 1) (S.eA.symm C) := D.chartIndex_le_of_isRefinedBy hCt (by norm_num)
  have hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.eA.symm C) := S.𝒜.le_R _ _ hC1
  have hπC : toRingHom (S.same_chart C) π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
    (S.toRingHom_mem_centredPoints_iff _ (S.same_chart C) C.x (S.mem_X_iff_mem_range_boundaryCoord C) π).2 hπ
  have hπ₁ : (toRingHom (S.same_chart C) π).comp (Subring.inclusion hR1) ∈ S.𝒜.centredPoints Ω (D.j 1) :=
    comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  obtain ⟨-, hρν, hπν, -⟩ := isLetterExtension_levelZeroParameter_and_action_eq D c
  have hn' : ‖toRingHom (S.same_chart C) π (toChartRing S C ⟨ν, hν⟩)‖ = ‖(ν : Ω)‖ :=
    MonomialElements.norm_map_eq_of_isMonomial h₂ π hπ ⟨(ν : Ω), h₂ hν⟩ hT.mono
  have hn₀ : ‖toRingHom (S.same_chart C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ =
      ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖ := by
    have h5 := hπν _ hπ₁
    have h6 : adjoinValuation K a (levelZeroParameter D c : adjoinParams K a) = ‖((levelZeroParameter D c : adjoinParams K a) : Ω)‖₊ := rfl
    rw [h6] at h5
    have h7 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h5
    simpa using h7
  have hb' : ∀ l, ‖toRingHom (S.same_chart C) π (toChartRing S C ⟨ν, hν⟩) * s l‖ ≤ 1 := by
    intro l
    rw [norm_mul, hn']
    have := hsν l
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_one] at this
    linarith [mul_comm ‖(ν : Ω)‖ ‖s l‖]
  have hb₀ : ∀ l, ‖toRingHom (S.same_chart C) π (Subring.inclusion hR1 (levelZeroParameter D c)) * s l‖ ≤ 1 :=
    fun l => D.norm_mul_le_one (hπν _ hπ₁) hρν (hs l)
  have hs₀ : Subring.inclusion hR1 (levelZeroParameter D c) ≠ 0 →
      ‖toRingHom (S.same_chart C) π (toChartRing S C ⟨ν, hν⟩)‖ ≤ ‖toRingHom (S.same_chart C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ →
      ∃ r, r * Subring.inclusion hR1 (levelZeroParameter D c) = toChartRing S C ⟨ν, hν⟩ := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : ((levelZeroParameter D c : adjoinParams K a) : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.1 h0' hle
    refine ⟨(S.same_chart C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show (ν : Ω) / ((levelZeroParameter D c : adjoinParams K a) : Ω) * ((levelZeroParameter D c : adjoinParams K a) : Ω) = (ν : Ω)
    exact div_mul_cancel₀ _ h0'
  have hs' : toChartRing S C ⟨ν, hν⟩ ≠ 0 →
      ‖toRingHom (S.same_chart C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ ≤ ‖toRingHom (S.same_chart C) π (toChartRing S C ⟨ν, hν⟩)‖ →
      ∃ r, r * toChartRing S C ⟨ν, hν⟩ = Subring.inclusion hR1 (levelZeroParameter D c) := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : (ν : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.2 h0' hle
    refine ⟨(S.same_chart C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show ((levelZeroParameter D c : adjoinParams K a) : Ω) / (ν : Ω) * (ν : Ω) = ((levelZeroParameter D c : adjoinParams K a) : Ω)
    exact div_mul_cancel₀ _ h0'
  obtain ⟨μ, r₀, r₁, hμ, e₀, e₁, t, ht, ht₀, ht₁⟩ := exists_common_factor_of_norm_le _ _ _ s hb' hb₀ hs₀ hs'
  exact restrictToChartRing_eq_henselianLetterExtension D c idx ℓ hag hCt ⟨ν, hν⟩ hT h h₁ h₂ π hπ s hs hR1 μ r₀ r₁
    (fun h' => hμ (Subtype.ext h')) e₀ e₁ t ht ht₀ ht₁

theorem val_comp_baseInclusion : (adjoinParams K a).val.comp (baseInclusion K a) = K.val := AlgHom.ext fun _ => rfl

end LevelZeroExtension

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LevelZeroExtension in
theorem towerAction_eq_letterExtension : ThetaActionCompatible.{u} := by
  intro k Ω _ _ _ _ _ _ _ K N a n FF nA ℓA e Θ Θi p S TH Lt D
  refine ⟨fun ν _ => ?_, fun ν _ => ?_⟩
  · obtain ⟨Cν, hCν, hsee⟩ := exists_isRefinedBy_ratio_mem_productChartRing D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ b s hs hsν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (thetaIndex n nA b)).act (adjoinParams K a).val s₀ (baseInclusion K a f) =
          (if b then Θ else Θi).act K.val (fun i => s₀ (id i)) f := by
      intro s₀ hs₀ f
      rw [letters_thetaIndex]
      have := (Lt.hΘ b _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      exact this
    exact action_eq_letterExtension_evalPoint D (thetaIndex n nA b) id _ hag ν hCν hC (hsee C hC _) hν (hT b) h h₁ h₂ π hπ s hs hsν
  · obtain ⟨Cν, hCν, hsee⟩ := exists_isRefinedBy_ratio_mem_productChartRing D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ l c hc hcν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (letterIndex n nA l)).act (adjoinParams K a).val s₀ (baseInclusion K a f) =
          (ℓA l).act K.val (fun _ : Fin 1 => s₀ ⟨0, Lt.he⟩) f := by
      intro s₀ hs₀ f
      rw [letters_letterIndex]
      have := (Lt.hA l _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      have e1 : (![s₀ ⟨0, Lt.he⟩] : Fin 1 → Ω) = fun _ => s₀ ⟨0, Lt.he⟩ := by
        funext i
        fin_cases i
        rfl
      rw [this, e1]
    exact action_eq_letterExtension_evalPoint D (letterIndex n nA l) (fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e)) _ hag ν hCν hC
      (hsee C hC _) hν (hT l) h h₁ h₂ π hπ (fun _ => c) (fun _ => hc) (fun _ => hcν)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
