import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.LetterActionOfFactorization
import Desingularization.SemistableReduction.StableCharts.LetterTowerConditions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

namespace LetterActions
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem letterAction_eq_extension_of_ratios_mem (D : ChartTowerData S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e')
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (inclusionAdjoin K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    (ν : K) {Cν : MonomialChart (normValuation Ω) K} (hCν : D.Ctop.IsDominatedBy Cν) {C : MonomialChart (normValuation Ω) K} (hC : Cν.IsDominatedBy C)
    (hsee : (((levelZeroParameter D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroParameter D c : adjoinTuple K a) : Ω) ∈ productChartRing C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroParameter D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ productChartRing C a))
    (hν : ν ∈ chartSubring C) {T : (MvPolynomial (Fin e') (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)} (hT : IsMonomialActionExtension ℓ D.baseChart C ⟨ν, hν⟩ T)
    (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) (π : productChartRing C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (productChartRing C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hsν : ∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) :
    restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.baseIdentification (D.m c s (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ⟨ν, hν⟩ * s (idx i)) := by
  have hCt : D.Ctop.IsDominatedBy C := S.isDominatedBy_trans hCν hC
  have hC1 : S.𝒜.le (D.j 1) (S.eA.symm C) := D.chartIndex_isDominatedBy_of_isDominatedBy hCt (by norm_num)
  have hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.eA.symm C) := S.𝒜.le_R _ _ hC1
  have hπC : pointRingHom (S.sameElements_chartRing_productChartRing C) π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
    (S.mem_centredPoints_iff_isCentredPoint_of_sameElements _ (S.sameElements_chartRing_productChartRing C) C.x (S.mem_monomialCoordinates_iff C) π).2 hπ
  have hπ₁ : (pointRingHom (S.sameElements_chartRing_productChartRing C) π).comp (Subring.inclusion hR1) ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  obtain ⟨-, hρν, hπν, -⟩ := levelZeroExtension_spec D c
  have hn' : ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (chartLocalRingHom S C ⟨ν, hν⟩)‖ = ‖(ν : Ω)‖ :=
    MonomialElements.norm_apply_eq_of_isMonomial h₂ π hπ ⟨(ν : Ω), h₂ hν⟩ hT.mono
  have hn₀ : ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ = ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖ := by
    have h5 := hπν _ hπ₁
    have h6 : adjoinValuation K a (levelZeroParameter D c : adjoinTuple K a) = ‖((levelZeroParameter D c : adjoinTuple K a) : Ω)‖₊ := rfl
    rw [h6] at h5
    have h7 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h5
    simpa using h7
  have hb' : ∀ l, ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (chartLocalRingHom S C ⟨ν, hν⟩) * s l‖ ≤ 1 := by
    intro l
    rw [norm_mul, hn']
    have := hsν l
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_one] at this
    linarith [mul_comm ‖(ν : Ω)‖ ‖s l‖]
  have hb₀ : ∀ l, ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (Subring.inclusion hR1 (levelZeroParameter D c)) * s l‖ ≤ 1 :=
    fun l => D.norm_mul_le_one (hπν _ hπ₁) hρν (hs l)
  have hs₀ : Subring.inclusion hR1 (levelZeroParameter D c) ≠ 0 →
      ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (chartLocalRingHom S C ⟨ν, hν⟩)‖ ≤ ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ →
      ∃ r, r * Subring.inclusion hR1 (levelZeroParameter D c) = chartLocalRingHom S C ⟨ν, hν⟩ := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : ((levelZeroParameter D c : adjoinTuple K a) : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.1 h0' hle
    refine ⟨(S.sameElements_chartRing_productChartRing C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show (ν : Ω) / ((levelZeroParameter D c : adjoinTuple K a) : Ω) * ((levelZeroParameter D c : adjoinTuple K a) : Ω) = (ν : Ω)
    exact div_mul_cancel₀ _ h0'
  have hs' : chartLocalRingHom S C ⟨ν, hν⟩ ≠ 0 →
      ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (Subring.inclusion hR1 (levelZeroParameter D c))‖ ≤ ‖pointRingHom (S.sameElements_chartRing_productChartRing C) π (chartLocalRingHom S C ⟨ν, hν⟩)‖ →
      ∃ r, r * chartLocalRingHom S C ⟨ν, hν⟩ = Subring.inclusion hR1 (levelZeroParameter D c) := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : (ν : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.2 h0' hle
    refine ⟨(S.sameElements_chartRing_productChartRing C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show ((levelZeroParameter D c : adjoinTuple K a) : Ω) / (ν : Ω) * (ν : Ω) = ((levelZeroParameter D c : adjoinTuple K a) : Ω)
    exact div_mul_cancel₀ _ h0'
  obtain ⟨μ, r₀, r₁, hμ, e₀, e₁, t, ht, ht₀, ht₁⟩ := exists_common_factor_of_ratio_mem _ _ _ s hb' hb₀ hs₀ hs'
  exact letterAction_eq_extension_of_factorization D c idx ℓ hag hCt ⟨ν, hν⟩ hT h h₁ h₂ π hπ s hs hR1 μ r₀ r₁ (fun h' => hμ (Subtype.ext h'))
    e₀ e₁ t ht ht₀ ht₁

theorem val_comp_inclusionAdjoin : (adjoinTuple K a).val.comp (inclusionAdjoin K a) = K.val := AlgHom.ext fun _ => rfl

end LetterActions

open Desingularization.SemistableReduction.FormalFlows.TowerOverChart.LetterActions in
theorem letterActionsAgreeWithExtensions : LetterActionsAgreeWithExtensions.{u} := by
  intro k Ω _ _ _ _ _ _ _ K N a n FF nA ℓA e Θ Θi p S TH Lt D
  refine ⟨fun ν _ => ?_, fun ν _ => ?_⟩
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratios_mem_productChartRing D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ b s hs hsν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (thetaLetterIndex n nA b)).act (adjoinTuple K a).val s₀ (inclusionAdjoin K a f) =
          (if b then Θ else Θi).act K.val (fun i => s₀ (id i)) f := by
      intro s₀ hs₀ f
      rw [letterAt_thetaIndex]
      have := (Lt.hΘ b _ s₀ isPointOverValuation_val hs₀).1 f
      rw [val_comp_inclusionAdjoin] at this
      exact this
    exact letterAction_eq_extension_of_ratios_mem D (thetaLetterIndex n nA b) id _ hag ν hCν hC (hsee C hC _) hν (hT b) h h₁ h₂ π hπ s hs hsν
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratios_mem_productChartRing D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ l c hc hcν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (extraLetterIndex n nA l)).act (adjoinTuple K a).val s₀ (inclusionAdjoin K a f) =
          (ℓA l).act K.val (fun _ : Fin 1 => s₀ ⟨0, Lt.he⟩) f := by
      intro s₀ hs₀ f
      rw [letterAt_axisIndex]
      have := (Lt.hA l _ s₀ isPointOverValuation_val hs₀).1 f
      rw [val_comp_inclusionAdjoin] at this
      have e1 : (![s₀ ⟨0, Lt.he⟩] : Fin 1 → Ω) = fun _ => s₀ ⟨0, Lt.he⟩ := by
        funext i; fin_cases i; rfl
      rw [this, e1]
    exact letterAction_eq_extension_of_ratios_mem D (extraLetterIndex n nA l) (fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e)) _ hag ν hCν hC (hsee C hC _) hν (hT l)
      h h₁ h₂ π hπ (fun _ => c) (fun _ => hc) (fun _ => hcν)

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
