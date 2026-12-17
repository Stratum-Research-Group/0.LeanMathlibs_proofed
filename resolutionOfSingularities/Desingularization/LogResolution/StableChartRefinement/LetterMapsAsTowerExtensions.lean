import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CenterSubringRestriction
import Desingularization.LogResolution.StableChartRefinement.TowerDatumPropositions
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

namespace LevelZeroAtlas
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem restrictToCenterSubring_action_eq_of_ratio_mem (D : ChartTower S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e') (hℓ : ℓ.gr = groundComapSubfield κg K)
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    (ν : K) {Cν : ValuationChart (normValuation Ω) K} (hCν : D.Ctop.IsDominatedBy Cν) {C : ValuationChart (normValuation Ω) K} (hC : Cν.IsDominatedBy C)
    (hsee : (((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) ∈ centerSubalgebraSupAdjoin C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ centerSubalgebraSupAdjoin C a))
    (hν : ν ∈ centerSubring C) {T : (MvPolynomial (Fin e') (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)} (hT : IsHenselianLetterExtension ℓ D.baseChart C ⟨ν, hν⟩ T)
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hsν : ∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) :
    restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * s (idx i)) := by
  have hCt : D.Ctop.IsDominatedBy C := S.isDominatedBy_trans hCν hC
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hCt⟩
  have hC1 : S.𝒜.le (D.j 1) (S.index C) := D.chartIndex_le_index_of_isDominatedBy hCt (by norm_num)
  have hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.index C) := S.𝒜.le_R _ _ hC1
  have hπC : ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π ∈ S.𝒜.centredPoints Ω (S.index C) :=
    (S.mem_points_iff_isPoint_of_range_eq _ (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hπ₁ : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (Subring.inclusion hR1) ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  obtain ⟨-, hρν, hπν, -⟩ := isLetterExtension_levelZeroMap_and_action_eq D c
  have hn' : ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ = ‖(ν : Ω)‖ :=
    norm_apply_eq_of_isMonomial h₂ π hπ ⟨(ν : Ω), h₂ hν⟩ hT.mono
  have hn₀ : ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ = ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ := by
    have h5 := hπν _ hπ₁
    have h6 : adjoinValuation K a (levelZeroElement D c : adjoinTuple K a) = ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖₊ := rfl
    rw [h6] at h5
    have h7 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h5
    simpa using h7
  have hb' : ∀ l, ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩) * s l‖ ≤ 1 := by
    intro l
    rw [norm_mul, hn']
    have := hsν l
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_one] at this
    linarith [mul_comm ‖(ν : Ω)‖ ‖s l‖]
  have hb₀ : ∀ l, ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c)) * s l‖ ≤ 1 :=
    fun l => D.norm_mul_le_one (hπν _ hπ₁) hρν (hs l)
  have hs₀ : Subring.inclusion hR1 (levelZeroElement D c) ≠ 0 →
      ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ ≤ ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ →
      ∃ r, r * Subring.inclusion hR1 (levelZeroElement D c) = toAtlasRing S C ⟨ν, hν⟩ := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : ((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.1 h0' hle
    refine ⟨(S.chartRing_index_eq_centerSubalgebraAdjoin C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) * ((levelZeroElement D c : adjoinTuple K a) : Ω) = (ν : Ω)
    exact div_mul_cancel₀ _ h0'
  have hs' : toAtlasRing S C ⟨ν, hν⟩ ≠ 0 →
      ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ ≤ ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ →
      ∃ r, r * toAtlasRing S C ⟨ν, hν⟩ = Subring.inclusion hR1 (levelZeroElement D c) := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : (ν : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.2 h0' hle
    refine ⟨(S.chartRing_index_eq_centerSubalgebraAdjoin C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) * (ν : Ω) = ((levelZeroElement D c : adjoinTuple K a) : Ω)
    exact div_mul_cancel₀ _ h0'
  obtain ⟨μ, r₀, r₁, hμ, e₀, e₁, t, ht, ht₀, ht₁⟩ := exists_common_factor_of_norm_le _ _ _ s hb' hb₀ hs₀ hs'
  exact restrictToCenterSubring_action_eq_of_common_factor D c idx ℓ hℓ hag hCt ⟨ν, hν⟩ hT h h₁ h₂ π hπ s hs hR1 μ r₀ r₁ (fun h' => hμ (Subtype.ext h'))
    e₀ e₁ t ht ht₀ ht₁

theorem val_comp_baseInclusion : (adjoinTuple K a).val.comp (baseInclusion K a) = K.val := AlgHom.ext fun _ => rfl

end LevelZeroAtlas

open Desingularization.LogResolution.PushedBall.ChartPointTower.LevelZeroAtlas in
theorem letterMapsEqTowerExtensions : LetterMapsEqTowerExtensions.{u} := by
  intro k Ω _ _ κg _ _ _ _ _ K N a n FF nA ℓA e Θ Θi p S TH Lt D
  refine ⟨fun ν _ => ?_, fun ν _ => ?_⟩
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratio_mem_centerSubalgebraAdjoin D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ b s hs hsν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (thetaLetterIndex n nA b)).act (adjoinTuple K a).val s₀ (baseInclusion K a f) =
          (if b then Θ else Θi).act K.val (fun i => s₀ (id i)) f := by
      intro s₀ hs₀ f
      rw [letterOfIndex_shiftIndex]
      have := (Lt.hΘ b _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      exact this
    exact restrictToCenterSubring_action_eq_of_ratio_mem D (thetaLetterIndex n nA b) id _ (by cases b; exacts [TH.grΘ.2, TH.grΘ.1]) hag ν hCν hC (hsee C hC _) hν (hT b) h h₁ h₂ π hπ s hs hsν
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratio_mem_centerSubalgebraAdjoin D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ l c hc hcν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (letterIndex n nA l)).act (adjoinTuple K a).val s₀ (baseInclusion K a f) =
          (ℓA l).act K.val (fun _ : Fin 1 => s₀ ⟨0, Lt.he⟩) f := by
      intro s₀ hs₀ f
      rw [letterOfIndex_axisIndex]
      have := (Lt.hA l _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      have e1 : (![s₀ ⟨0, Lt.he⟩] : Fin 1 → Ω) = fun _ => s₀ ⟨0, Lt.he⟩ := by
        funext i; fin_cases i; rfl
      rw [this, e1]
    exact restrictToCenterSubring_action_eq_of_ratio_mem D (letterIndex n nA l) (fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e)) _ (D.grA l) hag ν hCν hC (hsee C hC _) hν (hT l)
      h h₁ h₂ π hπ (fun _ => c) (fun _ => hc) (fun _ => hcν)

end Desingularization.LogResolution.PushedBall.ChartPointTower
