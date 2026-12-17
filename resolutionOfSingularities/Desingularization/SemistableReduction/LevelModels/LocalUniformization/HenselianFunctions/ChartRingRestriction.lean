import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LevelZeroExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
namespace LevelZeroExtension
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → ParameterFamily K a}
  {nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductAtlas K a} {TH : ThetaPushProperties k Ω p K a FF Θ Θi} {Lt : AdjoinedLetters K a FF ℓA Θ Θi}

theorem isIsometricPoint_restrictValuation_val : IsIsometricPoint (restrictValuation (normValuation Ω) K) K.val := fun _ => rfl

theorem restrictToChartRing_eq_henselianLetterExtension (D : TowerData S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e')
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinParams K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    {C : ValuationChart (normValuation Ω) K} (hC : D.Ctop.IsRefinedBy C) (ν : chartSubring C)
    {T : (MvPolynomial (Fin e') (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)} (hT : HenselianLetterExtension ℓ D.baseChart C ν T)
    (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) (π : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ : IsCentredPoint (productChartRing C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.eA.symm C))
    (μ r₀ r₁ : S.𝒜.R (S.eA.symm C)) (hμ : ((μ : adjoinParams K a)) ≠ 0)
    (e₀ : r₀ * μ = Subring.inclusion hR1 (levelZeroParameter D c)) (e₁ : r₁ * μ = toChartRing S C ν)
    (t : Fin e → Ω) (ht : ∀ l, ‖t l‖ ≤ 1)
    (ht₀ : ∀ l, toRingHom (S.same_chart C) π r₀ * t l = toRingHom (S.same_chart C) π (Subring.inclusion hR1 (levelZeroParameter D c)) * s l)
    (ht₁ : ∀ l, toRingHom (S.same_chart C) π r₁ * t l = toRingHom (S.same_chart C) π (toChartRing S C ν) * s l) :
    restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.sameElementsBase (D.m c s (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ν * s (idx i)) := by
  have hπC : toRingHom (S.same_chart C) π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
    (S.toRingHom_mem_centredPoints_iff _ (S.same_chart C) C.x (S.mem_X_iff_mem_range_boundaryCoord C) π).2 hπ
  have hC1 : S.𝒜.le (D.j 1) (S.eA.symm C) := D.chartIndex_le_of_isRefinedBy hC (by norm_num)
  set π₁ := (toRingHom (S.same_chart C) π).comp (Subring.inclusion hR1) with hπ₁def
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1) := S.𝒜.le_R _ _ (D.hj 0)
  have hR0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (S.eA.symm C) := S.𝒜.le_R _ _ (D.chartIndex_le_of_isRefinedBy hC (Nat.zero_le 31))
  have eQ : toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [toRingHom_comp_inclusion D.sameElementsBase (S.same_chart C) h hR0, hπ₁def, ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨hT₀, hρν, hπν, hm⟩ := isLetterExtension_levelZeroParameter_and_action_eq D c
  have hm' := hm h01 le_rfl π₁ hπ₁ s hs
  have hb : ∀ l, ‖π₁ (levelZeroParameter D c) * s l‖ ≤ 1 := fun l => D.norm_mul_le_one (hπν π₁ hπ₁) hρν (hs l)
  have hlev : D.m c s (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']; exact ⟨le_rfl, _, hT₀.2.1 π₁ hπ₁ _ hb, rfl⟩
  have hM := toRingHom_ofRingHomOrDefault D.sameElementsBase (D.isGroundLinear_of_mem_extendablePoints hlev) (π.comp (Subalgebra.inclusion h))
  refine RingHom.ext fun f => ?_
  set g : S.𝒜.R (D.j 0) := D.sameElementsBase.ringEquiv.symm ⟨((f : K) : Ω), h₁ f.2⟩ with hg
  have hL : restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.sameElementsBase (D.m c s (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) f = D.m c s (toRingHom D.sameElementsBase (π.comp (Subalgebra.inclusion h))) g := by
    have h2 := congrArg (fun φ => φ g) hM
    simp only [hg, toRingHom_apply, RingEquiv.apply_symm_apply] at h2
    exact h2
  rw [hL, eQ, hm']
  obtain ⟨⟨τ, hτ1, -, hτ3⟩, -, hact⟩ := hT₀
  obtain ⟨cc, hc⟩ := hτ3 g
  have hF₀ := henselianFunction_comp (mapRenameScale (Subring.inclusion hR1) id r₀)
    (map_mem_extendedMaximalIdeal_of_lt_one _ _ _ (adjoinValuation K a) (adjoinValuation K a) (fun x hx => hx)) (hτ1 g (MvPolynomial.C cc) hc.symm)
  have hF₁ := henselianFunction_comp (mapRenameScale (toChartRing S C) idx r₁)
    (map_mem_extendedMaximalIdeal_of_lt_one _ _ _ (restrictValuation (normValuation Ω) K) (adjoinValuation K a) (fun x hx => hx))
    (hT.hf f ⟨(f : K), hT.le.ring_le (show ((f : K) : Ω) ∈ D.baseChart.R from f.2)⟩ rfl)
  obtain ⟨-, hL2⟩ := D.hL
  obtain ⟨s₀, hs₀⟩ := hL2 (adjoinParams K a).val isIsometricPoint_val e
  have hid := eq_of_henselian_eq_at_mvPolynomial_point S.𝒜 (S.eA.symm C) μ hμ isIsometricPoint_val hs₀ hF₀ hF₁ ?_ (evalPoint (toRingHom (S.same_chart C) π) t)
    (isAdmissiblePoint_evalPoint_of_mem_centredPoints S.𝒜 hπC t ht)
  · have e1 : (fun i => toRingHom (S.same_chart C) π r₀ * t (id i)) = fun i => π₁ (levelZeroParameter D c) * s i :=
      funext fun i => ht₀ i
    have e2 : (fun i => toRingHom (S.same_chart C) π r₁ * t (idx i)) = fun i => restrictToChartRing C h₂ π ν * s (idx i) :=
      funext fun i => ht₁ (idx i)
    have e3 : (toRingHom (S.same_chart C) π).comp (toChartRing S C) = restrictToChartRing C h₂ π := RingHom.ext fun x => rfl
    simp only [evalPoint_comp_eq_evalPoint_mul] at hid
    rw [e1, e2, e3] at hid
    exact hid
  · simp only [evalPoint_comp_eq_evalPoint_mul]
    have e4 : (restrictPoint (adjoinParams K a).val (S.𝒜.R (S.eA.symm C))).comp (Subring.inclusion hR1) =
        restrictPoint (adjoinParams K a).val (S.𝒜.R (D.j 1)) := RingHom.ext fun x => rfl
    have e5 : (restrictPoint (adjoinParams K a).val (S.𝒜.R (S.eA.symm C))).comp (toChartRing S C) = restrictPoint K.val (chartSubring C) :=
      RingHom.ext fun x => rfl
    have e6 : (fun i => restrictPoint (adjoinParams K a).val (S.𝒜.R (S.eA.symm C)) r₀ * ((adjoinParams K a).val (μ : adjoinParams K a) * s₀ (id i))) =
        fun i => (adjoinParams K a).val (levelZeroParameter D c : adjoinParams K a) * s₀ i := by
      funext i
      rw [← mul_assoc]
      have : (adjoinParams K a).val (r₀ : adjoinParams K a) * (adjoinParams K a).val (μ : adjoinParams K a) = (adjoinParams K a).val (levelZeroParameter D c : adjoinParams K a) := by
        rw [← map_mul]; congr 1; exact congrArg Subtype.val e₀
      exact congrArg (· * s₀ i) this
    have e7 : (fun i => restrictPoint (adjoinParams K a).val (S.𝒜.R (S.eA.symm C)) r₁ * ((adjoinParams K a).val (μ : adjoinParams K a) * s₀ (idx i))) =
        fun i => K.val (ν : K) * s₀ (idx i) := by
      funext i
      rw [← mul_assoc]
      have : (adjoinParams K a).val (r₁ : adjoinParams K a) * (adjoinParams K a).val (μ : adjoinParams K a) = K.val (ν : K) := by
        rw [← map_mul]; exact congrArg (fun z : S.𝒜.R (S.eA.symm C) => ((z : adjoinParams K a) : Ω)) e₁
      exact congrArg (· * s₀ (idx i)) this
    rw [e4, e5, e6, e7, hact (adjoinParams K a).val s₀ isIsometricPoint_val hs₀.1]
    have h3 := hT.act K.val (fun i => s₀ (idx i)) isIsometricPoint_restrictValuation_val (fun l => hs₀.1 (idx l))
    rw [h3]
    exact hag s₀ hs₀.1 (f : K)
end LevelZeroExtension
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
