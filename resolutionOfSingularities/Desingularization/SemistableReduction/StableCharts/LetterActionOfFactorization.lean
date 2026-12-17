import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.LevelZeroExtension
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
namespace LetterActions
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas K a} {TH : ThetaPushAxioms k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem isPointOverValuation_val : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) K.val := fun _ => rfl

theorem letterAction_eq_extension_of_factorization (D : ChartTowerData S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e')
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (inclusionAdjoin K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    {C : MonomialChart (normValuation Ω) K} (hC : D.Ctop.IsDominatedBy C) (ν : chartSubring C)
    {T : (MvPolynomial (Fin e') (chartSubring C) →+* Ω) → (chartSubring D.baseChart →+* Ω)} (hT : IsMonomialActionExtension ℓ D.baseChart C ν T)
    (h : productChartRing D.baseChart a ≤ productChartRing C a) (h₁ : D.baseChart.R ≤ productChartRing D.baseChart a) (h₂ : C.R ≤ productChartRing C a) (π : productChartRing C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (productChartRing C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.eA.symm C))
    (μ r₀ r₁ : S.𝒜.R (S.eA.symm C)) (hμ : ((μ : adjoinTuple K a)) ≠ 0)
    (e₀ : r₀ * μ = Subring.inclusion hR1 (levelZeroParameter D c)) (e₁ : r₁ * μ = chartLocalRingHom S C ν)
    (t : Fin e → Ω) (ht : ∀ l, ‖t l‖ ≤ 1)
    (ht₀ : ∀ l, pointRingHom (S.sameElements_chartRing_productChartRing C) π r₀ * t l = pointRingHom (S.sameElements_chartRing_productChartRing C) π (Subring.inclusion hR1 (levelZeroParameter D c)) * s l)
    (ht₁ : ∀ l, pointRingHom (S.sameElements_chartRing_productChartRing C) π r₁ * t l = pointRingHom (S.sameElements_chartRing_productChartRing C) π (chartLocalRingHom S C ν) * s l) :
    restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.baseIdentification (D.m c s (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing C h₂ π) fun i => restrictToChartRing C h₂ π ν * s (idx i)) := by
  have hπC : pointRingHom (S.sameElements_chartRing_productChartRing C) π ∈ S.𝒜.centredPoints Ω (S.eA.symm C) :=
    (S.mem_centredPoints_iff_isCentredPoint_of_sameElements _ (S.sameElements_chartRing_productChartRing C) C.x (S.mem_monomialCoordinates_iff C) π).2 hπ
  have hC1 : S.𝒜.le (D.j 1) (S.eA.symm C) := D.chartIndex_isDominatedBy_of_isDominatedBy hC (by norm_num)
  set π₁ := (pointRingHom (S.sameElements_chartRing_productChartRing C) π).comp (Subring.inclusion hR1) with hπ₁def
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1) := S.𝒜.le_R _ _ (D.hj 0)
  have hR0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (S.eA.symm C) := S.𝒜.le_R _ _ (D.chartIndex_isDominatedBy_of_isDominatedBy hC (Nat.zero_le 31))
  have eQ : pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [pointRingHom_comp_inclusion D.baseIdentification (S.sameElements_chartRing_productChartRing C) h hR0, hπ₁def, ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨hT₀, hρν, hπν, hm⟩ := levelZeroExtension_spec D c
  have hm' := hm h01 le_rfl π₁ hπ₁ s hs
  have hb : ∀ l, ‖π₁ (levelZeroParameter D c) * s l‖ ≤ 1 := fun l => D.norm_mul_le_one (hπν π₁ hπ₁) hρν (hs l)
  have hlev : D.m c s (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']; exact ⟨le_rfl, _, hT₀.2.1 π₁ hπ₁ _ hb, rfl⟩
  have hM := pointRingHom_toAlgHomOrDefault D.baseIdentification (D.isScalarCompatible_of_mem_level hlev) (π.comp (Subalgebra.inclusion h))
  refine RingHom.ext fun f => ?_
  set g : S.𝒜.R (D.j 0) := D.baseIdentification.ringEquiv.symm ⟨((f : K) : Ω), h₁ f.2⟩ with hg
  have hL : restrictToChartRing D.baseChart h₁ (toAlgHomOrDefault D.baseIdentification (D.m c s (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) f = D.m c s (pointRingHom D.baseIdentification (π.comp (Subalgebra.inclusion h))) g := by
    have h2 := congrArg (fun φ => φ g) hM
    simp only [hg, pointRingHom_apply, RingEquiv.apply_symm_apply] at h2
    exact h2
  rw [hL, eQ, hm']
  obtain ⟨⟨τ, hτ1, -, hτ3⟩, -, hact⟩ := hT₀
  obtain ⟨cc, hc⟩ := hτ3 g
  have hF₀ := isHenselianFunctionWithResidue_comp_ringHom (scaledRenameHom (Subring.inclusion hR1) id r₀)
    (scaledRenameHom_mem_maximalIdealMvPolynomial _ _ _ (adjoinValuation K a) (adjoinValuation K a) (fun x hx => hx)) (hτ1 g (MvPolynomial.C cc) hc.symm)
  have hF₁ := isHenselianFunctionWithResidue_comp_ringHom (scaledRenameHom (chartLocalRingHom S C) idx r₁)
    (scaledRenameHom_mem_maximalIdealMvPolynomial _ _ _ (Desingularization.restrict (normValuation Ω) K) (adjoinValuation K a) (fun x hx => hx))
    (hT.hf f ⟨(f : K), hT.le.localRing_le (show ((f : K) : Ω) ∈ D.baseChart.R from f.2)⟩ rfl)
  obtain ⟨-, hL2⟩ := D.hL
  obtain ⟨s₀, hs₀⟩ := hL2 (adjoinTuple K a).val Desingularization.SemistableReduction.FormalFlows.TowerOverChart.isPointOverValuation_val e
  have hid := eq_of_eq_at_evalPoint_mvPolynomial S.𝒜 (S.eA.symm C) μ hμ Desingularization.SemistableReduction.FormalFlows.TowerOverChart.isPointOverValuation_val hs₀ hF₀ hF₁ ?_ (Desingularization.HenselianFunctions.evalPoint (pointRingHom (S.sameElements_chartRing_productChartRing C) π) t)
    (isAdmissible_evalPoint_of_mem_centredPoints S.𝒜 hπC t ht)
  · have e1 : (fun i => pointRingHom (S.sameElements_chartRing_productChartRing C) π r₀ * t (id i)) = fun i => π₁ (levelZeroParameter D c) * s i :=
      funext fun i => ht₀ i
    have e2 : (fun i => pointRingHom (S.sameElements_chartRing_productChartRing C) π r₁ * t (idx i)) = fun i => restrictToChartRing C h₂ π ν * s (idx i) :=
      funext fun i => ht₁ (idx i)
    have e3 : (pointRingHom (S.sameElements_chartRing_productChartRing C) π).comp (chartLocalRingHom S C) = restrictToChartRing C h₂ π := RingHom.ext fun x => rfl
    simp only [evalPoint_comp_scaledRenameHom] at hid
    rw [e1, e2, e3] at hid
    exact hid
  · simp only [evalPoint_comp_scaledRenameHom]
    have e4 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.eA.symm C))).comp (Subring.inclusion hR1) =
        restrictPoint (adjoinTuple K a).val (S.𝒜.R (D.j 1)) := RingHom.ext fun x => rfl
    have e5 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.eA.symm C))).comp (chartLocalRingHom S C) = restrictPoint K.val (chartSubring C) :=
      RingHom.ext fun x => rfl
    have e6 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.eA.symm C)) r₀ *
        ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (id i))) =
        fun i => (adjoinTuple K a).val (levelZeroParameter D c : adjoinTuple K a) * s₀ i := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₀ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) =
          (adjoinTuple K a).val (levelZeroParameter D c : adjoinTuple K a) := by
        rw [← map_mul]; congr 1; exact congrArg Subtype.val e₀
      exact congrArg (· * s₀ i) this
    have e7 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.eA.symm C)) r₁ *
        ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (idx i))) =
        fun i => K.val (ν : K) * s₀ (idx i) := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₁ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) = K.val (ν : K) := by
        rw [← map_mul]; exact congrArg (fun z : S.𝒜.R (S.eA.symm C) => ((z : adjoinTuple K a) : Ω)) e₁
      exact congrArg (· * s₀ (idx i)) this
    rw [e4, e5, e6, e7, hact (adjoinTuple K a).val s₀ Desingularization.SemistableReduction.FormalFlows.TowerOverChart.isPointOverValuation_val hs₀.1]
    have h3 := hT.act K.val (fun i => s₀ (idx i)) isPointOverValuation_val (fun l => hs₀.1 (idx l))
    rw [h3]
    exact hag s₀ hs₀.1 (f : K)
end LetterActions
end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
