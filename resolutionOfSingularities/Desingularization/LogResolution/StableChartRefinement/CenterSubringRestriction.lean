import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LevelZeroMaps
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem isIsometricPoint_restrict_val : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val := fun _ => rfl

theorem restrictToCenterSubring_action_eq_of_common_factor (D : ChartTower S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e') (hℓ : ℓ.gr = groundComapSubfield κg K)
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (ν : centerSubring C)
    {T : (MvPolynomial (Fin e') (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)} (hT : IsHenselianLetterExtension ℓ D.baseChart C ν T)
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.index C))
    (μ r₀ r₁ : S.𝒜.R (S.index C)) (hμ : ((μ : adjoinTuple K a)) ≠ 0)
    (e₀ : r₀ * μ = Subring.inclusion hR1 (levelZeroElement D c)) (e₁ : r₁ * μ = toAtlasRing S C ν)
    (t : Fin e → Ω) (ht : ∀ l, ‖t l‖ ≤ 1)
    (ht₀ : ∀ l, ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₀ * t l = ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c)) * s l)
    (ht₁ : ∀ l, ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₁ * t l = ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ν) * s l) :
    restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ν * s (idx i)) := by
  have hπC : ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π ∈ S.𝒜.centredPoints Ω (S.index C) :=
    (S.mem_points_iff_isPoint_of_range_eq _ (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hC1 : S.𝒜.le (D.j 1) (S.index C) := D.chartIndex_le_index_of_isDominatedBy hC (by norm_num)
  set π₁ := (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (Subring.inclusion hR1) with hπ₁def
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1) := S.𝒜.le_R _ _ (D.hj 0)
  have hR0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (S.index C) := S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31))
  have eQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [ringHomOfAlgHom_comp_inclusion D.hasSameElements_base (S.chartRing_index_eq_centerSubalgebraAdjoin C) h hR0, hπ₁def, ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨hT₀, hρν, hπν, hm⟩ := isLetterExtension_levelZeroMap_and_action_eq D c
  have hm' := hm h01 le_rfl π₁ hπ₁ s hs
  have hb : ∀ l, ‖π₁ (levelZeroElement D c) * s l‖ ≤ 1 := fun l => D.norm_mul_le_one (hπν π₁ hπ₁) hρν (hs l)
  have hlev : D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']; exact ⟨le_rfl, _, hT₀.2.1 π₁ hπ₁ _ hb, rfl⟩
  have hM := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level hlev) (π.comp (Subalgebra.inclusion h))
  refine RingHom.ext fun f => ?_
  set g : S.𝒜.R (D.j 0) := D.hasSameElements_base.ringEquiv.symm ⟨((f : K) : Ω), h₁ f.2⟩ with hg
  have hL : restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) f = D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))) g := by
    have h2 := congrArg (fun φ => φ g) hM
    simp only [hg, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at h2
    exact h2
  rw [hL, eQ, hm']
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT₀
  obtain ⟨cc, hc⟩ := hτ3 g
  have hF₀ := isPresentedFunctionWithResidue_comp (pullPolynomial (Subring.inclusion hR1) id r₀)
    (pullPolynomial_mem_maximalIdealMvPolynomial _ _ _ (adjoinValuation K a) (adjoinValuation K a) (fun x hx => hx))
    (isGround_groundPolynomial_of_map S.𝒜 (S.index C) _ (by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨Subring.inclusion hR1 r, hr, by simp [pullPolynomial]⟩)) (hτ1 g (MvPolynomial.C cc) hc.symm)
  have hF₁ := isPresentedFunctionWithResidue_comp (pullPolynomial (toAtlasRing S C) idx r₁)
    (pullPolynomial_mem_maximalIdealMvPolynomial _ _ _ (Desingularization.restrict (normValuation Ω) K) (adjoinValuation K a) (fun x hx => hx))
    (isGround_groundPolynomial_of_map S.𝒜 (S.index C) _ (by
      rintro _ ⟨r, hr, rfl⟩
      have hr' : (r : K) ∈ ℓ.gr := hr
      rw [hℓ] at hr'
      exact ⟨toAtlasRing S C r, (S.gr_iff _).2 hr', by simp [pullPolynomial]⟩))
    (hT.hf f ⟨(f : K), hT.le.centerRing_le (show ((f : K) : Ω) ∈ D.baseChart.R from f.2)⟩ rfl)
  obtain ⟨-, hL2⟩ := D.hL
  obtain ⟨s₀, hs₀⟩ := hL2 (adjoinTuple K a).val isIsometricPoint_val e
  have hid := eq_of_eq_at_isGaussPoint S.𝒜 (S.index C) μ hμ isIsometricPoint_val hs₀ hF₀ hF₁ ?_ (Desingularization.HenselianFunctions.evalPoint (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π) t)
    (isAdmissible_evalPoint_of_mem_centredPoints S.𝒜 hπC t ht)
  · have e1 : (fun i => ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₀ * t (id i)) = fun i => π₁ (levelZeroElement D c) * s i := funext fun i => ht₀ i
    have e2 : (fun i => ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₁ * t (idx i)) = fun i => restrictToCenterSubring C h₂ π ν * s (idx i) :=
      funext fun i => ht₁ (idx i)
    have e3 : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (toAtlasRing S C) = restrictToCenterSubring C h₂ π := RingHom.ext fun x => rfl
    simp only [evalPoint_comp_pullPolynomial] at hid
    rw [e1, e2, e3] at hid
    exact hid
  · simp only [evalPoint_comp_pullPolynomial]
    have e4 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C))).comp (Subring.inclusion hR1) =
        restrictPoint (adjoinTuple K a).val (S.𝒜.R (D.j 1)) := RingHom.ext fun x => rfl
    have e5 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C))).comp (toAtlasRing S C) = restrictPoint K.val (centerSubring C) :=
      RingHom.ext fun x => rfl
    have e6 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C)) r₀ * ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (id i))) =
        fun i => (adjoinTuple K a).val (levelZeroElement D c : adjoinTuple K a) * s₀ i := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₀ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) = (adjoinTuple K a).val (levelZeroElement D c : adjoinTuple K a) := by
        rw [← map_mul]; congr 1; exact congrArg Subtype.val e₀
      exact congrArg (· * s₀ i) this
    have e7 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C)) r₁ * ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (idx i))) =
        fun i => K.val (ν : K) * s₀ (idx i) := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₁ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) = K.val (ν : K) := by
        rw [← map_mul]; exact congrArg (fun z : S.𝒜.R (S.index C) => ((z : adjoinTuple K a) : Ω)) e₁
      exact congrArg (· * s₀ (idx i)) this
    rw [e4, e5, e6, e7, hact (adjoinTuple K a).val s₀ isIsometricPoint_val hs₀.1]
    have h3 := hT.act K.val (fun i => s₀ (idx i)) isIsometricPoint_restrict_val (fun l => hs₀.1 (idx l))
    rw [h3]
    exact hag s₀ hs₀.1 (f : K)
end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower
