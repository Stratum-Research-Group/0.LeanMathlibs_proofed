import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LaurentMonomials.ModelSubalgebraCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartMonomialDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartDualDeterminant
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 1800000 in
theorem exists_basis_valuesMulIndependent_of_rank_succ (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hPM : PerronMultiplicative k Ω w)
    {r : ℕ} {x : Fin r → Ω} (hx : ∀ i, x i ≠ 0) {u : Ω} (hu : u ≠ 0)
    (hk0 : ∀ v : Option (Fin r) → ℤ, (∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial (optionVariables u x) v) = w (algebraMap k Ω γ)) → v = 0)
    (Λ : Finset (k × (Option (Fin r) → ℤ)))
    (hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2) < 1) :
    ∃ (r' : ℕ) (π' ϖ : k) (x0' : Ω) (x' : Fin r' → Ω), r' = r + 1 ∧
      π' ≠ 0 ∧ w (algebraMap k Ω π') < 1 ∧ x0' * ∏ i, x' i = algebraMap k Ω π' ∧ w x0' < 1 ∧
      ϖ ≠ 0 ∧ w (algebraMap k Ω ϖ) < 1 ∧
      (∀ i, x' i ≠ 0 ∧ w (x' i) < 1 ∧ ∃ (γ' : k) (a : Option (Fin r) → ℤ), γ' ≠ 0 ∧
        x' i = algebraMap k Ω γ' * laurentMonomial (optionVariables u x) a) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k w x' ∧
      (∀ v : Option (Fin r) → ℤ, ∃ (γ' : k) (α : Fin r' → ℤ), γ' ≠ 0 ∧
        laurentMonomial (optionVariables u x) v = algebraMap k Ω γ' * laurentMonomial x' α) ∧
      (∀ m ∈ Λ, ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x',
        algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2 = algebraMap k Ω ϖ * g) ∧
      ∃ (b : Module.Basis (Fin r' ⊕ Fin 0) ℤ (Option (Fin r) → ℤ)) (sc : Fin r' → k),
        (∀ j, sc j ≠ 0 ∧ x' j = algebraMap k Ω (sc j) * laurentMonomial (optionVariables u x) (b (.inl j))) ∧
        ∀ v, laurentMonomial (optionVariables u x) v = laurentMonomial (fun q => laurentMonomial (optionVariables u x) (b q)) (b.repr v) := by
  classical
  have hU : ∀ o, optionVariables u x o ≠ 0 := by
    intro o; cases o with
    | none => exact hu
    | some i => exact hx i
  obtain ⟨r', c', b, hrc, hind, hone, hker, hfac⟩ := hPM (Option (Fin r)) (optionVariables u x) hU
  rw [Fintype.card_option, Fintype.card_fin] at hrc
  have hc' : c' = 0 := by
    by_contra hc
    obtain ⟨γ0, hγ0, h0⟩ := hone ⟨0, by omega⟩
    exact b.ne_zero _ (hk0 _ ⟨γ0, hγ0, h0⟩)
  subst hc'
  have hr' : r' = r + 1 := by omega
  set X : Fin r' → Ω := fun j => laurentMonomial (optionVariables u x) (b (.inl j)) with hXdef
  have hdec0 : ∀ v, laurentMonomial (optionVariables u x) v = laurentMonomial X (fun j => b.repr v (.inl j)) := by
    intro v
    rw [hfac v]
    simp only [laurentMonomial, Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  have hM : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2) < s := fun m hm => by
    obtain ⟨t, h1, h2⟩ := exists_between (hΛ m hm).2
    exact ⟨t, h2, fun s hs => h1.trans_le hs⟩
  obtain ⟨t1, ht1, ht1', hΛt⟩ := exists_lt_one_forall_mem_finset Λ hM (1 / 2) (by norm_num)
  have ht1pos : 0 < t1 := lt_of_lt_of_le (by norm_num) ht1
  obtain ⟨ϖ, hϖ, hϖ1, hϖ2⟩ := exists_valuation_algebraMap_mem_Ioo hG ht1pos ht1'
  set αof : k × (Option (Fin r) → ℤ) → Fin r' → ℤ := fun m j => b.repr m.2 (.inl j) with hαof
  have hM2 : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2) < w (algebraMap k Ω ϖ) * s ^ shiftedMonomialDegree (αof m) := by
    intro m hm
    have hϖ0 : 0 < w (algebraMap k Ω ϖ) := ht1pos.trans hϖ1
    have hc : w (algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2) / w (algebraMap k Ω ϖ) < 1 :=
      (div_lt_one hϖ0).2 ((hΛt t1 le_rfl m hm).trans hϖ1)
    obtain ⟨t, htl, htc⟩ := exists_lt_one_lt_pow hc (shiftedMonomialDegree (αof m))
    refine ⟨t, htl, fun s hs => ?_⟩
    have h1 := (div_lt_iff₀ hϖ0).1 (htc.trans_le (pow_le_pow_left₀ zero_le hs _))
    exact h1.trans_eq (mul_comm _ _)
  obtain ⟨s0, hs0, hs0', hΛs⟩ := exists_lt_one_forall_mem_finset Λ hM2 (1 / 2) (by norm_num)
  have hs0pos : 0 < s0 := lt_of_lt_of_le (by norm_num) hs0
  have hX0 : ∀ j, X j ≠ 0 := fun j => laurentMonomial_ne_zero hU _
  have hXw : ∀ j, 0 < w (X j) := fun j => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hX0 j))
  have hsc : ∀ j, ∃ c : k, c ≠ 0 ∧ s0 < w (algebraMap k Ω c * X j) ∧ w (algebraMap k Ω c * X j) < 1 := by
    intro j
    obtain ⟨c, hc, h1, h2⟩ := exists_valuation_algebraMap_mem_Ioo hG (div_pos hs0pos (hXw j))
      ((div_lt_div_iff_of_pos_right (hXw j)).2 hs0')
    refine ⟨c, hc, ?_, ?_⟩
    · rw [map_mul]; exact (div_lt_iff₀ (hXw j)).1 h1
    · rw [map_mul]; exact (lt_div_iff₀ (hXw j)).1 h2
  choose sc hsc0 hsc1 hsc2 using hsc
  set x' : Fin r' → Ω := fun j => algebraMap k Ω (sc j) * X j with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => mul_ne_zero ((_root_.map_ne_zero _).2 (hsc0 j)) (hX0 j)
  have hP0 : 0 < ∏ j, w (x' j) := Finset.prod_pos fun j _ => hs0pos.trans (hsc1 j)
  have hP1 : ∏ j, w (x' j) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => (hsc2 j).le
  obtain ⟨π', hπ', hπ1, hπ2⟩ := exists_valuation_algebraMap_mem_Ioo hG (mul_pos hs0pos hP0)
    (mul_lt_of_lt_one_left hP0 hs0')
  have hprodne : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
  set x0' : Ω := algebraMap k Ω π' / ∏ j, x' j with hx0'def
  have hprod : x0' * ∏ j, x' j = algebraMap k Ω π' := div_mul_cancel₀ _ hprodne
  have hwprod : w (∏ j, x' j) = ∏ j, w (x' j) := map_prod _ _ _
  have hx0w1 : s0 < w x0' := by
    rw [hx0'def, map_div₀, hwprod, lt_div_iff₀ hP0]; exact hπ1
  have hx0w2 : w x0' < 1 := by
    rw [hx0'def, map_div₀, hwprod, div_lt_one hP0]; exact hπ2
  have hπlt : w (algebraMap k Ω π') < 1 := hπ2.trans_le hP1
  have hmonx' : ∀ α : Fin r' → ℤ, laurentMonomial x' α = algebraMap k Ω (∏ j, sc j ^ α j) * laurentMonomial X α := by
    intro α
    simp only [laurentMonomial, hx'def, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]
  have hPne : ∀ α : Fin r' → ℤ, (∏ j, sc j ^ α j) ≠ 0 := fun α =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hsc0 j)
  have hdec : ∀ v, laurentMonomial (optionVariables u x) v =
      algebraMap k Ω (1 / ∏ j, sc j ^ b.repr v (.inl j)) * laurentMonomial x' (fun j => b.repr v (.inl j)) := by
    intro v
    have hPne' : algebraMap k Ω (∏ j, sc j ^ b.repr v (.inl j)) ≠ 0 := (_root_.map_ne_zero _).2 (hPne _)
    rw [hdec0, hmonx', map_div₀, map_one]
    field_simp
  have hmem : ∀ m ∈ Λ, ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x',
      algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2 = algebraMap k Ω ϖ * g := by
    intro m hm
    let c : k := m.1 * (1 / ∏ j, sc j ^ αof m j)
    have h1 : algebraMap k Ω m.1 * laurentMonomial (optionVariables u x) m.2 =
        algebraMap k Ω c * laurentMonomial x' (αof m) := by
      rw [hdec m.2]
      simp only [c, map_mul, hαof]
      ring
    have hlt : w (algebraMap k Ω c * laurentMonomial x' (αof m)) <
        w (algebraMap k Ω ϖ) * s0 ^ shiftedMonomialDegree (αof m) := by
      rw [← h1]
      exact hΛs s0 le_rfl m hm
    obtain ⟨g, hg, heg⟩ := exists_mem_modelSubalgebra_of_valuation_lt (w := w) (s := s0) (γ := c)
      hx'0 hπ' hprod (le_of_lt hx0w1) (fun i => (hsc1 i).le) hϖ (αof m) hlt
    exact ⟨g, hg, h1.trans heg⟩
  exact ⟨r', π', ϖ, x0', x', hr', hπ', hπlt, hprod, hx0w2, hϖ, hϖ2,
    fun i => ⟨hx'0 i, hsc2 i, sc i, b (.inl i), hsc0 i, rfl⟩, valuesMulIndependent_algebraMap_mul hind hsc0,
    fun v => ⟨_, _, one_div_ne_zero (hPne _), hdec v⟩, hmem, b, sc, fun j => ⟨hsc0 j, rfl⟩, hfac⟩

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ValueMapKernels

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem memIdealSpanSupMaximalIdealOfBase_self {R : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Ω) (i : ι) :
    MemIdealSpanSupMaximalIdealOfBase R z (z i) :=
  ⟨0, 0, fun j => if j = i then 1 else 0, by simp, zero_mem _, fun j => by dsimp only; split_ifs <;> simp [one_mem, zero_mem],
    by simp⟩

theorem memIdealSpanSupMaximalIdealOfBase_algebraMap_mul {R : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] (z : ι → Ω) {ϖ : k}
    (hϖ : w (algebraMap k Ω ϖ) < 1) {g : Ω} (hg : g ∈ R) : MemIdealSpanSupMaximalIdealOfBase R z (algebraMap k Ω ϖ * g) :=
  ⟨ϖ, g, fun _ => 0, hϖ, hg, fun _ => zero_mem _, by simp⟩

theorem isMonomial_algebraMap_mul_laurentMonomial {L : IntermediateField k Ω} (C' : ValuationChart w L) {r c : ℕ} {x' : Fin r → Ω} {y' : Fin c → Ω}
    (h : C'.HasParameters x' y') {γ : k} (hγ : γ ≠ 0) (α : Fin r → ℤ) : C'.IsMonomial (algebraMap k Ω γ * laurentMonomial x' α) := by
  obtain ⟨hr, hc, hx, -⟩ := h
  refine ⟨γ, hγ, 1, one_mem _, map_one w, fun i => α (Fin.cast hr i), ?_⟩
  rw [mul_one]
  congr 1
  simp only [laurentMonomial, hx]
  exact (Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)).symm

theorem exists_isProductChart_adjoin_of_rank_succ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hPowNotInK : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' := by
  classical
  have ha : a ≠ 0 := hG.1
  have hK := C.essFiniteType
  obtain ⟨htr, hc1, -⟩ := hR K a hK hG
  obtain ⟨hrk, hres⟩ := hc1 hPowNotInK
  have hG' : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)) := by
    rcases hw with h | h
    · exact absurd (h _ C.pi_ne ▸ C.pi_lt) (lt_irrefl _)
    · exact h
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hmK : ∀ β : Fin C.r → ℤ, laurentMonomial C.x β ∈ K := fun β => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem K (fun i => C.mem_field_of_mem_ring (C.x_mem i).1) _
  have hk0 : ∀ v : Option (Fin C.r) → ℤ,
      (∃ γ : k, γ ≠ 0 ∧ w (laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) v) = w (algebraMap k Ω γ)) → v = 0 := by
    intro v hv
    refine LocalUniformization.LaurentMonomialValuation.eq_zero_of_valuation_laurentMonomial_eq_const C.valIndep v hv ?_
    obtain ⟨γ, hγ, h1⟩ := hv
    rw [LocalUniformization.LaurentMonomialValuation.laurentMonomial_optionVariables, map_mul, map_zpow₀] at h1
    have hm0 : w (laurentMonomial C.x (fun i => v (some i))) ≠ 0 := (Valuation.ne_zero_iff w).2 (laurentMonomial_ne_zero hx0 _)
    have ha0 : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
    have hz : w a ^ v none ≠ 0 := zpow_ne_zero _ ha0
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · apply hPowNotInK (-v none).toNat (by omega) (laurentMonomial C.x (fun i => v (some i)) / algebraMap k Ω γ)
        (div_mem (hmK _) (IntermediateField.algebraMap_mem K γ))
      rw [map_div₀, ← h1, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      field_simp
    · apply hPowNotInK (v none).toNat (by omega) (algebraMap k Ω γ / laurentMonomial C.x (fun i => v (some i)))
        (div_mem (IntermediateField.algebraMap_mem K γ) (hmK _))
      rw [map_div₀, ← h1, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      field_simp
  set v0 : Option (Fin C.r) → ℤ := fun o => o.elim 0 (fun _ => -1) with hv0
  have hx0eq : C.x0 = algebraMap k Ω C.π * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) v0 := by
    rw [LocalUniformization.LaurentMonomialValuation.laurentMonomial_optionVariables]
    have hp : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
    rw [← C.prod_eq]
    simp only [hv0, Option.elim, zpow_zero, mul_one, laurentMonomial, zpow_neg, zpow_one, Finset.prod_inv_distrib]
    field_simp
  set Λ : Finset (k × (Option (Fin C.r) → ℤ)) := insert (C.π, v0)
    (Finset.univ.image fun i : Fin C.r => ((1 : k), (Pi.single (some i) 1 : Option (Fin C.r) → ℤ))) with hΛdef
  have hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) m.2) < 1 := by
    intro m hm
    rcases Finset.mem_insert.1 hm with rfl | hm
    · exact ⟨C.pi_ne, by rw [← hx0eq]; exact C.x0_mem.2⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hm
      refine ⟨one_ne_zero, ?_⟩
      rw [map_one, one_mul, laurentMonomial_single]
      exact (C.x_mem i).2
  obtain ⟨r', π', ϖ, x0', x', hr', hπ', hπlt, hprod, hx0w, hϖ, hϖlt, hx', hVI, hdec, hΛ', b, sc, hsc, hfac⟩ :=
    LocalUniformization.LaurentMonomialValuation.exists_basis_valuesMulIndependent_of_rank_succ hG' hP hx0 ha hk0 Λ hΛ
  have huK : ∀ o, LocalUniformization.LaurentMonomialValuation.optionVariables a C.x o ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := fun o => by
    cases o
    · exact (le_sup_right : k⟮a⟯ ≤ K ⊔ k⟮a⟯) (mem_adjoin_simple_self k a)
    · exact (le_sup_left : K ≤ K ⊔ k⟮a⟯) (C.mem_field_of_mem_ring (C.x_mem _).1)
  have hx'K : ∀ j, x' j ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
    intro j
    rw [(hsc j).2]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ huK _)
  have hp' : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hx' j).1
  have hx0'eq : x0' = algebraMap k Ω π' * laurentMonomial x' (fun _ => -1) := by
    simp only [laurentMonomial, zpow_neg, zpow_one, Finset.prod_inv_distrib]
    rw [← hprod]; field_simp
  have hx0'K : x0' ∈ (K ⊔ k⟮a⟯ : IntermediateField k Ω) := by
    rw [hx0'eq]; exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ hx'K _)
  set s : Finset Ω := insert x0' (Finset.univ.image x') with hs
  set R' := localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) (s : Set Ω)) with hR'
  have hCR : C.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hsR : ∀ z ∈ s, z ∈ R' := fun z hz =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) _ ≤ _) (Algebra.subset_adjoin (Finset.mem_coe.2 hz)))
  have hx's : ∀ j, x' j ∈ s := fun j => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hx'R : ∀ j, x' j ∈ R' := fun j => hsR _ (hx's j)
  have hx0'R : x0' ∈ R' := hsR _ (Finset.mem_insert_self _ _)
  have hTpR : Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w x0' x' ≤ R' := Algebra.adjoin_le (by
    rintro z (rfl | ⟨j, rfl⟩)
    · exact hx0'R
    · exact hx'R j)
  have hK'eq : (K ⊔ k⟮a⟯ : IntermediateField k Ω) = K ⊔ IntermediateField.adjoin k (s : Set Ω) := by
    apply le_antisymm
    · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
      obtain ⟨γ', α, -, he⟩ := hdec (Pi.single none 1)
      rw [laurentMonomial_single] at he
      change a = _ at he
      rw [he]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators.laurentMonomial_mem _ (fun j =>
        (le_sup_right : IntermediateField.adjoin k _ ≤ _)
          (IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 (hx's j)))) _)
    · refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.2 ?_)
      intro z hz
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with hz0 | hz
      · rw [hz0]; exact hx0'K
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact hx'K j
  have hInC : ∀ m ∈ Λ, MemIdealSpanSupMaximalIdealOfBase R' (maxIdealGenerators x0' x' C.y) (algebraMap k Ω m.1 * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) m.2) := by
    intro m hm
    obtain ⟨g, hg, he⟩ := hΛ' m hm
    rw [he]; exact memIdealSpanSupMaximalIdealOfBase_algebraMap_mul _ hϖlt (hTpR hg)
  obtain ⟨C', hC'R, hC'xy, hC'W, -⟩ := hS K (K ⊔ k⟮a⟯) C s r' C.c π' x0' x' C.y R' hK'eq rfl
    (fun z hz => by
      rcases Finset.mem_insert.1 hz with hz0 | hz
      · rw [hz0]; exact hx0w.le
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hx' j).2.1.le)
    hπ' hπlt hprod ⟨hx0'R, hx0w⟩ (fun i => ⟨hx'R i, (hx' i).2.1⟩) (fun j => ⟨hCR (C.y_mem j).1, (C.y_mem j).2⟩)
    (fun z hz => ⟨0, zero_mem _, by
      rw [sub_zero]
      rcases Finset.mem_insert.1 hz with hz0 | hz
      · rw [hz0]; exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inl ())
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inl j))⟩)
    (fun i => by
      rcases i with ⟨⟩ | i | j
      · show MemIdealSpanSupMaximalIdealOfBase R' _ C.x0
        rw [hx0eq]; exact hInC _ (Finset.mem_insert_self _ _)
      · show MemIdealSpanSupMaximalIdealOfBase R' _ (C.x i)
        have hh := hInC ((1 : k), (Pi.single (some i) 1 : Option (Fin C.r) → ℤ))
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
        rw [map_one, one_mul, laurentMonomial_single] at hh
        exact hh
      · show MemIdealSpanSupMaximalIdealOfBase R' _ (C.y j)
        exact memIdealSpanSupMaximalIdealOfBase_self (maxIdealGenerators x0' x' C.y) (Sum.inr (Sum.inr j)))
    hVI (by rw [hrk, ← C.r_eq, hr']) (by rw [hres]; exact C.s_eq)
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← C.dim_eq, hr']; push_cast; ring)
  have hCR' : C.R ≤ C'.R := hC'R ▸ hCR
  have humono : ∀ o, C'.IsMonomial (prependFrame C a o) := by
    intro o
    obtain ⟨γ', α, hγ', he⟩ := hdec (Pi.single o 1)
    rw [laurentMonomial_single] at he
    change prependFrame C a o = _ at he
    rw [he]; exact isMonomial_algebraMap_mul_laurentMonomial C' hC'xy hγ' α
  have hx'fun : x' = fun j => algebraMap k Ω (sc j) * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) (b (.inl j)) :=
    funext fun j => (hsc j).2
  have hUne : ∀ o, LocalUniformization.LaurentMonomialValuation.optionVariables a C.x o ≠ 0 := by
    intro o; cases o
    · exact ha
    · exact hx0 _
  have hT' : ∀ z ∈ (s : Set Ω), ∃ (c : k) (α : Option (Fin C.r) → ℤ), c ≠ 0 ∧
      z = algebraMap k Ω c * laurentMonomial (LocalUniformization.LaurentMonomialValuation.optionVariables a C.x) α := by
    intro z hz
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with hz0 | hz
    · rw [hz0]
      refine ⟨π' * ∏ j, sc j ^ (-1 : ℤ), ∑ j, (-1 : ℤ) • b (.inl j),
        mul_ne_zero hπ' (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hsc j).1), ?_⟩
      rw [hx0'eq, laurentMonomial_sum hUne]
      simp only [laurentMonomial_zsmul]
      rw [hx'fun]
      simp only [laurentMonomial, mul_zpow, Finset.prod_mul_distrib, map_mul, map_prod, map_zpow₀]
      ring
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨sc j, b (.inl j), (hsc j).1, (hsc j).2⟩
  refine ⟨C', hCR', humono none, fun i => humono (some i),
    hasMonomialDenominator_adjoin_of_isMonomial C C' ha (s : Set Ω) hC'R hT' hCR' humono, ?_⟩
  obtain ⟨hr, hc, hxC', hyC'⟩ := hC'xy
  obtain ⟨hs', hWC'⟩ := hC'W
  let ψ : Option (Fin C.r) ≃ Fin r' ⊕ Fin 0 := Fintype.equivOfCardEq (by simp [hr'])
  let E : Option (Fin C.r) ⊕ (Fin C.c ⊕ Fin C.s) ≃ C'.CoordinateIndex :=
    Equiv.sumCongr (ψ.trans ((Equiv.sumEmpty (Fin r') (Fin 0)).trans (finCongr hr.symm)))
      (Equiv.sumCongr (finCongr hc.symm) (finCongr hs'.symm))
  exact exists_equiv_valuation_det_dual_eq_one_of_const_mul C C' ha ψ b hfac E (Sum.elim sc fun l => l.elim0)
    (by rintro (j | l); exacts [(hsc j).1, l.elim0])
    (by
      rintro (j | l)
      · simp [E, ValuationChart.coord, hxC']; exact (hsc j).2
      · exact l.elim0)
    (by
      rintro (j | l)
      · simp [E, ValuationChart.logScale, hxC']
        rw [← map_mul, show algebraMap k Ω (sc j) * laurentMonomial (prependFrame C a) (b (Sum.inl j)) = x' j from (hsc j).2.symm,
          div_self ((Valuation.ne_zero_iff w).2 (hx' j).1)]
      · exact l.elim0)
    (by rintro (j | l) <;> simp [E, ValuationChart.coord, hyC', hWC'])
    (by rintro (j | l) <;> rfl)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
