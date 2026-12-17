import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationOfReducedFiber
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartIntegerSpan
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_ge_forall_mem_range_embedding (hdir : Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Finset K) :
    ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₀ ≤ L ∧ ∀ x ∈ s, ∃ y : L.formField, L.incl y = x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L₀, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, y, hy⟩ := (hdir kk g K).2.1 L₁ a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨y, hy⟩
    · obtain ⟨y₁, hy₁⟩ := h1 x hx
      have : x ∈ L₂.incl.fieldRange := h12.2 (RingHom.mem_fieldRange.mpr ⟨y₁, hy₁⟩)
      exact RingHom.mem_fieldRange.mp this

theorem exists_ge_isChartDefinedOver_and_mem_range (hdir : Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) (L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) (x : K) :
    ∃ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L₀ ≤ L ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A ∧ ∃ y : L.formField, L.incl y = x := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨L, h0, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding hdir L₀ (insert x s)
  refine ⟨L, h0, ?_, h x (Finset.mem_insert_self x s)⟩
  have hsub : (s : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := h z (Finset.mem_insert_of_mem hz)
    exact ⟨y, trivial, hy⟩
  obtain ⟨s', -, hs'⟩ := Finset.subset_set_image_iff.mp hsub
  have h1 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L s').1
  rw [← Finset.coe_image, hs', hs] at h1
  exact h1

theorem integrallyClosedOfReducedFiber_of_formsDirected (hdir : Desingularization.SemistableReduction.LevelSubrings.FormsDirected.{u}) : Desingularization.SemistableReduction.LevelSubrings.IntegrallyClosedOfReducedFiber.{u} := by
  intro kk _ g K _ _ L₀ A hFG hred hgen x hx
  obtain ⟨n, hn⟩ := hgen x hx
  obtain ⟨L, -, hch, x', hx'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range hdir L₀ A hFG x
  have hpis : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec
  have hcA : ∀ c : g.Eb, g.vE c ≤ 1 → algebraMap g.Eb K c ∈ A := fun c hc =>
    A.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)
  have hWA : algebraMap g.Eb K L.ϖ ∈ A := hcA _ L.lt.le
  have hW0 : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).mpr L.ne
  have hp0 : L.formUniformizer ≠ 0 := fun h => hW0 (by rw [← hpis, h, map_zero])
  have step : ∀ z' : L.formField, IsIntegral A (L.incl z') → L.incl (L.formUniformizer * z') ∈ A → L.incl z' ∈ A := by
    intro z' hz hb
    obtain ⟨m, a, ha, heq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_eq_sum_of_isIntegral A (L.incl z') hz
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp at heq
      · exact h
    rw [map_mul, hpis] at hb
    have hmem : ∑ i ∈ Finset.range m, a i * algebraMap g.Eb K L.ϖ ^ (m - 1 - i) * (algebraMap g.Eb K L.ϖ * L.incl z') ^ i ∈ A :=
      sum_mem fun i _ => mul_mem (mul_mem (ha i) (pow_mem hWA _)) (pow_mem hb _)
    have hbm : (algebraMap g.Eb K L.ϖ * L.incl z') ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K L.ϖ} := by
      show _ ∈ Submodule.span A {algebraMap g.Eb K L.ϖ}
      refine Submodule.mem_span_singleton.mpr ⟨⟨_, hmem⟩, ?_⟩
      show (∑ i ∈ Finset.range m, a i * algebraMap g.Eb K L.ϖ ^ (m - 1 - i) * (algebraMap g.Eb K L.ϖ * L.incl z') ^ i) *
        algebraMap g.Eb K L.ϖ = _
      rw [mul_pow, heq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have e : algebraMap g.Eb K L.ϖ ^ m = algebraMap g.Eb K L.ϖ ^ (m - 1 - i) * algebraMap g.Eb K L.ϖ ^ i * algebraMap g.Eb K L.ϖ := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [e, mul_pow]; ring
    obtain ⟨c, hc, hbc⟩ := hred _ m hb hm ⟨L.ϖ, L.lt, hbm⟩
    have hbc' : algebraMap g.Eb K L.ϖ * L.incl z' ∈ Submodule.span A {algebraMap g.Eb K c} := hbc
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hbc'
    have hr' : (r : K) * algebraMap g.Eb K c = algebraMap g.Eb K L.ϖ * L.incl z' := hr
    have hle : A ≤ L.baseChangeSubalgebra (L.comapSubalgebra A) := le_of_eq hch
    have hrU : (r : K) ∈ L.baseChangeSubalgebra (L.comapSubalgebra A) := hle r.2
    obtain ⟨N, d, b, hdb, hrep⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sum_repr_of_mem_baseChangeSubalgebra L (L.comapSubalgebra A) (r : K) hrU
    have hrel : L.incl (L.formUniformizer * z') = ∑ i, algebraMap g.Eb K (c * d i) * L.incl (b i) := by
      rw [map_mul, hpis, ← hr', hrep, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    obtain ⟨y, hy, hyz⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_formUniformizer_mul_of_eq_sum L (L.comapSubalgebra A) (Desingularization.SemistableReduction.LevelSubrings.subfieldIntegers_subset_comapSubalgebra L A) (L.formUniformizer * z') N (fun i => c * d i) b
      (fun i => by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hdb i).1) hc) (fun i => (hdb i).2) hrel
    rw [mul_left_cancel₀ hp0 hyz]
    exact hy
  have ind : ∀ (N : ℕ) (z' : L.formField), IsIntegral A (L.incl z') → L.incl (L.formUniformizer ^ N * z') ∈ A → L.incl z' ∈ A := by
    intro N
    induction N with
    | zero => intro z' _ h; simpa using h
    | succ N ih =>
      intro z' hz h
      refine ih z' hz (step _ ?_ (by rw [← mul_assoc, ← pow_succ']; exact h))
      rw [map_mul]
      have hpA : L.incl (L.formUniformizer ^ N) ∈ A := by rw [map_pow, hpis]; exact pow_mem hWA N
      exact (isIntegral_algebraMap (R := A) (x := (⟨_, hpA⟩ : A))).mul hz
  have hπ0 : (0 : ℝ≥0) < g.vE (g.π ^ n) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).mpr (pow_ne_zero n g.π_ne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hπ0 L.lt
  rw [← hx']
  rw [← hx'] at hx hn
  refine ind N x' hx ?_
  have ht : g.vE (L.ϖ ^ N / g.π ^ n) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact (div_le_one hπ0).mpr hN.le
  have he : L.incl (L.formUniformizer ^ N * x') = algebraMap g.Eb K (L.ϖ ^ N / g.π ^ n) * (algebraMap g.Eb K (g.π ^ n) * L.incl x') := by
    rw [map_mul, map_pow, hpis, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero n g.π_ne), map_pow]
  rw [he]
  exact mul_mem (hcA _ ht) hn

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
