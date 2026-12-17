import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ValuationExtensionForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.QuotientPowUniformizer
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.MaximalRepresentation
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField)

theorem FunctionFieldForm.exists_valuation_lt_one_add_eq_mul {c c' : g.Eb} {w w' : K} (hc : g.vE c < 1) (hw : w ∈ L.baseChangeSubalgebra S) (hc' : g.vE c' < 1)
    (hw' : w' ∈ L.baseChangeSubalgebra S) : ∃ c'' : g.Eb, g.vE c'' < 1 ∧ ∃ w'' ∈ L.baseChangeSubalgebra S,
      algebraMap g.Eb K c * w + algebraMap g.Eb K c' * w' = algebraMap g.Eb K c'' * w'' := by
  obtain ⟨c₀, hc₀, d, hd, hcd⟩ := exists_common_factor_of_valuation_lt_one ![c, c'] (fun i => by fin_cases i <;> simp [hc, hc'])
  refine ⟨c₀, hc₀, algebraMap g.Eb K (d 0) * w + algebraMap g.Eb K (d 1) * w',
    (L.baseChangeSubalgebra S).add_mem ((L.baseChangeSubalgebra S).mul_mem (L.algebraMap_mem_baseChangeSubalgebra S (hd 0)) hw)
      ((L.baseChangeSubalgebra S).mul_mem (L.algebraMap_mem_baseChangeSubalgebra S (hd 1)) hw'), ?_⟩
  have h0 := hcd 0
  have h1 := hcd 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [h0, h1]
  simp only [map_mul]
  ring

theorem FunctionFieldForm.exists_eq_uniformizerForm_mul_of_inclusion_eq_mul (hS : IntegersSplitOverLevelIntegers.{u}) (hL : LinearIndepOverFieldFormOfLevelField.{u}) (hO : L.integerImage ⊆ S) {x : L.FormField} {c : g.Eb}
    (hc : g.vE c < 1) {w : K} (hw : w ∈ L.baseChangeSubalgebra S) (h : L.incl x = algebraMap g.Eb K c * w) :
    ∃ s ∈ S, x = L.uniformizerForm * s := by
  obtain ⟨n, d, s, hd, hs, rfl⟩ := L.exists_eq_sum_of_mem_baseChangeSubalgebra S hw
  have hm : ∀ i, g.vE (c * d i) ≤ 1 := fun i => by
    rw [map_mul]; exact mul_le_one' hc.le (hd i)
  obtain ⟨M, e, a, α, he0, hele, hind, ha, hα, hmd, hsum⟩ := L.exists_sum_eq_sum_linearIndepOverLevelField hS (fun i => c * d i) hm
  have hx' : L.incl x = ∑ j, algebraMap g.Eb K (e j) * L.incl (∑ i, α i j * s i) := by
    rw [h, ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_mul]; ring
  have hite : ∑ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then x else 0) = L.incl x := by
    rw [Finset.sum_eq_single (0 : Fin (M + 1))]
    · simp [he0]
    · intro j _ hj; simp [hj]
    · simp
  have hy' := hL kk g K L (M + 1) e (fun j => (∑ i, α i j * s i) - if j = 0 then x else 0) hind (by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, hite, ← hx', sub_self])
  have hy0 : ∑ i, α i 0 * s i = x := by simpa [sub_eq_zero] using hy' 0
  have hyj : ∀ j : Fin M, ∑ i, α i j.succ * s i = 0 := fun j => by
    simpa [Fin.succ_ne_zero] using hy' j.succ
  choose r hrE hr1 hr using fun j => g.exists_zero_or_valuation_one_mem_discreteSubfield_sub_lt_one (e j) (hele j)
  have hr1' : ∀ j, g.vE (r j) ≤ 1 := fun j => by rcases hr1 j with h | h <;> simp [h]
  let ρ' : Fin (M + 1) → L.FormField := fun j => algebraMap L.E L.FormField ⟨r j, L.le (hrE j)⟩
  have hρi : ∀ j, L.incl (ρ' j) = algebraMap g.Eb K (r j) := fun j => L.compat ⟨r j, L.le (hrE j)⟩
  have hqE : ∀ i, (∑ j, a i j * r j) ∈ L.E := fun i =>
    sum_mem fun j _ => mul_mem (ha i j).1 (L.le (hrE j))
  have hqlt : ∀ i, g.vE (∑ j, a i j * r j) < 1 := fun i => by
    have h1 : g.vE (c * d i - ∑ j, a i j * r j) < 1 := by
      rw [hmd i, ← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt g.vE one_ne_zero fun j _ => ?_
      rw [← mul_sub, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (ha i j).2) (hr j)
    have h2 : g.vE (c * d i) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hd i)) hc
    have h3 := Valuation.map_sub g.vE (c * d i) (c * d i - ∑ j, a i j * r j)
    rw [sub_sub_cancel] at h3
    exact lt_of_le_of_lt h3 (max_lt h2 h1)
  choose z hzE hz1 hqz using fun i => L.unif _ (hqE i) (hqlt i)
  choose ζ hζ using fun i => L.exists_inclusion_eq_algebraMap_of_mem_subfield (z i) (hzE i)
  have hA : ∑ j, ρ' j * (∑ i, α i j * s i) = ρ' 0 * x := by
    rw [Fin.sum_univ_succ, hy0]
    simp [hyj]
  have hB : L.incl (∑ j, ρ' j * (∑ i, α i j * s i)) = L.incl (L.uniformizerForm * ∑ i, ζ i * s i) := by
    have hq' : ∀ i, algebraMap g.Eb K (∑ j, a i j * r j) =
        algebraMap g.Eb K L.ϖ * L.incl (ζ i) := fun i => by rw [hζ i, ← map_mul, ← hqz i]
    simp only [map_sum, map_mul, hρi, hα, L.inclusion_uniformizerForm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← hq' i]
    simp only [map_sum, map_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hA] at hB
  have hC := L.incl.injective hB
  have hr0 : r 0 ≠ 0 := by
    rintro h0
    have := hr 0
    rw [he0, h0, sub_zero, map_one] at this
    exact lt_irrefl _ this
  have hr0' : ρ' 0 ≠ 0 := (map_ne_zero _).2 (fun h => hr0 (congrArg Subtype.val h))
  have hv0 : g.vE (r 0) = 1 := (hr1 0).resolve_left hr0
  have hinv : L.valuation (⟨r 0, L.le (hrE 0)⟩ : L.E)⁻¹ ≤ 1 := by
    rw [map_inv₀]; show (g.vE (r 0))⁻¹ ≤ 1; rw [hv0, inv_one]
  have hρinv : (ρ' 0)⁻¹ ∈ S := by
    show (algebraMap L.E L.FormField ⟨r 0, L.le (hrE 0)⟩)⁻¹ ∈ S
    rw [← map_inv₀]; exact S.algebraMap_mem (⟨(⟨r 0, L.le (hrE 0)⟩ : L.E)⁻¹, hinv⟩ : L.valuation.integer)
  refine ⟨(ρ' 0)⁻¹ * ∑ i, ζ i * s i, S.mul_mem hρinv
    (Subalgebra.sum_mem _ fun i _ => S.mul_mem (hO (L.mem_integerImage_of_inclusion_eq_algebraMap ⟨hzE i, hz1 i⟩ (hζ i))) (hs i)), ?_⟩
  rw [mul_left_comm, ← hC, ← mul_assoc, inv_mul_cancel₀ hr0', one_mul]
end

theorem specialFiberMemIffForm : SpecialFiberMemIffForm.{u} := by
  intro kk _ g K _ _ L R hV hP J' x hJ hx
  have hO : L.integerImage ⊆ L.restrictSubalgebra R := by
    rintro y ⟨z, _, hle, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact R.algebraMap_mem (⟨z, hle⟩ : g.vE.integer)
  have hpis : L.uniformizerForm ∈ L.restrictSubalgebra R := hO ⟨L.ϖ, L.mem, L.lt.le, L.inclusion_uniformizerForm⟩
  have hIS : ∀ a ∈ Submodule.span (L.restrictSubalgebra R) (J' ∪ {L.uniformizerForm}), a ∈ L.restrictSubalgebra R := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact hJ hy
      · rw [Set.mem_singleton_iff.1 hy]; exact hpis
    | zero => exact Subalgebra.zero_mem _
    | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
    | smul s y _ hy => exact Subalgebra.mul_mem _ s.2 hy
  constructor
  · intro h
    have h' : L.incl x ∈ Submodule.span R (L.incl '' J' ∪ {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) := h
    have key : ∀ z, z ∈ Submodule.span R (L.incl '' J' ∪ {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c}) →
        z ∈ R ∧ ∃ a ∈ Submodule.span (L.restrictSubalgebra R) (J' ∪ {L.uniformizerForm}), ∃ c : g.Eb, g.vE c < 1 ∧ ∃ w ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R),
          ∃ v ∈ R, z = L.incl a + algebraMap g.Eb K c * w + algebraMap g.Eb K L.ϖ * v := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨j, hj, rfl⟩ | ⟨c, hc, rfl⟩
        · have hjR : L.incl j ∈ R := hJ hj
          exact ⟨hjR, j, Submodule.subset_span (Or.inl hj), 0, by simp, 0, Subalgebra.zero_mem _, 0, R.zero_mem, by simp⟩
        · exact ⟨R.algebraMap_mem (⟨c, hc.le⟩ : g.vE.integer), 0, Submodule.zero_mem _, c, hc, 1, Subalgebra.one_mem _,
            0, R.zero_mem, by simp⟩
      | zero => exact ⟨R.zero_mem, 0, Submodule.zero_mem _, 0, by simp, 0, Subalgebra.zero_mem _, 0, R.zero_mem, by simp⟩
      | add z z' _ _ hz hz' =>
        obtain ⟨hzR, a, ha, c, hc, w, hw, v, hv, rfl⟩ := hz
        obtain ⟨hzR', a', ha', c', hc', w', hw', v', hv', rfl⟩ := hz'
        obtain ⟨c'', hc'', w'', hw'', he⟩ := L.exists_valuation_lt_one_add_eq_mul (L.restrictSubalgebra R) hc hw hc' hw'
        refine ⟨R.add_mem hzR hzR', a + a', Submodule.add_mem _ ha ha', c'', hc'', w'', hw'', v + v', R.add_mem hv hv', ?_⟩
        rw [map_add]; linear_combination he
      | smul r z _ hz =>
        obtain ⟨hzR, a, ha, c, hc, w, hw, v, hv, rfl⟩ := hz
        obtain ⟨y, hy, hry⟩ := (quotientPowUniformizerEqForm kk g K L R hV hP 1).1 r r.2
        obtain ⟨ρ, hρ⟩ := Submodule.mem_span_singleton.1
          (show (r : K) - y ∈ Submodule.span R {algebraMap g.Eb K (L.ϖ ^ 1)} from hry)
        have hρ' : (ρ : K) * algebraMap g.Eb K L.ϖ = (r : K) - y := by
          have := hρ; rw [pow_one] at this; exact this
        obtain ⟨s, hs, c₀, hc₀, w₀, hw₀, hys⟩ := L.exists_eq_inclusion_add_mul_of_mem_baseChangeSubalgebra (L.restrictSubalgebra R) hy
        have haS := hIS a ha
        obtain ⟨c'', hc'', w'', hw'', he⟩ := L.exists_valuation_lt_one_add_eq_mul (L.restrictSubalgebra R) hc₀
          ((L.baseChangeSubalgebra _).mul_mem hw₀ (L.inclusion_mem_baseChangeSubalgebra _ haS)) hc ((L.baseChangeSubalgebra _).mul_mem hy hw)
        have hyR : y ∈ R := Algebra.adjoin_le (by rintro _ ⟨q, hq, rfl⟩; exact hq) hy
        refine ⟨R.mul_mem r.2 hzR, s * a, Submodule.smul_mem _ (⟨s, hs⟩ : L.restrictSubalgebra R) ha, c'', hc'', w'', hw'',
          (ρ : K) * (L.incl a + algebraMap g.Eb K c * w + algebraMap g.Eb K L.ϖ * v) + y * v,
          R.add_mem (R.mul_mem ρ.2 hzR) (R.mul_mem hyR hv), ?_⟩
        show (r : K) * (L.incl a + algebraMap g.Eb K c * w + algebraMap g.Eb K L.ϖ * v) = _
        rw [map_mul]
        linear_combination he + (L.incl a) * hys - (L.incl a + algebraMap g.Eb K c * w + algebraMap g.Eb K L.ϖ * v) * hρ'
    obtain ⟨-, a, ha, c, hc, w, hw, v, hv, hxe⟩ := key _ h'
    have haS := hIS a ha
    have hxa : x - a ∈ L.restrictSubalgebra R := Subalgebra.sub_mem _ hx haS
    have htA : L.incl (x - a) - algebraMap g.Eb K c * w ∈ L.baseChangeSubalgebra (L.restrictSubalgebra R) :=
      Subalgebra.sub_mem _ (L.inclusion_mem_baseChangeSubalgebra _ hxa) ((L.baseChangeSubalgebra _).mul_mem (L.algebraMap_mem_baseChangeSubalgebra _ hc.le) hw)
    have htR : L.incl (x - a) - algebraMap g.Eb K c * w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K (L.ϖ ^ 1)} := by
      have htv : L.incl (x - a) - algebraMap g.Eb K c * w = v * algebraMap g.Eb K (L.ϖ ^ 1) := by
        rw [map_sub, hxe, pow_one]; ring
      rw [htv]
      exact Submodule.mem_span_singleton.2 ⟨⟨v, hv⟩, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1
      (show L.incl (x - a) - algebraMap g.Eb K c * w ∈ Submodule.span (L.baseChangeSubalgebra (L.restrictSubalgebra R)) {algebraMap g.Eb K (L.ϖ ^ 1)}
        from (quotientPowUniformizerEqForm kk g K L R hV hP 1).2 _ htA htR)
    have hu' : (u : K) * algebraMap g.Eb K L.ϖ = L.incl (x - a) - algebraMap g.Eb K c * w := by
      have := hu; rw [pow_one] at this; exact this
    obtain ⟨c'', hc'', w'', hw'', he⟩ := L.exists_valuation_lt_one_add_eq_mul (L.restrictSubalgebra R) hc hw L.lt u.2
    have hfin : L.incl (x - a) = algebraMap g.Eb K c'' * w'' := by
      rw [← he]; linear_combination (-1 : K) * hu'
    obtain ⟨s', hs', hxs⟩ := L.exists_eq_uniformizerForm_mul_of_inclusion_eq_mul (L.restrictSubalgebra R) integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField hO hc'' hw'' hfin
    have e : x = a + s' * L.uniformizerForm := by linear_combination hxs
    rw [e]
    exact Submodule.add_mem _ ha (Submodule.smul_mem _ (⟨s', hs'⟩ : L.restrictSubalgebra R)
      (Submodule.subset_span (Set.mem_union_right _ rfl)))
  · intro h
    have h' : x ∈ Submodule.span (L.restrictSubalgebra R) (J' ∪ {L.uniformizerForm}) := h
    clear h hx
    show L.incl x ∈ Submodule.span R (L.incl '' J' ∪ {y | ∃ c : g.Eb, g.vE c < 1 ∧ y = algebraMap g.Eb K c})
    induction h' using Submodule.span_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact Submodule.subset_span (Or.inl ⟨y, hy, rfl⟩)
      · rw [Set.mem_singleton_iff.1 hy, L.inclusion_uniformizerForm]
        exact Submodule.subset_span (Or.inr ⟨L.ϖ, L.lt, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul s y _ hy =>
      show L.incl ((s : L.FormField) * y) ∈ _
      rw [map_mul]
      exact Submodule.smul_mem _ (⟨L.incl s, s.2⟩ : R) hy

end Desingularization.SemistableReduction.LevelIdeals
