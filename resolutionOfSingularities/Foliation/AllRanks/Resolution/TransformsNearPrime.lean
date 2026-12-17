import Foliation.AllRanks.Resolution.ScaledFieldTransformFormula
import Foliation.AllRanks.Resolution.ActionAndReesIdeals

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

namespace TransformNear

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

def chartTransform (f : M) (n : ℤ) : ci.AdjoinRadicalAway := ci.toAdjoinRadicalAway f * ci.radicalZpow (-n)

def MemNear (q1 I : Ideal ci.chartRing) (z : ci.AdjoinRadicalAway) : Prop := ∃ u : ci.chartRing, u ∉ q1 ∧ ∃ m ∈ I, (m : ci.AdjoinRadicalAway) = (u : ci.AdjoinRadicalAway) * z

variable {ci}
variable {q1 : Ideal ci.chartRing} [hq1 : q1.IsPrime]

lemma memNear_of_mem {I : Ideal ci.chartRing} {m : ci.chartRing} (hm : m ∈ I) : TransformNear.MemNear ci q1 I m :=
  ⟨1, fun h => hq1.ne_top ((Ideal.eq_top_iff_one _).mpr h), m, hm, by simp⟩

lemma memNear_zero {I : Ideal ci.chartRing} : TransformNear.MemNear ci q1 I 0 := by
  have := TransformNear.memNear_of_mem (q1 := q1) (I.zero_mem)
  simpa using this

lemma memNear_add {I : Ideal ci.chartRing} {z z' : ci.AdjoinRadicalAway} (h : TransformNear.MemNear ci q1 I z) (h' : TransformNear.MemNear ci q1 I z') :
    TransformNear.MemNear ci q1 I (z + z') := by
  obtain ⟨u, hu, m, hm, e⟩ := h
  obtain ⟨u', hu', m', hm', e'⟩ := h'
  refine ⟨u * u', fun h => (hq1.mem_or_mem h).elim hu hu', u' * m + u * m',
    I.add_mem (I.mul_mem_left _ hm) (I.mul_mem_left _ hm'), ?_⟩
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, e, e']
  ring

lemma memNear_mul_left {I : Ideal ci.chartRing} (c : ci.chartRing) {z : ci.AdjoinRadicalAway} (h : TransformNear.MemNear ci q1 I z) :
    TransformNear.MemNear ci q1 I ((c : ci.AdjoinRadicalAway) * z) := by
  obtain ⟨u, hu, m, hm, e⟩ := h
  refine ⟨u, hu, c * m, I.mul_mem_left _ hm, ?_⟩
  simp only [MulMemClass.coe_mul, e]
  ring

lemma memNear_mono {I I' : Ideal ci.chartRing} (hI : I ≤ I') {z : ci.AdjoinRadicalAway} (h : TransformNear.MemNear ci q1 I z) : TransformNear.MemNear ci q1 I' z := by
  obtain ⟨u, hu, m, hm, e⟩ := h
  exact ⟨u, hu, m, hI hm, e⟩

lemma memNear_mul {S' : Set (ci.chartRing × ℚ)} {e f : ℚ} {z z' : ci.AdjoinRadicalAway} (h : TransformNear.MemNear ci q1 (reesOfGens S' e) z)
    (h' : TransformNear.MemNear ci q1 (reesOfGens S' f) z') : TransformNear.MemNear ci q1 (reesOfGens S' (e + f)) (z * z') := by
  obtain ⟨u, hu, m, hm, e1⟩ := h
  obtain ⟨u', hu', m', hm', e2⟩ := h'
  refine ⟨u * u', fun h => (hq1.mem_or_mem h).elim hu hu', m * m', mul_mem_rees S' hm hm', ?_⟩
  simp only [MulMemClass.coe_mul, e1, e2]
  ring

lemma memNear_chartTransform_list_prod (hw : 1 ≤ ci.denominator) (S : Set (M × ℚ)) (S' : Set (ci.chartRing × ℚ))
    (hS : ∀ p ∈ S, ∃ n : ℤ, (n : ℚ) = ci.denominator * p.2 ∧ TransformNear.MemNear ci q1 (reesOfGens S' p.2) (chartTransform ci p.1 n)) :
    ∀ l : List (M × ℚ), (∀ p ∈ l, p ∈ S) → ∃ n : ℤ, (n : ℚ) = ci.denominator * (l.map Prod.snd).sum ∧
      TransformNear.MemNear ci q1 (reesOfGens S' (l.map Prod.snd).sum) (chartTransform ci (l.map Prod.fst).prod n)
  | [], _ => ⟨0, by simp, 1, fun h => hq1.ne_top ((Ideal.eq_top_iff_one _).mpr h), 1,
      one_mem_rees S' (by simp), by simp [chartTransform, BlowupChartTransforms.radicalZpow_zero]⟩
  | p :: l, hl => by
    obtain ⟨n1, hn1, h1⟩ := hS p (hl p (List.mem_cons_self ..))
    obtain ⟨n2, hn2, h2⟩ := memNear_chartTransform_list_prod hw S S' hS l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    refine ⟨n1 + n2, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; push_cast; rw [hn1, hn2]; ring
    · simp only [List.map_cons, List.sum_cons, List.prod_cons]
      have e : chartTransform ci (p.1 * (l.map Prod.fst).prod) (n1 + n2) =
          chartTransform ci p.1 n1 * chartTransform ci (l.map Prod.fst).prod n2 := by
        unfold chartTransform
        rw [_root_.map_mul, neg_add, BlowupChartTransforms.radicalZpow_add]
        ring
      rw [e]
      exact memNear_mul h1 h2

theorem memNear_chartTransform_of_mem_rees (hw : 1 ≤ ci.denominator) (S : Set (M × ℚ)) (S' : Set (ci.chartRing × ℚ))
    (hS : ∀ p ∈ S, ∃ n : ℤ, (n : ℚ) = ci.denominator * p.2 ∧ TransformNear.MemNear ci q1 (reesOfGens S' p.2) (chartTransform ci p.1 n))
    (e : ℚ) (n : ℤ) (hn : (n : ℚ) = ci.denominator * e) (f : M) (hf : f ∈ reesOfGens S e) :
    TransformNear.MemNear ci q1 (reesOfGens S' e) (chartTransform ci f n) := by
  have hw' : (0 : ℚ) < ci.denominator := by exact_mod_cast hw
  unfold reesOfGens at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hsum, rfl⟩ := hy
    obtain ⟨N, hN, hNL⟩ := memNear_chartTransform_list_prod hw S S' hS l hl
    have hle : n ≤ N := by
      have : (n : ℚ) ≤ N := by rw [hn, hN]; exact mul_le_mul_of_nonneg_left hsum hw'.le
      exact_mod_cast this
    have e2 : chartTransform ci (l.map Prod.fst).prod n =
        ci.radical ^ (N - n).toNat * chartTransform ci (l.map Prod.fst).prod N := by
      unfold chartTransform
      rw [← BlowupChartTransforms.radicalZpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [mul_left_comm, ← BlowupChartTransforms.radicalZpow_add]
      congr 2; ring
    rw [e2]
    have := TransformNear.memNear_mul_left (q1 := q1) (ci.radicalInChart ^ (N - n).toNat) (TransformNear.memNear_mono (rees_le_rees_of_le S' hsum) hNL)
    simpa [ChartOverLowerInvariant.coe_radicalInChart] using this
  | zero => simpa [chartTransform] using (TransformNear.memNear_zero (q1 := q1) (I := reesOfGens S' e))
  | add x y _ _ hx hy =>
    have : chartTransform ci (x + y) n = chartTransform ci x n + chartTransform ci y n := by unfold chartTransform; rw [_root_.map_add, add_mul]
    rw [this]; exact TransformNear.memNear_add hx hy
  | smul c x _ hx =>
    have : chartTransform ci (c • x) n = ((algebraMap M ci.chartRing c : ci.chartRing) : ci.AdjoinRadicalAway) * chartTransform ci x n := by
      unfold chartTransform; rw [smul_eq_mul, _root_.map_mul, ChartOverLowerInvariant.coe_algebraMap_chartRing, mul_assoc]
    rw [this]; exact TransformNear.memNear_mul_left _ hx

end TransformNear

end Foliation.AllRanks.Resolution

end
