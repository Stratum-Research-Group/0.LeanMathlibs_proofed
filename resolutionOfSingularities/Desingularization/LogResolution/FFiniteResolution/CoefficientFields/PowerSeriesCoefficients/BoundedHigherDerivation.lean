import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseOperatorBound
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def ConvergesTo (s : ℕ → Ω) (f : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → w (f - s N) < ε

theorem convergesTo_const (a : Ω) : ConvergesTo w (fun _ => a) a := fun ε hε => ⟨0, fun N _ => by simpa using hε⟩

theorem convergesTo_unique {s : ℕ → Ω} {f g : Ω} (hf : ConvergesTo w s f) (hg : ConvergesTo w s g) : f = g := by
  by_contra hne
  have hpos : 0 < w (f - g) := by
    rw [pos_iff_ne_zero]; intro h; exact hne (sub_eq_zero.1 ((Valuation.zero_iff w).1 h))
  obtain ⟨N1, h1⟩ := hf _ hpos
  obtain ⟨N2, h2⟩ := hg _ hpos
  have a := h1 (max N1 N2) (le_max_left _ _)
  have b := h2 (max N1 N2) (le_max_right _ _)
  have e : f - g = (f - s (max N1 N2)) - (g - s (max N1 N2)) := by ring
  have h3 := w.map_sub (f - s (max N1 N2)) (g - s (max N1 N2))
  rw [← e] at h3
  exact absurd (lt_of_le_of_lt h3 (max_lt a b)) (lt_irrefl _)

theorem convergesTo_comp_add_right {s : ℕ → Ω} {f : Ω} (hf : ConvergesTo w s f) (k : ℕ) : ConvergesTo w (fun N => s (N + k)) f := by
  intro ε hε
  obtain ⟨N0, h⟩ := hf ε hε
  exact ⟨N0, fun N hN => h (N + k) (by omega)⟩

theorem convergesTo_add {s t : ℕ → Ω} {f g : Ω} (hf : ConvergesTo w s f) (hg : ConvergesTo w t g) :
    ConvergesTo w (fun N => s N + t N) (f + g) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf ε hε
  obtain ⟨N2, h2⟩ := hg ε hε
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have e : f + g - (s N + t N) = (f - s N) + (g - t N) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN)))

theorem convergesTo_sub {s t : ℕ → Ω} {f g : Ω} (hf : ConvergesTo w s f) (hg : ConvergesTo w t g) :
    ConvergesTo w (fun N => s N - t N) (f - g) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hf ε hε
  obtain ⟨N2, h2⟩ := hg ε hε
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have e : f - g - (s N - t N) = (f - s N) - (g - t N) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (h1 N (le_of_max_le_left hN)) (h2 N (le_of_max_le_right hN)))

theorem convergesTo_mul {s t : ℕ → Ω} {f g : Ω} (hf : ConvergesTo w s f) (hg : ConvergesTo w t g) :
    ConvergesTo w (fun N => s N * t N) (f * g) := by
  intro ε hε
  set M : ℝ≥0 := max (max (w f) (w g)) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  set δ : ℝ≥0 := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε hM0)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / M := min_le_right _ _
  have hεM : ε / M ≤ ε := by rw [div_le_iff₀ hM0]; exact le_mul_of_one_le_right (by positivity) hM1
  obtain ⟨N1, h1⟩ := hf δ hδ0
  obtain ⟨N2, h2⟩ := hg δ hδ0
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have a := h1 N (le_of_max_le_left hN)
  have b := h2 N (le_of_max_le_right hN)
  have e : f * g - s N * t N = f * (g - t N) + (f - s N) * g - (f - s N) * (g - t N) := by ring
  rw [e]
  have t1 : w (f * (g - t N)) < ε := by
    rw [map_mul]
    calc w f * w (g - t N) ≤ M * w (g - t N) := by
          gcongr; exact le_trans (le_max_left _ _) (le_max_left _ _)
      _ < M * (ε / M) := by gcongr; exact lt_of_lt_of_le b hδε
      _ = ε := by field_simp
  have t2 : w ((f - s N) * g) < ε := by
    rw [map_mul, mul_comm]
    calc w g * w (f - s N) ≤ M * w (f - s N) := by
          gcongr; exact le_trans (le_max_right _ _) (le_max_left _ _)
      _ < M * (ε / M) := by gcongr; exact lt_of_lt_of_le a hδε
      _ = ε := by field_simp
  have t3 : w ((f - s N) * (g - t N)) < ε := by
    rw [map_mul]
    calc w (f - s N) * w (g - t N) ≤ w (f - s N) * 1 := by gcongr; exact le_trans (le_of_lt b) hδ1
      _ < ε := by rw [mul_one]; exact lt_of_lt_of_le a (hδε.trans hεM)
  exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt t1 t2)) t3)

theorem convergesTo_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) {s : ι → ℕ → Ω} {f : ι → Ω}
    (h : ∀ i ∈ S, ConvergesTo w (s i) (f i)) : ConvergesTo w (fun N => ∑ i ∈ S, s i N) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using convergesTo_const w (0 : Ω)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact convergesTo_add w (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

structure IsBoundedHigherDerivation (R : Subring Ω) (D : ℕ → Ω → Ω) (r0 : ℝ≥0) : Prop where
  mem : ∀ j, ∀ a ∈ R, D j a ∈ R
  add : ∀ j, ∀ a ∈ R, ∀ b ∈ R, D j (a + b) = D j a + D j b
  mul : ∀ j, ∀ a ∈ R, ∀ b ∈ R, D j (a * b) = ∑ i ∈ Finset.range (j + 1), D i a * D (j - i) b
  zero : ∀ a ∈ R, D 0 a = a
  pos : 0 < r0
  bd : ∀ j, ∀ a ∈ R, w (D j a) * r0 ^ j ≤ w a

variable {w}
variable {R : Subring Ω} {D : ℕ → Ω → Ω} {r0 : ℝ≥0}

theorem IsBoundedHigherDerivation.map_sub (hD : IsBoundedHigherDerivation w R D r0) (j : ℕ) {a b : Ω} (ha : a ∈ R) (hb : b ∈ R) :
    D j (a - b) = D j a - D j b := by
  have := hD.add j (a - b) (R.sub_mem ha hb) b hb
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem IsBoundedHigherDerivation.valuation_apply_lt_of_lt_mul_pow (hD : IsBoundedHigherDerivation w R D r0) (j : ℕ) {a : Ω} (ha : a ∈ R) {ε : ℝ≥0}
    (h : w a < ε * r0 ^ j) : w (D j a) < ε := by
  have h1 := lt_of_le_of_lt (hD.bd j a ha) h
  exact lt_of_mul_lt_mul_right h1 (by positivity)

theorem IsBoundedHigherDerivation.exists_convergesTo_apply (hD : IsBoundedHigherDerivation w R D r0) (hc : ThickLocalUniformization.IsCompleteValuation w) (j : ℕ) {s : ℕ → Ω} (hs : ∀ N, s N ∈ R)
    {f : Ω} (hf : ConvergesTo w s f) : ∃ y, ConvergesTo w (fun N => D j (s N)) y := by
  obtain ⟨y, hy⟩ := hc (fun N => D j (s N)) (by
    intro ε hε
    have hr : 0 < ε * r0 ^ j := mul_pos hε (pow_pos hD.pos j)
    obtain ⟨N0, h0⟩ := hf _ hr
    refine ⟨N0, fun m hm n hn => ?_⟩
    rw [← hD.map_sub j (hs m) (hs n)]
    refine hD.valuation_apply_lt_of_lt_mul_pow j (R.sub_mem (hs m) (hs n)) ?_
    have e : s m - s n = (f - s n) - (f - s m) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (h0 n hn) (h0 m hm)))
  refine ⟨y, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun n hn => by rw [Valuation.map_sub_swap]; exact hN n hn⟩

theorem IsBoundedHigherDerivation.eq_of_convergesTo_of_convergesTo (hD : IsBoundedHigherDerivation w R D r0) (j : ℕ) {s s' : ℕ → Ω} (hs : ∀ N, s N ∈ R) (hs' : ∀ N, s' N ∈ R)
    {f y y' : Ω} (hf : ConvergesTo w s f) (hf' : ConvergesTo w s' f) (hy : ConvergesTo w (fun N => D j (s N)) y)
    (hy' : ConvergesTo w (fun N => D j (s' N)) y') : y = y' := by
  have h1 := convergesTo_sub w hy hy'
  have h2 : ConvergesTo w (fun N => D j (s N) - D j (s' N)) 0 := by
    intro ε hε
    have hr : 0 < ε * r0 ^ j := mul_pos hε (pow_pos hD.pos j)
    obtain ⟨N1, a1⟩ := hf _ hr
    obtain ⟨N2, a2⟩ := hf' _ hr
    refine ⟨max N1 N2, fun N hN => ?_⟩
    rw [zero_sub, Valuation.map_neg]
    show w (D j (s N) - D j (s' N)) < ε
    rw [← hD.map_sub j (hs N) (hs' N)]
    refine hD.valuation_apply_lt_of_lt_mul_pow j (R.sub_mem (hs N) (hs' N)) ?_
    have e : s N - s' N = (f - s' N) - (f - s N) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt (a2 N (le_of_max_le_right hN)) (a1 N (le_of_max_le_left hN)))
  exact sub_eq_zero.1 (convergesTo_unique w h1 h2)

variable (w R D)

noncomputable def limitExtension (j : ℕ) (f : Ω) : Ω :=
  open Classical in
  if h : ∃ y, ∃ s : ℕ → Ω, (∀ N, s N ∈ R) ∧ ConvergesTo w s f ∧ ConvergesTo w (fun N => D j (s N)) y then h.choose else 0

variable {w R D}

theorem IsBoundedHigherDerivation.convergesTo_limitExtension (hD : IsBoundedHigherDerivation w R D r0) (hc : ThickLocalUniformization.IsCompleteValuation w) (j : ℕ) {s : ℕ → Ω} (hs : ∀ N, s N ∈ R)
    {f : Ω} (hf : ConvergesTo w s f) : ConvergesTo w (fun N => D j (s N)) (limitExtension w R D j f) := by
  obtain ⟨y, hy⟩ := hD.exists_convergesTo_apply hc j hs hf
  have h : ∃ y, ∃ s : ℕ → Ω, (∀ N, s N ∈ R) ∧ ConvergesTo w s f ∧ ConvergesTo w (fun N => D j (s N)) y := ⟨y, s, hs, hf, hy⟩
  unfold limitExtension
  rw [dif_pos h]
  obtain ⟨s', hs', hf', hy'⟩ := h.choose_spec
  have := hD.eq_of_convergesTo_of_convergesTo j hs hs' hf hf' hy hy'
  rw [← this]; exact hy

theorem IsBoundedHigherDerivation.limitExtension_eq_of_mem (hD : IsBoundedHigherDerivation w R D r0) (hc : ThickLocalUniformization.IsCompleteValuation w) (j : ℕ) {a : Ω} (ha : a ∈ R) :
    limitExtension w R D j a = D j a :=
  convergesTo_unique w (hD.convergesTo_limitExtension hc j (s := fun _ => a) (fun _ => ha) (convergesTo_const w a)) (convergesTo_const w _)

def ltOneIdeal (v : Valuation Ω ℝ≥0) (R : Subring Ω) : Ideal R := Ideal.span {x : R | v (x : Ω) < 1}

theorem IsBoundedHigherDerivation.map_mem_ltOneIdeal_pow_sub (hD : IsBoundedHigherDerivation w R D r0) : ∀ (N j : ℕ) (a : R), a ∈ (ltOneIdeal w R) ^ N →
    (⟨D j a, hD.mem j a a.2⟩ : R) ∈ (ltOneIdeal w R) ^ (N - j) := by
  intro N
  induction N with
  | zero => intro j a _; simp
  | succ N ih =>
    intro j a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have e : (⟨D j (x * y : R), hD.mem j _ (x * y).2⟩ : R) =
          ∑ i ∈ Finset.range (j + 1), (⟨D i x, hD.mem i x x.2⟩ : R) * ⟨D (j - i) y, hD.mem _ y y.2⟩ := by
        apply Subtype.ext
        simp only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum]
        exact hD.mul j x x.2 y y.2
      rw [e]
      refine Ideal.sum_mem _ fun i hi => ?_
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      by_cases h0 : j - i = 0
      · have hij' : i = j := by omega
        have hy' : (⟨D (j - i) y, hD.mem _ y y.2⟩ : R) = y := by
          apply Subtype.ext; simp only [h0]; exact hD.zero y y.2
        rw [hy']
        have := Ideal.mul_mem_mul (ih i x hx) hy
        rw [← pow_succ] at this
        exact Ideal.pow_le_pow_right (by omega) this
      · exact Ideal.pow_le_pow_right (by omega) (Ideal.mul_mem_right _ _ (ih i x hx))
    · intro x y hx hy
      have e : (⟨D j (x + y : R), hD.mem j _ (x + y).2⟩ : R) =
          (⟨D j x, hD.mem j x x.2⟩ : R) + ⟨D j y, hD.mem j y y.2⟩ := by
        apply Subtype.ext
        simp only [Subring.coe_add]
        exact hD.add j x x.2 y y.2
      rw [e]; exact Ideal.add_mem _ hx hy

theorem IsBoundedHigherDerivation.limitExtension_zero_add_mul_mem (hD : IsBoundedHigherDerivation w R D r0) (hc : ThickLocalUniformization.IsCompleteValuation w) :
    (∀ g ∈ adicCompletion w R, limitExtension w R D 0 g = g) ∧
    (∀ j, ∀ f ∈ adicCompletion w R, ∀ g ∈ adicCompletion w R, limitExtension w R D j (f + g) = limitExtension w R D j f + limitExtension w R D j g ∧
      limitExtension w R D j (f * g) = ∑ i ∈ Finset.range (j + 1), limitExtension w R D i f * limitExtension w R D (j - i) g) ∧
    (∀ j, ∀ g ∈ adicCompletion w R, limitExtension w R D j g ∈ adicCompletion w R) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g ⟨r, -, hr⟩
    have h1 := hD.convergesTo_limitExtension hc 0 (s := fun N => (r N : Ω)) (fun N => (r N).2) hr
    have h2 : ConvergesTo w (fun N => D 0 (r N : Ω)) g := by
      unfold ConvergesTo; simp only [hD.zero _ (r _).2]; exact hr
    exact convergesTo_unique w h1 h2
  · rintro j f ⟨r, -, hr⟩ g ⟨r', -, hr'⟩
    constructor
    · have h1 := hD.convergesTo_limitExtension hc j (s := fun N => (r N : Ω) + r' N) (fun N => R.add_mem (r N).2 (r' N).2)
        (convergesTo_add w hr hr')
      have h2 := convergesTo_add w (hD.convergesTo_limitExtension hc j (fun N => (r N).2) hr) (hD.convergesTo_limitExtension hc j (fun N => (r' N).2) hr')
      simp only [← hD.add j _ (r _).2 _ (r' _).2] at h2
      exact convergesTo_unique w h1 h2
    · have h1 := hD.convergesTo_limitExtension hc j (s := fun N => (r N : Ω) * r' N) (fun N => R.mul_mem (r N).2 (r' N).2)
        (convergesTo_mul w hr hr')
      have h2 := convergesTo_sum w (Finset.range (j + 1)) (s := fun i N => D i (r N : Ω) * D (j - i) (r' N : Ω))
        (f := fun i => limitExtension w R D i f * limitExtension w R D (j - i) g)
        (fun i _ => convergesTo_mul w (hD.convergesTo_limitExtension hc i (fun N => (r N).2) hr) (hD.convergesTo_limitExtension hc (j - i) (fun N => (r' N).2) hr'))
      simp only [← hD.mul j _ (r _).2 _ (r' _).2] at h2
      exact convergesTo_unique w h1 h2
  · rintro j g ⟨r, hrc, hr⟩
    refine ⟨fun N => ⟨D j (r (N + j) : Ω), hD.mem j _ (r _).2⟩, fun N => ?_, ?_⟩
    · have := hD.map_mem_ltOneIdeal_pow_sub (N + j) j (r (N + j + 1) - r (N + j)) (by
        have := hrc (N + j); rwa [show N + j + 1 = N + j + 1 from rfl] at this)
      rw [Nat.add_sub_cancel] at this
      have e : (⟨D j (r (N + 1 + j) : Ω), hD.mem j _ (r _).2⟩ : R) - ⟨D j (r (N + j) : Ω), hD.mem j _ (r _).2⟩ =
          ⟨D j ((r (N + j + 1) - r (N + j) : R) : Ω), hD.mem j _ (r (N + j + 1) - r (N + j)).2⟩ := by
        apply Subtype.ext
        simp only [AddSubgroupClass.coe_sub, show N + 1 + j = N + j + 1 by omega]
        exact (hD.map_sub j (r _).2 (r _).2).symm
      rw [e]; exact this
    · exact hD.convergesTo_limitExtension hc j (s := fun N => (r (N + j) : Ω)) (fun N => (r _).2) (convergesTo_comp_add_right w hr j)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

noncomputable def coordinates (S : CoordinateChart p w κ l) : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → S.S := Fin.append (Fin.append S.x S.y) S.W

def chartRingInclusion (S : CoordinateChart p w κ l) : S.S →+* Ω := (l.val : l →ₐ[κ] Ω).toRingHom.comp (S.S.val : S.S →ₐ[κ] l).toRingHom

theorem chartRingInclusion_apply (S : CoordinateChart p w κ l) (a : S.S) : chartRingInclusion S a = ((a : l) : Ω) := rfl

theorem chartRingInclusion_injective (S : CoordinateChart p w κ l) : Function.Injective (chartRingInclusion S) := by
  intro a b h
  exact Subtype.ext (Subtype.ext h)

theorem mem_ambientSubring_iff (S : CoordinateChart p w κ l) (x : Ω) : x ∈ S.ambientSubring p w ↔ ∃ a, chartRingInclusion S a = x := by
  unfold CoordinateChart.ambientSubring
  rw [Subalgebra.mem_toSubring, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩

theorem chartRingInclusion_mem (S : CoordinateChart p w κ l) (a : S.S) : chartRingInclusion S a ∈ S.ambientSubring p w := (mem_ambientSubring_iff S _).2 ⟨a, rfl⟩

theorem absoluteCoords_eq_chartRingInclusion (S : CoordinateChart p w κ l) (k : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    S.absoluteCoords p w k = chartRingInclusion S (coordinates S k) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
    · simp [CoordinateChart.absoluteCoords, coordinates, CoordinateChart.boundary, chartRingInclusion_apply]
    · simp [CoordinateChart.absoluteCoords, coordinates, chartRingInclusion_apply]
  · simp [CoordinateChart.absoluteCoords, coordinates, chartRingInclusion_apply]

theorem chartRingInclusion_pMonomial (S : CoordinateChart p w κ l) (I : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) :
    chartRingInclusion S (PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I) = PBasisAndFrobeniusFiniteness.pMonomial p (S.absoluteCoords p w) I := by
  simp only [PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow, absoluteCoords_eq_chartRingInclusion]

scoped instance instCharPLocalization (S : CoordinateChart p w κ l) : CharP S.S p := RingHom.charP (chartRingInclusion S) (chartRingInclusion_injective S) p

theorem isPBasis_coordinates (S : CoordinateChart p w κ l) (h : IsCoordPBasis p w S) : PBasisAndFrobeniusFiniteness.IsPBasis p (coordinates S) := by
  intro f
  obtain ⟨a, ha, hf⟩ := h.1 _ (chartRingInclusion_mem S f)
  choose b hb using fun I => (mem_ambientSubring_iff S (a I)).1 (ha I)
  refine ⟨b, ?_, ?_⟩
  · apply chartRingInclusion_injective S
    rw [hf, (chartRingInclusion S).map_finsetSum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, chartRingInclusion_pMonomial, hb]
  · intro b' hb'
    funext I
    have h0 : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I * (b' I - b I) ^ p = 0 := by
      have e1 : f = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I * b I ^ p := by
        apply chartRingInclusion_injective S
        rw [hf, (chartRingInclusion S).map_finsetSum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_pow, chartRingInclusion_pMonomial, hb]
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← hb', ← e1, sub_self]
    have h1 := h.2 (fun I => chartRingInclusion S (b' I - b I)) (fun I => chartRingInclusion_mem S _) (by
      rw [← map_zero (chartRingInclusion S), ← h0, (chartRingInclusion S).map_finsetSum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, chartRingInclusion_pMonomial]) I
    rw [← map_zero (chartRingInclusion S)] at h1
    exact sub_eq_zero.1 (chartRingInclusion_injective S h1)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

variable (S : CoordinateChart p w κ l) (h : IsCoordPBasis p w S)

noncomputable def taylorMap : S.S →+* MvPowerSeries (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) S.S :=
  (PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p S.S (coordinates S) (isPBasis_coordinates S h)).exists.choose

theorem taylorMap_coordinates (k : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    taylorMap S h (coordinates S k) = algebraMap S.S _ (coordinates S k) + MvPowerSeries.X k :=
  (PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p S.S (coordinates S) (isPBasis_coordinates S h)).exists.choose_spec.1 k

theorem constantCoeff_taylorMap (g : S.S) : MvPowerSeries.constantCoeff (taylorMap S h g) = g :=
  (PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p S.S (coordinates S) (isPBasis_coordinates S h)).exists.choose_spec.2 g

noncomputable def hasseDerivAlong (i0 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) (j : ℕ) (g : S.S) : S.S :=
  MvPowerSeries.coeff (Finsupp.single i0 j) (taylorMap S h g)

variable (i0 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s))

theorem hasseDerivAlong_zero (g : S.S) : hasseDerivAlong S h i0 0 g = g := by
  unfold hasseDerivAlong
  rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorMap]

theorem hasseDerivAlong_add (j : ℕ) (a b : S.S) : hasseDerivAlong S h i0 j (a + b) = hasseDerivAlong S h i0 j a + hasseDerivAlong S h i0 j b := by
  unfold hasseDerivAlong
  rw [RingHom.map_add, (MvPowerSeries.coeff _).map_add]

theorem hasseDerivAlong_mul (j : ℕ) (a b : S.S) :
    hasseDerivAlong S h i0 j (a * b) = ∑ i ∈ Finset.range (j + 1), hasseDerivAlong S h i0 i a * hasseDerivAlong S h i0 (j - i) b := by
  unfold hasseDerivAlong
  rw [map_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem hasseDerivAlong_coordinates (j : ℕ) (hj : 1 ≤ j) (k : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    hasseDerivAlong S h i0 j (coordinates S k) = if k = i0 ∧ j = 1 then 1 else 0 := by
  unfold hasseDerivAlong
  rw [taylorMap_coordinates, map_add, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
    if_neg (by rw [Finsupp.single_eq_zero]; omega), zero_add]
  by_cases hk : k = i0 ∧ j = 1
  · rw [if_pos hk, if_pos]; rw [hk.1, hk.2]
  · rw [if_neg hk, if_neg]
    intro he
    rw [Finsupp.single_eq_single_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact hk ⟨h1.symm, h2⟩
    · omega

theorem isFractionRing_and_valuation_le_one : IsFractionRing S.S l ∧ ∀ x : S.S, Desingularization.restrict w l (x : l) ≤ 1 := by
  obtain ⟨_, _, h1, h2, -⟩ := S.regm
  exact ⟨h1, h2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

scoped instance instCharPIntermediateField : CharP l p := (RingHom.charP_iff_charP (algebraMap l Ω) p).2 inferInstance

variable (S : CoordinateChart p w κ l) (h : IsCoordPBasis p w S)

noncomputable def coordinatesInField (k : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) : l := algebraMap S.S l (coordinates S k)

theorem algebraMap_pMonomial_coordinates (I : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) :
    algebraMap S.S l (PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I) = PBasisAndFrobeniusFiniteness.pMonomial p (coordinatesInField S) I := by
  simp only [PBasisAndFrobeniusFiniteness.pMonomial, map_prod, map_pow, coordinatesInField]

include h in
theorem eq_zero_of_sum_pMonomial_mul_pow_eq_zero (d : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s) → Fin p) → l)
    (hd : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinatesInField S) I * d I ^ p = 0) : d = 0 := by
  have := (isFractionRing_and_valuation_le_one S).1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S.S) Finset.univ d
  choose e he using fun I => RingHom.mem_rangeS.1 (hb I (Finset.mem_univ I))
  have h0 : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I * e I ^ p = 0 := by
    apply IsFractionRing.injective S.S l
    rw [map_zero (algebraMap S.S l), (algebraMap S.S l).map_finsetSum]
    have : ∑ I, algebraMap S.S l (PBasisAndFrobeniusFiniteness.pMonomial p (coordinates S) I * e I ^ p) =
        algebraMap S.S l b ^ p * ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinatesInField S) I * d I ^ p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, algebraMap_pMonomial_coordinates, he, Algebra.smul_def, mul_pow]; ring
    rw [this, hd, mul_zero]
  have hu := (isPBasis_coordinates S h 0).unique (y₁ := e) (y₂ := 0) h0.symm (by simp [zero_pow hp0])
  funext I
  have h2 := he I
  rw [hu, Pi.zero_apply, map_zero, Algebra.smul_def] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)

include h in
theorem isPBasis_coordinatesInField : PBasisAndFrobeniusFiniteness.IsPBasis p (coordinatesInField S) := by
  have := (isFractionRing_and_valuation_le_one S).1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro f
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S.S) f
  have hb0 : algebraMap S.S l b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  obtain ⟨c, hc⟩ := (isPBasis_coordinates S h (a * (b : S.S) ^ (p - 1))).exists
  have hw : IsLocalization.mk' l a b = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinatesInField S) I * (algebraMap S.S l (c I) / algebraMap S.S l b) ^ p := by
    rw [IsFractionRing.mk'_eq_div]
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div]
    have e : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (coordinatesInField S) I * algebraMap S.S l (c I) ^ p =
        algebraMap S.S l a * algebraMap S.S l b ^ (p - 1) := by
      rw [← map_pow, ← map_mul, hc, (algebraMap S.S l).map_finsetSum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, algebraMap_pMonomial_coordinates]
    rw [e, ← pow_sub_one_mul hp0 (algebraMap S.S l b)]
    have : algebraMap S.S l b ^ (p - 1) ≠ 0 := pow_ne_zero _ hb0
    field_simp
  refine ⟨_, hw, fun y hy => ?_⟩
  have := eq_zero_of_sum_pMonomial_mul_pow_eq_zero S h (fun I => y I - (algebraMap S.S l (c I) / algebraMap S.S l b)) (by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, ← hy, ← hw, sub_self])
  funext I
  exact sub_eq_zero.1 (congrFun this I)

noncomputable def fieldTaylorMap : l →+* MvPowerSeries (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) l :=
  haveI := (isFractionRing_and_valuation_le_one S).1
  IsLocalization.lift (M := nonZeroDivisors S.S) (g := (MvPowerSeries.map (algebraMap S.S l)).comp (taylorMap S h))
    (fun y => by
      rw [RingHom.comp_apply, MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_map, constantCoeff_taylorMap]
      exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2).isUnit)

theorem fieldTaylorMap_algebraMap (a : S.S) : fieldTaylorMap S h (algebraMap S.S l a) = MvPowerSeries.map (algebraMap S.S l) (taylorMap S h a) := by
  have := (isFractionRing_and_valuation_le_one S).1
  unfold fieldTaylorMap
  exact IsLocalization.lift_eq _ _

theorem constantCoeff_fieldTaylorMap (g : l) : MvPowerSeries.constantCoeff (fieldTaylorMap S h g) = g := by
  have := (isFractionRing_and_valuation_le_one S).1
  have e : (MvPowerSeries.constantCoeff).comp (fieldTaylorMap S h) = RingHom.id l := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors S.S)
    ext a
    simp only [RingHom.comp_apply, fieldTaylorMap_algebraMap, MvPowerSeries.constantCoeff_map, constantCoeff_taylorMap, RingHom.id_apply]
  exact RingHom.congr_fun e g

theorem fieldTaylorMap_coordinatesInField (k : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    fieldTaylorMap S h (coordinatesInField S k) = MvPowerSeries.C (coordinatesInField S k) + MvPowerSeries.X k := by
  unfold coordinatesInField
  rw [fieldTaylorMap_algebraMap, taylorMap_coordinates, RingHom.map_add, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.map_C, MvPowerSeries.map_X]

theorem exists_valuation_hasseDerivAlong_mul_pow_le (i0 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) (hTh : ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) :
    ∃ r0 : ℝ≥0, 0 < r0 ∧ ∀ (a : S.S) (j : ℕ), w (chartRingInclusion S (hasseDerivAlong S h i0 j a)) * r0 ^ j ≤ w (chartRingInclusion S a) := by
  obtain ⟨r0, hr0, hb⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.hasseOperatorBound_of_prime p l (Desingularization.restrict w l) hTh _ (coordinatesInField S) (isPBasis_coordinatesInField S h)
    (fun k => (isFractionRing_and_valuation_le_one S).2 _) (fieldTaylorMap S h) (constantCoeff_fieldTaylorMap S h) (fieldTaylorMap_coordinatesInField S h)
  refine ⟨r0, hr0, fun a j => ?_⟩
  have := hb (algebraMap S.S l a) (Finsupp.single i0 j)
  rw [fieldTaylorMap_algebraMap, MvPowerSeries.coeff_map, Finsupp.degree_single] at this
  exact this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω}

variable (S : CoordinateChart p w κ l) (h : IsCoordPBasis p w S) (i0 : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) (c : Ω)

noncomputable def scaledHasseOperator (j : ℕ) (x : Ω) : Ω :=
  open Classical in
  if hx : ∃ a, chartRingInclusion S a = x then c ^ j * chartRingInclusion S (hasseDerivAlong S h i0 j hx.choose) else 0

theorem scaledHasseOperator_chartRingInclusion (j : ℕ) (a : S.S) : scaledHasseOperator S h i0 c j (chartRingInclusion S a) = c ^ j * chartRingInclusion S (hasseDerivAlong S h i0 j a) := by
  have hx : ∃ b, chartRingInclusion S b = chartRingInclusion S a := ⟨a, rfl⟩
  unfold scaledHasseOperator
  rw [dif_pos hx, chartRingInclusion_injective S hx.choose_spec]

theorem isBoundedHigherDerivation_scaledHasseOperator {r0 : ℝ≥0} (hr0 : 0 < r0) (hb : ∀ (a : S.S) (j : ℕ), w (chartRingInclusion S (hasseDerivAlong S h i0 j a)) * r0 ^ j ≤ w (chartRingInclusion S a))
    (hcm : c ∈ S.ambientSubring p w) (hc1 : w c ≤ 1) : IsBoundedHigherDerivation w (S.ambientSubring p w) (scaledHasseOperator S h i0 c) r0 := by
  refine ⟨?_, ?_, ?_, ?_, hr0, ?_⟩
  · intro j x hx
    obtain ⟨a, rfl⟩ := (mem_ambientSubring_iff S x).1 hx
    rw [scaledHasseOperator_chartRingInclusion]; exact Subring.mul_mem _ (Subring.pow_mem _ hcm _) (chartRingInclusion_mem S _)
  · intro j x hx y hy
    obtain ⟨a, rfl⟩ := (mem_ambientSubring_iff S x).1 hx
    obtain ⟨b, rfl⟩ := (mem_ambientSubring_iff S y).1 hy
    rw [← (chartRingInclusion S).map_add, scaledHasseOperator_chartRingInclusion, scaledHasseOperator_chartRingInclusion, scaledHasseOperator_chartRingInclusion, hasseDerivAlong_add, (chartRingInclusion S).map_add, mul_add]
  · intro j x hx y hy
    obtain ⟨a, rfl⟩ := (mem_ambientSubring_iff S x).1 hx
    obtain ⟨b, rfl⟩ := (mem_ambientSubring_iff S y).1 hy
    rw [← map_mul, scaledHasseOperator_chartRingInclusion, hasseDerivAlong_mul, (chartRingInclusion S).map_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [scaledHasseOperator_chartRingInclusion, scaledHasseOperator_chartRingInclusion, map_mul, ← pow_mul_pow_sub c hij]; ring
  · intro x hx
    obtain ⟨a, rfl⟩ := (mem_ambientSubring_iff S x).1 hx
    rw [scaledHasseOperator_chartRingInclusion, pow_zero, one_mul, hasseDerivAlong_zero]
  · intro j x hx
    obtain ⟨a, rfl⟩ := (mem_ambientSubring_iff S x).1 hx
    rw [scaledHasseOperator_chartRingInclusion, map_mul, map_pow]
    calc w c ^ j * w (chartRingInclusion S (hasseDerivAlong S h i0 j a)) * r0 ^ j ≤ 1 * w (chartRingInclusion S (hasseDerivAlong S h i0 j a)) * r0 ^ j := by
          gcongr; exact pow_le_one₀ (by positivity) hc1
      _ ≤ w (chartRingInclusion S a) := by rw [one_mul]; exact hb a j

theorem absoluteCoords_castAdd_castAdd (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))) :
    S.absoluteCoords p w (Fin.castAdd S.s (Fin.castAdd S.c i)) = S.boundary p w i := by
  simp [CoordinateChart.absoluteCoords]

theorem absoluteCoords_castAdd_natAdd (i : Fin S.c) :
    S.absoluteCoords p w (Fin.castAdd S.s (Fin.natAdd _ i)) = ((S.y i : S.S) : Ω) := by
  simp [CoordinateChart.absoluteCoords]

theorem absoluteCoords_natAdd (i : Fin S.s) :
    S.absoluteCoords p w (Fin.natAdd _ i) = ((S.W i : S.S) : Ω) := by
  simp [CoordinateChart.absoluteCoords]

theorem exists_eq_chartRingInclusion_coordinates {t : Ω}
    (ht : (∃ i, t = S.boundary p w i) ∨ (∃ i, t = ((S.y i : S.S) : Ω)) ∨ ∃ i, t = ((S.W i : S.S) : Ω)) :
    ∃ k, t = chartRingInclusion S (coordinates S k) := by
  rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨_, by rw [← absoluteCoords_eq_chartRingInclusion, absoluteCoords_castAdd_castAdd]⟩
  · exact ⟨_, by rw [← absoluteCoords_eq_chartRingInclusion, absoluteCoords_castAdd_natAdd]⟩
  · exact ⟨_, by rw [← absoluteCoords_eq_chartRingInclusion, absoluteCoords_natAdd]⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.HasseDerivativeAlong in
theorem existsHasseOperatorsPreservingChartRing (p : ℕ) [Fact p.Prime] : ExistsHasseOperatorsPreservingChartRing.{u} p := by
  intro Ω _ _ _ w hc κ l _ _ hTh S h wc wlog hwc
  obtain ⟨i0, hi0⟩ : ∃ i0, wc = chartRingInclusion S (coordinates S i0) := by
    rcases hwc with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact exists_eq_chartRingInclusion_coordinates S (Or.inl h')
    · exact exists_eq_chartRingInclusion_coordinates S (Or.inr h')
  obtain ⟨r0, hr0, hb⟩ := exists_valuation_hasseDerivAlong_mul_pow_le S h i0 hTh
  have hwle : ∀ a : S.S, w (chartRingInclusion S a) ≤ 1 := fun a => (isFractionRing_and_valuation_le_one S).2 a
  set c : Ω := if wlog then wc else 1 with hcdef
  have hcm : c ∈ S.ambientSubring p w := by
    by_cases hw : wlog = true
    · rw [hcdef, if_pos hw, hi0]; exact chartRingInclusion_mem S _
    · rw [hcdef, if_neg hw]; exact Subring.one_mem _
  have hc1 : w c ≤ 1 := by
    by_cases hw : wlog = true
    · rw [hcdef, if_pos hw, hi0]; exact hwle _
    · rw [hcdef, if_neg hw, map_one]
  have hD := isBoundedHigherDerivation_scaledHasseOperator S h i0 c hr0 hb hcm hc1
  obtain ⟨h1, h2, h3⟩ := hD.limitExtension_zero_add_mul_mem hc
  have hval : ∀ j k, limitExtension w (S.ambientSubring p w) (scaledHasseOperator S h i0 c) j (chartRingInclusion S (coordinates S k)) = c ^ j * chartRingInclusion S (hasseDerivAlong S h i0 j (coordinates S k)) := by
    intro j k
    rw [hD.limitExtension_eq_of_mem hc j (chartRingInclusion_mem S _), scaledHasseOperator_chartRingInclusion]
  refine ⟨limitExtension w (S.ambientSubring p w) (scaledHasseOperator S h i0 c), ⟨h1, h2, h3, hwc, ?_, ?_, ?_⟩, fun i g hg => ?_⟩
  · intro j hj t hne ht
    obtain ⟨k, rfl⟩ := exists_eq_chartRingInclusion_coordinates S ht
    have hk : k ≠ i0 := by rintro rfl; exact hne hi0.symm
    rw [hval, hasseDerivAlong_coordinates S h i0 j hj, if_neg (fun hh => hk hh.1), map_zero, mul_zero]
  · rw [hi0, hval, hasseDerivAlong_coordinates S h i0 1 le_rfl, if_pos ⟨rfl, rfl⟩, map_one, mul_one, pow_one, ← hi0]
  · intro j hj
    rw [hi0, hval, hasseDerivAlong_coordinates S h i0 j (by omega), if_neg (by omega), map_zero, mul_zero]
  · rw [hD.limitExtension_eq_of_mem hc i hg]; exact hD.mem i g hg

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
