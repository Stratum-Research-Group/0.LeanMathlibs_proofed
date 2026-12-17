import Desingularization.LogResolution.ContractionFlows.TaylorShift
open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem CoeffBounded.add {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) : CoeffBounded (f + g) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, fun n => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hA n) (hB n))⟩

theorem CoeffBounded.sub {f g : PowerSeries P} (hf : CoeffBounded f) (hg : CoeffBounded g) : CoeffBounded (f - g) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨max A B, fun n => by
    rw [map_sub]
    exact (norm_sub_le_max _ _).trans (max_le_max (hA n) (hB n))⟩

theorem coeffBounded_C (a : P) : CoeffBounded (C a : PowerSeries P) :=
  ⟨‖a‖, fun n => by rw [coeff_C]; split_ifs <;> simp⟩

theorem CoeffBounded.pow_char (p : ℕ) [Fact p.Prime] [CharP P p] {f : PowerSeries P} (hf : CoeffBounded f) :
    CoeffBounded (f ^ p) := by
  obtain ⟨A, hA⟩ := hf
  refine ⟨max 0 A ^ p, fun n => ?_⟩
  rw [coeff_pow_char p]
  split_ifs
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hA _).trans (le_max_right _ _)) p
  · rw [norm_zero]
    positivity

theorem CoeffWeightedTendstoZero.sub {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) (hg : CoeffWeightedTendstoZero g r) :
    CoeffWeightedTendstoZero (f - g) r := by
  have h := Filter.Tendsto.add (f := fun n => ‖coeff n f‖ * r ^ n) hf hg
  rw [add_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  rw [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem CoeffWeightedTendstoZero.add {f g : PowerSeries P} {r : ℝ} (hr : 0 ≤ r) (hf : CoeffWeightedTendstoZero f r) (hg : CoeffWeightedTendstoZero g r) :
    CoeffWeightedTendstoZero (f + g) r := by
  have h := Filter.Tendsto.add (f := fun n => ‖coeff n f‖ * r ^ n) hf hg
  rw [add_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem CoeffWeightedTendstoZero.C_mul {f : PowerSeries P} {r : ℝ} (hf : CoeffWeightedTendstoZero f r) (a : P) : CoeffWeightedTendstoZero (C a * f) r := by
  have h := hf.const_mul ‖a‖
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [coeff_C_mul, norm_mul, mul_assoc]

theorem coeffWeightedTendstoZero_of_coeffBounded {f : PowerSeries P} (hf : CoeffBounded f) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    CoeffWeightedTendstoZero f r := by
  obtain ⟨A, hA⟩ := hf
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).const_mul (max A 0)
  rw [mul_zero] at h
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h
  exact mul_le_mul_of_nonneg_right ((hA n).trans (le_max_left _ _)) (by positivity)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem pow_sub_C_mul_eq_C_pow_mul (π : P) (u : PowerSeries P) :
    (C π * u) ^ p - C (π ^ (p - 1)) * (C π * u) = C (π ^ p) * (u ^ p - u) := by
  rw [mul_pow, ← map_pow, ← pow_sub_one_mul hp.out.ne_zero π, map_mul]
  ring

theorem artinSchreierSplitsOn_iff {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ArtinSchreierSplitsOn p π H c r ↔ ∃ z, z ^ p - z = C F0 + taylorShift c G ∧ CoeffWeightedTendstoZero z r := by
  set w := taylorShift c g with hwdef
  have bw : CoeffBounded w := coeffBounded_taylorShift hc.le bg
  have bgp : CoeffBounded (g ^ p) := bg.pow_char p
  have hw : taylorShift c (C F0 + (g ^ p - g) + G) = C F0 + (w ^ p - w) + taylorShift c G := by
    rw [taylorShift_add hc ((coeffBounded_C F0).add (bgp.sub bg)) bG, taylorShift_add hc (coeffBounded_C F0) (bgp.sub bg),
      taylorShift_sub hc bgp bg, taylorShift_C, taylorShift_pow_char p hc bg]
  have hRH : taylorShift c H = C (π ^ p) * (C F0 + (w ^ p - w) + taylorShift c G) := by
    rw [hH, taylorShift_C_mul, hw]
  have hCp : (C (π ^ p) : PowerSeries P) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (C_injective)]
    exact pow_ne_zero _ hπ
  constructor
  · rintro ⟨y, hy, hdec⟩
    set u := C π⁻¹ * y with hu
    have hyu : y = C π * u := by
      rw [hu, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul]
    rw [hyu, pow_sub_C_mul_eq_C_pow_mul p, hRH] at hy
    have hu2 := mul_left_cancel₀ hCp hy
    refine ⟨u - w, ?_, ?_⟩
    · rw [sub_pow_char p, ← sub_eq_zero]
      rw [← sub_eq_zero] at hu2
      rw [← hu2]
      ring
    · exact CoeffWeightedTendstoZero.sub hr0 (CoeffWeightedTendstoZero.C_mul hdec _) (coeffWeightedTendstoZero_of_coeffBounded bw hr0 hr1)
  · rintro ⟨z, hz, hdec⟩
    refine ⟨C π * (z + w), ?_, ?_⟩
    · rw [pow_sub_C_mul_eq_C_pow_mul p, hRH, add_pow_char p]
      congr 1
      linear_combination hz
    · exact CoeffWeightedTendstoZero.C_mul (CoeffWeightedTendstoZero.add hr0 hdec (coeffWeightedTendstoZero_of_coeffBounded bw hr0 hr1)) _

theorem exists_pow_sub_self_eq [IsAlgClosed P] (a : P) : ∃ z0 : P, z0 ^ p - z0 = a := by
  have hp1 := hp.out.one_lt
  have hdeg : (Polynomial.X ^ p - (Polynomial.X + Polynomial.C a) : Polynomial P).degree ≠ 0 := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]
      exact_mod_cast hp.out.ne_zero
    · rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_add_le _ _).trans_lt ?_
      rw [Polynomial.degree_X]
      refine max_lt (by exact_mod_cast hp1) ((Polynomial.degree_C_le).trans_lt ?_)
      exact_mod_cast hp.out.pos
  obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨z0, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_C] at hz0
  linear_combination hz0

theorem artinSchreierSplitsOn_of_small [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h0 : Tendsto (fun n => ‖coeff n (taylorShift c G)‖ * r ^ n) atTop (𝓝 0))
    (h1 : ∀ n, 0 < n → ‖coeff n (taylorShift c G)‖ * r ^ n < 1) : ArtinSchreierSplitsOn p π H c r := by
  rw [artinSchreierSplitsOn_iff p hπ hH bg bG hc hr0 hr1]
  set Kf : ℕ → P := fun n => coeff n (C F0 + taylorShift c G) with hKf
  have hKn : ∀ n, 0 < n → Kf n = coeff n (taylorShift c G) := fun n hn => by
    simp [Kf, coeff_C, hn.ne']
  obtain ⟨z0, hz0⟩ := exists_pow_sub_self_eq p (Kf 0)
  refine ⟨mk (artinSchreierSolutionCoeff p Kf z0), ?_, ?_⟩
  · rw [mk_artinSchreierSolutionCoeff_pow_sub_self p Kf z0 hz0]
    ext n
    simp [Kf]
  · apply coeffWeightedTendstoZero_mk_artinSchreierSolutionCoeff p Kf z0 hr0
    · have e : (fun n => ‖Kf n‖ * r ^ n) =ᶠ[atTop] fun n => ‖coeff n (taylorShift c G)‖ * r ^ n :=
        Filter.eventually_atTop.2 ⟨1, fun n hn => by simp only; rw [hKn n hn]⟩
      exact h0.congr' e.symm
    · intro n hn
      rw [hKn n hn]
      exact h1 n hn

theorem not_artinSchreierSplitsOn_of_linear_dominant {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) (bG : CoeffBounded G) {c : P} (hc : ‖c‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {D s : ℝ} (hs : 0 < s) (hD : 1 < D)
    (h1 : ‖coeff 1 (taylorShift c G)‖ = D / s)
    (hpi : ∀ i, 0 < i → ‖coeff (p ^ i) (taylorShift c G)‖ ≤ D / s ^ p ^ i) (hr : s / D ≤ r) :
    ¬ ArtinSchreierSplitsOn p π H c r := by
  rw [artinSchreierSplitsOn_iff p hπ hH bg bG hc hr0 hr1]
  rintro ⟨z, hz, hdec⟩
  refine not_coeffWeightedTendstoZero_of_pow_sub_self_eq p hz hs hD ?_ ?_ hr hdec
  · simpa [coeff_C] using h1
  · intro i hi
    have : p ^ i ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    rw [map_add, coeff_C, if_neg this, zero_add]
    exact hpi i hi

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
