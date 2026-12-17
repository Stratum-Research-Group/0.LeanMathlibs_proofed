import Desingularization.LogResolution.IsometricExtensions.FiberSystemOfRelativePBasis
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P] {σ : Type} (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)

def IsBoundedCombination (c : ℝ) (W : MvPowerSeries σ P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
    W = ∑ s, a s • Φ (h s)

def IsApproxBySpan (c : ℝ) (d : ℕ) (W0 : MvPowerSeries σ P) : Prop :=
  ∃ W, IsBoundedCombination Φ η c W ∧ HasOrderAtLeast d (W - W0)

variable {Φ η}

lemma isBoundedCombination_zero {c : ℝ} (_hc : 0 ≤ c) : IsBoundedCombination Φ η c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp⟩

lemma isBoundedCombination_one : IsBoundedCombination Φ η 1 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

lemma isBoundedCombination_mono {c c' : ℝ} (hcc : c ≤ c') {W : MvPowerSeries σ P} (h : IsBoundedCombination Φ η c W) :
    IsBoundedCombination Φ η c' W := by
  obtain ⟨r, h, a, ha, rfl⟩ := h
  exact ⟨r, h, a, fun s => (ha s).trans hcc, rfl⟩

lemma isBoundedCombination_add {c : ℝ} {W1 W2 : MvPowerSeries σ P} (h1 : IsBoundedCombination Φ η c W1)
    (h2 : IsBoundedCombination Φ η c W2) : IsBoundedCombination Φ η c (W1 + W2) := by
  obtain ⟨r1, g1, a1, ha1, rfl⟩ := h1
  obtain ⟨r2, g2, a2, ha2, rfl⟩ := h2
  refine ⟨r1 + r2, Fin.append g1 g2, Fin.append a1 a2, fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa [Fin.append_left] using ha1 s
    · simpa [Fin.append_right] using ha2 s
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

lemma isBoundedCombination_smul_of_norm_le_one {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {W : MvPowerSeries σ P} (h : IsBoundedCombination Φ η c W) :
    IsBoundedCombination Φ η c (e • W) := by
  obtain ⟨r, g, a, ha, rfl⟩ := h
  refine ⟨r, g, fun s => e * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) he).trans (ha s)
  · rw [Finset.smul_sum]; simp only [smul_smul]

lemma isBoundedCombination_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {W1 W2 : MvPowerSeries σ P} (h1 : IsBoundedCombination Φ η c1 W1)
    (h2 : IsBoundedCombination Φ η c2 W2) : IsBoundedCombination Φ η (c1 * c2) (W1 * W2) := by
  obtain ⟨r1, g1, a1, ha1, rfl⟩ := h1
  obtain ⟨r2, g2, a2, ha2, rfl⟩ := h2
  let e := (finProdFinEquiv (m := r1) (n := r2)).symm
  refine ⟨r1 * r2, fun s => g1 (e s).1 * g2 (e s).2, fun s => a1 (e s).1 * a2 (e s).2,
    fun s => ?_, ?_⟩
  · rw [map_mul, norm_mul, norm_mul]
    calc ‖a1 (e s).1‖ * ‖a2 (e s).2‖ * (‖η (g1 (e s).1)‖ * ‖η (g2 (e s).2)‖)
        = (‖a1 (e s).1‖ * ‖η (g1 (e s).1)‖) * (‖a2 (e s).2‖ * ‖η (g2 (e s).2)‖) := by ring
      _ ≤ c1 * c2 := mul_le_mul (ha1 _) (ha2 _) (by positivity) hc1
  · have hp : ∀ q : Fin r1 × Fin r2, (a1 q.1 * a2 q.2) • Φ (g1 q.1 * g2 q.2) =
        (a1 q.1 • Φ (g1 q.1)) * (a2 q.2 • Φ (g2 q.2)) := fun q => by
      rw [map_mul, smul_mul_smul_comm]
    rw [e.sum_comp (fun q => (a1 q.1 * a2 q.2) • Φ (g1 q.1 * g2 q.2)), Finset.sum_mul_sum,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hp (x, y)).symm

lemma isApproxBySpan_one (d : ℕ) : IsApproxBySpan Φ η 1 d 1 := ⟨1, isBoundedCombination_one, by simpa using zero_hasOrderAtLeast d⟩

lemma isApproxBySpan_mono {c c' : ℝ} (hcc : c ≤ c') {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproxBySpan Φ η c d W0) : IsApproxBySpan Φ η c' d W0 := by
  obtain ⟨W, hW, ho⟩ := h; exact ⟨W, isBoundedCombination_mono hcc hW, ho⟩

lemma isApproxBySpan_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {d : ℕ} {W1 W2 : MvPowerSeries σ P}
    (h1 : IsApproxBySpan Φ η c1 d W1) (h2 : IsApproxBySpan Φ η c2 d W2) : IsApproxBySpan Φ η (c1 * c2) d (W1 * W2) := by
  obtain ⟨V1, hV1, ho1⟩ := h1
  obtain ⟨V2, hV2, ho2⟩ := h2
  refine ⟨V1 * V2, isBoundedCombination_mul hc1 hV1 hV2, ?_⟩
  have e : V1 * V2 - W1 * W2 = V1 * (V2 - W2) + (V1 - W1) * W2 := by ring
  rw [e]
  exact (((hasOrderAtLeast_zero V1).mul ho2).mono (by omega)).add ((ho1.mul (hasOrderAtLeast_zero W2)).mono (by omega))

lemma isApproxBySpan_pow {c : ℝ} (hc : 0 ≤ c) {d : ℕ} {W : MvPowerSeries σ P} (h : IsApproxBySpan Φ η c d W) :
    ∀ e : ℕ, IsApproxBySpan Φ η (c ^ e) d (W ^ e)
  | 0 => by simpa using isApproxBySpan_one d
  | e + 1 => by rw [pow_succ, pow_succ]; exact isApproxBySpan_mul (by positivity) (isApproxBySpan_pow hc h e) h

lemma isApproxBySpan_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) (W : ι → MvPowerSeries σ P)
    (hc : ∀ i, 0 ≤ c i) {d : ℕ} (h : ∀ i ∈ s, IsApproxBySpan Φ η (c i) d (W i)) :
    IsApproxBySpan Φ η (∏ i ∈ s, c i) d (∏ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isApproxBySpan_one d
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact isApproxBySpan_mul (hc i) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isApproxBySpan_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (W : ι → MvPowerSeries σ P) {d : ℕ} (h : ∀ i ∈ s, IsApproxBySpan Φ η c d (W i)) :
    IsApproxBySpan Φ η c d (∑ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isBoundedCombination_zero hc, by simpa using zero_hasOrderAtLeast d⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨V1, hV1, ho1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨V2, hV2, ho2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨V1 + V2, isBoundedCombination_add hV1 hV2, ?_⟩
    have e : V1 + V2 - (W i + ∑ j ∈ s, W j) = (V1 - W i) + (V2 - ∑ j ∈ s, W j) := by ring
    rw [e]; exact ho1.add ho2

lemma isApproxBySpan_smul_of_norm_le_one {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproxBySpan Φ η c d W0) : IsApproxBySpan Φ η c d (e • W0) := by
  obtain ⟨W, hW, ho⟩ := h
  refine ⟨e • W, isBoundedCombination_smul_of_norm_le_one he hW, ?_⟩
  rw [← smul_sub]; exact ho.smul e

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem
