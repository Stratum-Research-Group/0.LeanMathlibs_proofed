import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberBaseChange
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [Algebra k P] {σ : Type} (Φ : L →ₐ[k] MvPowerSeries σ P) (η : L →ₐ[k] P)

def IsSpanning (c : ℝ) (W : MvPowerSeries σ P) : Prop :=
  ∃ (r : ℕ) (h : Fin r → L) (a : Fin r → P), (∀ s, ‖a s‖ * ‖η (h s)‖ ≤ c) ∧
    W = ∑ s, a s • Φ (h s)

def IsApproximate (c : ℝ) (d : ℕ) (W0 : MvPowerSeries σ P) : Prop :=
  ∃ W, IsSpanning Φ η c W ∧ order d (W - W0)

variable {Φ η}

lemma spanCoeffs_zero {c : ℝ} (_hc : 0 ≤ c) : IsSpanning Φ η c 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp⟩

lemma spanCoeffs_one : IsSpanning Φ η 1 1 :=
  ⟨1, fun _ => 1, fun _ => 1, fun _ => by simp, by simp⟩

lemma spanCoeffs_mono {c c' : ℝ} (hcc : c ≤ c') {W : MvPowerSeries σ P} (h : IsSpanning Φ η c W) :
    IsSpanning Φ η c' W := by
  obtain ⟨r, h, a, ha, rfl⟩ := h
  exact ⟨r, h, a, fun s => (ha s).trans hcc, rfl⟩

lemma spanCoeffs_add {c : ℝ} {W1 W2 : MvPowerSeries σ P} (h1 : IsSpanning Φ η c W1)
    (h2 : IsSpanning Φ η c W2) : IsSpanning Φ η c (W1 + W2) := by
  obtain ⟨r1, g1, a1, ha1, rfl⟩ := h1
  obtain ⟨r2, g2, a2, ha2, rfl⟩ := h2
  refine ⟨r1 + r2, Fin.append g1 g2, Fin.append a1 a2, fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa [Fin.append_left] using ha1 s
    · simpa [Fin.append_right] using ha2 s
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

lemma spanCoeffs_smul {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {W : MvPowerSeries σ P} (h : IsSpanning Φ η c W) :
    IsSpanning Φ η c (e • W) := by
  obtain ⟨r, g, a, ha, rfl⟩ := h
  refine ⟨r, g, fun s => e * a s, fun s => ?_, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) he).trans (ha s)
  · rw [Finset.smul_sum]; simp only [smul_smul]

lemma spanCoeffs_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {W1 W2 : MvPowerSeries σ P} (h1 : IsSpanning Φ η c1 W1)
    (h2 : IsSpanning Φ η c2 W2) : IsSpanning Φ η (c1 * c2) (W1 * W2) := by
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

lemma one_eval (d : ℕ) : IsApproximate Φ η 1 d 1 := ⟨1, spanCoeffs_one, by simpa using order_of_eq_zero d⟩

lemma eval_mono {c c' : ℝ} (hcc : c ≤ c') {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproximate Φ η c d W0) : IsApproximate Φ η c' d W0 := by
  obtain ⟨W, hW, ho⟩ := h; exact ⟨W, spanCoeffs_mono hcc hW, ho⟩

lemma eval_mul {c1 c2 : ℝ} (hc1 : 0 ≤ c1) {d : ℕ} {W1 W2 : MvPowerSeries σ P}
    (h1 : IsApproximate Φ η c1 d W1) (h2 : IsApproximate Φ η c2 d W2) : IsApproximate Φ η (c1 * c2) d (W1 * W2) := by
  obtain ⟨V1, hV1, ho1⟩ := h1
  obtain ⟨V2, hV2, ho2⟩ := h2
  refine ⟨V1 * V2, spanCoeffs_mul hc1 hV1 hV2, ?_⟩
  have e : V1 * V2 - W1 * W2 = V1 * (V2 - W2) + (V1 - W1) * W2 := by ring
  rw [e]
  exact (((order_zero V1).mul ho2).mono (by omega)).add ((ho1.mul (order_zero W2)).mono (by omega))

lemma eval_pow {c : ℝ} (hc : 0 ≤ c) {d : ℕ} {W : MvPowerSeries σ P} (h : IsApproximate Φ η c d W) :
    ∀ e : ℕ, IsApproximate Φ η (c ^ e) d (W ^ e)
  | 0 => by simpa using one_eval d
  | e + 1 => by rw [pow_succ, pow_succ]; exact eval_mul (by positivity) (eval_pow hc h e) h

lemma eval_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) (W : ι → MvPowerSeries σ P)
    (hc : ∀ i, 0 ≤ c i) {d : ℕ} (h : ∀ i ∈ s, IsApproximate Φ η (c i) d (W i)) :
    IsApproximate Φ η (∏ i ∈ s, c i) d (∏ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one_eval d
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact eval_mul (hc i) (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma eval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) {c : ℝ} (hc : 0 ≤ c)
    (W : ι → MvPowerSeries σ P) {d : ℕ} (h : ∀ i ∈ s, IsApproximate Φ η c d (W i)) :
    IsApproximate Φ η c d (∑ i ∈ s, W i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, spanCoeffs_zero hc, by simpa using order_of_eq_zero d⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨V1, hV1, ho1⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨V2, hV2, ho2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨V1 + V2, spanCoeffs_add hV1 hV2, ?_⟩
    have e : V1 + V2 - (W i + ∑ j ∈ s, W j) = (V1 - W i) + (V2 - ∑ j ∈ s, W j) := by ring
    rw [e]; exact ho1.add ho2

lemma eval_smul {c : ℝ} {e : P} (he : ‖e‖ ≤ 1) {d : ℕ} {W0 : MvPowerSeries σ P}
    (h : IsApproximate Φ η c d W0) : IsApproximate Φ η c d (e • W0) := by
  obtain ⟨W, hW, ho⟩ := h
  refine ⟨e • W, spanCoeffs_smul he hW, ?_⟩
  rw [← smul_sub]; exact ho.smul e

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange
