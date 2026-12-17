import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

open Matrix

namespace MatrixNewton

variable {R : Type u} [CommRing R] {T : R}

theorem mem_span_pow_smul_top_iff_dvd (x : R) (n : ℕ) :
    x ∈ ((Ideal.span {T}) ^ n • ⊤ : Submodule R R) ↔ T ^ n ∣ x := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem eq_zero_of_forall_pow_dvd (hT : IsHausdorff (Ideal.span {T}) R) (x : R) (hx : ∀ n, T ^ n ∣ x) : x = 0 :=
  hT.haus' x fun n => by rw [SModEq.sub_mem, sub_zero, mem_span_pow_smul_top_iff_dvd]; exact hx n

theorem exists_limit_of_pow_dvd_sub (hT : IsPrecomplete (Ideal.span {T}) R) (f : ℕ → R)
    (hf : ∀ n, T ^ n ∣ f (n + 1) - f n) : ∃ L, ∀ n, T ^ n ∣ f n - L := by
  have hmk : ∀ m k, T ^ m ∣ f (m + k) - f m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]
      have h1 : T ^ m ∣ f (m + k + 1) - f (m + k) :=
        (pow_dvd_pow T (Nat.le_add_right m k)).trans (hf (m + k))
      have h2 := dvd_add h1 ih
      rwa [sub_add_sub_cancel] at h2
  obtain ⟨L, hL⟩ := hT.prec' f (fun {m n} hle => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [SModEq.sub_mem, mem_span_pow_smul_top_iff_dvd]
    exact dvd_sub_comm.mp (hmk m k))
  exact ⟨L, fun n => (mem_span_pow_smul_top_iff_dvd _ n).mp (SModEq.sub_mem.mp (hL n))⟩

theorem dvd_mulVec_apply {c : ℕ} (M : Matrix (Fin c) (Fin c) R) (a : R) (w : Fin c → R) (hw : ∀ j, a ∣ w j)
    (i : Fin c) : a ∣ (M *ᵥ w) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hw j) _

theorem vector_eq_zero_of_smul_eq_zero {c : ℕ} {s : R} (hs : ∀ x : R, s * x = 0 → x = 0) {v : Fin c → R}
    (h : s • v = 0) : v = 0 := by
  funext i
  exact hs (v i) (by simpa using congrFun h i)

end MatrixNewton

open MatrixNewton in
theorem matrix_newton_unique_solution : MatrixNewtonLemma.{u} := by
  unfold MatrixNewtonLemma
  intro R _ T c Am δ' h μ G e₀ hT hdet hhμ hG0 hG
  obtain ⟨hTnzd, hcompl⟩ := hT
  have hTx : ∀ (k : ℕ) (x : R), T ^ k * x = 0 → x = 0 := fun k x hx =>
    (mem_nonZeroDivisors_iff.mp (pow_mem hTnzd k)).1 x hx
  have hδx : ∀ x : R, Am.det * x = 0 → x = 0 := fun x hx =>
    hTx h x (by rw [← hdet, mul_comm Am.det δ', mul_assoc, hx, mul_zero])
  have hδTx : ∀ x : R, (Am.det * T ^ μ) * x = 0 → x = 0 := fun x hx =>
    hTx μ x (hδx _ (by rw [← mul_assoc]; exact hx))
  have hq0 : ∀ (ζ : Fin c → R) (i : Fin c),
      T ^ (2 * μ) ∣ (G (T ^ μ • ζ) - G 0 - Am *ᵥ (T ^ μ • ζ)) i := by
    intro ζ i
    have h1 := hG 0 ζ 0 (fun i => by simp) i
    rw [smul_zero, sub_zero, add_zero, Ideal.mem_span_singleton] at h1
    exact h1
  choose q hq using hq0
  have hqv : ∀ ζ, G (T ^ μ • ζ) = G 0 + Am *ᵥ (T ^ μ • ζ) + T ^ (2 * μ) • q ζ := by
    intro ζ
    funext i
    have h1 := hq ζ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h1 ⊢
    linear_combination h1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin c → R) → (Fin c → R),
      ∀ ζ, Φ ζ = -e₀ - (T ^ (μ - h) * δ') • (Am.adjugate *ᵥ q ζ) := ⟨_, fun _ => rfl⟩
  have hT2 : T ^ (2 * μ) = (Am.det * T ^ μ) * (T ^ (μ - h) * δ') := by
    have e : 2 * μ = μ + (μ - h) + h := by omega
    rw [e, pow_add, pow_add, ← hdet]
    ring
  have hadj : ∀ ζ, Am.adjugate *ᵥ G (T ^ μ • ζ) = (Am.det * T ^ μ) • (ζ - Φ ζ) := by
    intro ζ
    have e1 : Am.adjugate *ᵥ (Am *ᵥ (T ^ μ • ζ)) = (Am.det * T ^ μ) • ζ := by
      rw [mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec, one_mulVec, smul_smul]
    have e2 : Am.adjugate *ᵥ (T ^ (2 * μ) • q ζ) = T ^ (2 * μ) • (Am.adjugate *ᵥ q ζ) :=
      mulVec_smul _ _ _
    rw [hqv, mulVec_add, mulVec_add, hG0, e1, e2, hΦ]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    rw [hT2]
    ring
  have hfix : ∀ ζ, G (T ^ μ • ζ) = 0 ↔ Φ ζ = ζ := by
    intro ζ
    constructor
    · intro h0
      have h1 := hadj ζ
      rw [h0, mulVec_zero] at h1
      exact (sub_eq_zero.mp (vector_eq_zero_of_smul_eq_zero hδTx h1.symm)).symm
    · intro hf
      have h1 : Am.adjugate *ᵥ G (T ^ μ • ζ) = 0 := by rw [hadj, hf, sub_self, smul_zero]
      have h2 : Am *ᵥ (Am.adjugate *ᵥ G (T ^ μ • ζ)) = Am.det • G (T ^ μ • ζ) := by
        rw [mulVec_mulVec, mul_adjugate, Matrix.smul_mulVec, one_mulVec]
      rw [h1, mulVec_zero] at h2
      exact vector_eq_zero_of_smul_eq_zero hδx h2.symm
  have hcontr : ∀ (n : ℕ) (ζ ζ' : Fin c → R), (∀ i, T ^ n ∣ ζ i - ζ' i) →
      ∀ i, T ^ (n + 1) ∣ Φ ζ i - Φ ζ' i := by
    intro n ζ ζ' hn
    have hqd : ∀ j, T ^ n ∣ (q ζ - q ζ') j := by
      intro j
      have h1 := hG n ζ ζ' (fun i => Ideal.mem_span_singleton.mpr (hn i)) j
      rw [Ideal.mem_span_singleton] at h1
      have e : (G (T ^ μ • ζ) - G (T ^ μ • ζ') - Am *ᵥ (T ^ μ • (ζ - ζ'))) j =
          T ^ (2 * μ) * (q ζ j - q ζ' j) := by
        rw [hqv ζ, hqv ζ', smul_sub, mulVec_sub]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e, pow_add] at h1
      obtain ⟨r, hr⟩ := h1
      refine ⟨r, sub_eq_zero.mp (hTx (2 * μ) _ ?_)⟩
      simp only [Pi.sub_apply]
      linear_combination hr
    intro i
    have hw := dvd_mulVec_apply Am.adjugate _ (q ζ - q ζ') hqd i
    have e : Φ ζ i - Φ ζ' i = -(T ^ (μ - h) * δ') * (Am.adjugate *ᵥ (q ζ - q ζ')) i := by
      rw [hΦ, hΦ, mulVec_sub]
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    rw [e]
    have h2 : T ^ (n + 1) ∣ T ^ (μ - h) * T ^ n := by
      rw [← pow_add]
      exact pow_dvd_pow T (by omega)
    exact h2.trans (mul_dvd_mul (dvd_neg.mpr (dvd_mul_right _ _)) hw)
  obtain ⟨x, -, hxs⟩ : ∃ x : ℕ → (Fin c → R), x 0 = -e₀ ∧ ∀ k, x (k + 1) = Φ (x k) :=
    ⟨fun k => Φ^[k] (-e₀), rfl, fun k => Function.iterate_succ_apply' _ _ _⟩
  have hcauchy : ∀ k i, T ^ k ∣ x (k + 1) i - x k i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have h1 := hcontr k (x (k + 1)) (x k) ih i
      rwa [← hxs k, ← hxs (k + 1)] at h1
  have hlim : ∀ i, ∃ L : R, ∀ n, T ^ n ∣ x n i - L := fun i =>
    exists_limit_of_pow_dvd_sub hcompl.toIsPrecomplete (fun n => x n i) (fun n => hcauchy n i)
  choose L hL using hlim
  have sep := hcompl.toIsHausdorff
  have hLfix : Φ L = L := by
    funext i
    refine sub_eq_zero.mp (eq_zero_of_forall_pow_dvd sep _ fun n => ?_)
    have h1 := hcontr n L (x n) (fun j => dvd_sub_comm.mp (hL j n)) i
    rw [← hxs n] at h1
    have h2 := dvd_add h1 (hL i (n + 1))
    rw [sub_add_sub_cancel] at h2
    exact (pow_dvd_pow T (Nat.le_succ n)).trans h2
  refine ⟨L, ⟨(hfix L).mpr hLfix, fun i => ?_⟩, fun y ⟨hy, _⟩ => ?_⟩
  · rw [Ideal.mem_span_singleton]
    have e : L i + e₀ i = -(T ^ (μ - h) * δ') * (Am.adjugate *ᵥ q L) i := by
      conv_lhs => rw [← hLfix]
      rw [hΦ]
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_right _ _)) _
  · have hy' := (hfix y).mp hy
    have hall : ∀ n i, T ^ n ∣ y i - L i := by
      intro n
      induction n with
      | zero => intro i; simp
      | succ n ih =>
        intro i
        have h1 := hcontr n y L ih i
        rwa [hy', hLfix] at h1
    funext i
    exact sub_eq_zero.mp (eq_zero_of_forall_pow_dvd sep _ fun n => hall n i)

end Desingularization.FunctorialResolution.FormalTubes
