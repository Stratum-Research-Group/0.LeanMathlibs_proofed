import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.ExponentBox

variable {r : ℕ}

theorem pow_smul_add_mem_of_le (Q : AddSubmonoid (Fin r → ℤ)) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    {b : Fin r → ℤ} (hb : b ∈ Q) {p : ℕ} (hp : 0 < p) {m n : ℕ} (hmn : m ≤ n) {x : Fin r → ℤ}
    (h : p ^ n • x + b ∈ Q) : p ^ m • x + b ∈ Q := by
  have hle : p ^ m ≤ p ^ n := Nat.pow_le_pow_right hp hmn
  apply hsat _ (p ^ n) (pow_pos hp n)
  have heq : p ^ n • (p ^ m • x + b) = p ^ m • (p ^ n • x + b) + (p ^ n - p ^ m) • b := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast [Nat.cast_sub hle]
    ring
  rw [heq]
  exact Q.add_mem (Q.nsmul_mem h _) (Q.nsmul_mem hb _)

theorem mem_of_forall_pow_smul_add_mem (Q : AddSubmonoid (Fin r → ℤ)) (S : Finset (Fin r → ℤ))
    (hS : AddSubmonoid.closure (S : Set (Fin r → ℤ)) = Q)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {b : Fin r → ℤ} {p : ℕ} (hp : 1 < p)
    {x : Fin r → ℤ} (h : ∀ n : ℕ, p ^ n • x + b ∈ Q) : x ∈ Q := by
  classical
  have hc : ∀ n : ℕ, ∃ c : (Fin r → ℤ) → ℕ, ∑ a ∈ S, c a • a = p ^ n • x + b := by
    intro n
    have hn := h n
    rw [← hS, AddSubmonoid.mem_closure_finset] at hn
    obtain ⟨f, -, hf⟩ := hn
    exact ⟨f, hf⟩
  choose c hc using hc
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := S → ℕ) (fun n (a : S) => c n (a : Fin r → ℤ))
  have hlt : p ^ m < p ^ n := Nat.pow_lt_pow_right hp hmn
  apply hsat x (p ^ n - p ^ m) (Nat.sub_pos_of_lt hlt)
  have hsum : ∑ a ∈ S, (c n a - c m a) • a = ∑ a ∈ S, c n a • a - ∑ a ∈ S, c m a • a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    exact sub_nsmul a (hle ⟨a, ha⟩)
  have heq : (p ^ n - p ^ m) • x = ∑ a ∈ S, (c n a - c m a) • a := by
    rw [hsum, hc n, hc m, add_sub_add_right_eq_sub]
    exact sub_nsmul x hlt.le
  rw [heq, ← hS]
  exact AddSubmonoid.sum_mem _ fun a ha => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) _

def boxHalfWidth (S : Finset (Fin r → ℤ)) (b : Fin r → ℤ) (k : Fin r) : ℤ := ∑ a ∈ S, |a k| + |b k|

theorem exists_mem_box_smul_add_mem (Q : AddSubmonoid (Fin r → ℤ)) (S : Finset (Fin r → ℤ))
    (hS : AddSubmonoid.closure (S : Set (Fin r → ℤ)) = Q) {b : Fin r → ℤ} {q : ℕ} (hq : 0 < q)
    {x : Fin r → ℤ} (h : q • x + b ∈ Q) :
    ∃ x' : Fin r → ℤ, x' ∈ Fintype.piFinset (fun k => Finset.Icc (-(boxHalfWidth S b k)) (boxHalfWidth S b k)) ∧
      q • x' + b ∈ Q ∧ (x' ∈ Q → x ∈ Q) := by
  classical
  rw [← hS, AddSubmonoid.mem_closure_finset] at h
  obtain ⟨c, -, hc⟩ := h
  obtain ⟨y, hy⟩ : ∃ y : Fin r → ℤ, y = ∑ a ∈ S, (c a / q) • a := ⟨_, rfl⟩
  have hyQ : y ∈ Q := by
    rw [hy, ← hS]
    exact AddSubmonoid.sum_mem _ fun a ha => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) _
  have hck : ∀ k, ∑ a ∈ S, ((c a : ℕ) : ℤ) * a k = (q : ℤ) * x k + b k := fun k => by
    have := congrFun hc k
    simpa [Finset.sum_apply, nsmul_eq_mul] using this
  have hyk : ∀ k, y k = ∑ a ∈ S, ((c a / q : ℕ) : ℤ) * a k := fun k => by
    rw [hy]; simp [Finset.sum_apply, nsmul_eq_mul]
  have hdm : ∀ a, ((c a : ℕ) : ℤ) = (q : ℤ) * ((c a / q : ℕ) : ℤ) + ((c a % q : ℕ) : ℤ) := fun a => by
    exact_mod_cast (Nat.div_add_mod (c a) q).symm
  have hk : ∀ k, (q : ℤ) * (x k - y k) + b k = ∑ a ∈ S, ((c a % q : ℕ) : ℤ) * a k := fun k => by
    have h2 : ∑ a ∈ S, ((c a % q : ℕ) : ℤ) * a k =
        ∑ a ∈ S, ((c a : ℕ) : ℤ) * a k - ∑ a ∈ S, (q : ℤ) * (((c a / q : ℕ) : ℤ) * a k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hdm a]; ring
    rw [h2, hck k, hyk k, mul_sub, Finset.mul_sum]; ring
  refine ⟨x - y, ?_, ?_, fun hx' => by simpa using Q.add_mem hx' hyQ⟩
  · rw [Fintype.mem_piFinset]
    intro k
    rw [Finset.mem_Icc, ← abs_le]
    have hq' : (0 : ℤ) < q := by exact_mod_cast hq
    have hsum : |∑ a ∈ S, ((c a % q : ℕ) : ℤ) * a k| ≤ ∑ a ∈ S, (q : ℤ) * |a k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul, Nat.abs_cast]
      have : ((c a % q : ℕ) : ℤ) ≤ q := by exact_mod_cast (Nat.mod_lt _ hq).le
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hb' : |b k| ≤ (q : ℤ) * |b k| := le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hq)
    have hScaledBound : (q : ℤ) * |x k - y k| ≤ (q : ℤ) * boxHalfWidth S b k := by
      have e : (q : ℤ) * (x k - y k) = ∑ a ∈ S, ((c a % q : ℕ) : ℤ) * a k - b k := by linarith [hk k]
      have : |(q : ℤ) * (x k - y k)| ≤ (q : ℤ) * boxHalfWidth S b k := by
        rw [e]
        refine (abs_sub _ _).trans ?_
        unfold boxHalfWidth
        rw [mul_add, Finset.mul_sum]
        exact add_le_add hsum hb'
      rwa [abs_mul, abs_of_pos hq'] at this
    simpa using le_of_mul_le_mul_left hScaledBound hq'
  · have hid : q • (x - y) + b = ∑ a ∈ S, (c a % q) • a := by
      ext k
      have := hk k
      simp only [Pi.add_apply, nsmul_eq_mul, Finset.sum_apply] at this ⊢
      exact this
    rw [hid, ← hS]
    exact AddSubmonoid.sum_mem _ fun a ha => AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure ha) _

theorem exists_pow_forall_mem_of_smul_add_mem {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hfg : Q.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) {b : Fin r → ℤ} (hb : b ∈ Q) (p : ℕ) (hp : 1 < p) :
    ∃ n : ℕ, ∀ x : Fin r → ℤ, (p ^ n) • x + b ∈ Q → x ∈ Q := by
  classical
  obtain ⟨S, hS, -⟩ := hfg.exists_minimal_closure_eq
  have hp0 : 0 < p := by omega
  have hex : ∀ x' : Fin r → ℤ, x' ∉ Q → ∃ n : ℕ, p ^ n • x' + b ∉ Q := fun x' hx' => by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hx' (mem_of_forall_pow_smul_add_mem Q S hS hsat hp hne)
  choose! Nf hNf using hex
  refine ⟨(Fintype.piFinset (fun k => Finset.Icc (-(boxHalfWidth S b k)) (boxHalfWidth S b k))).sup Nf, fun x hx => ?_⟩
  obtain ⟨x', hB, hQ', himp⟩ := exists_mem_box_smul_add_mem Q S hS (pow_pos hp0 _) hx
  apply himp
  by_contra hx'
  exact hNf x' hx' (pow_smul_add_mem_of_le Q hsat hb hp0 (Finset.le_sup hB) hQ')

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.ExponentBox
