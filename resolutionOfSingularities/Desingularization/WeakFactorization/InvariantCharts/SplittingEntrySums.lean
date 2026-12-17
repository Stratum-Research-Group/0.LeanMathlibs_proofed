import Desingularization.WeakFactorization.InvariantCharts.HilbertBasisOfWeightKernel
open scoped BigOperators

namespace Desingularization.WeakFactorization.InvariantCharts

variable {ι : Type*} [Fintype ι]

def entrySumHom : (ι → ℕ) →+ ℕ where
  toFun := entrySum
  map_zero' := by simp [entrySum]
  map_add' := entrySum_add

theorem entrySum_sum_smul {α : Type*} (s : Finset α) (f : α → ℕ) (g : α → (ι → ℕ)) :
    entrySum (∑ a ∈ s, f a • g a) = ∑ a ∈ s, f a * entrySum (g a) := by
  simp only [entrySum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem exists_le_sum_eq {α : Type*} [DecidableEq α] (s : Finset α) (q : α → ℕ) (T : ℕ)
    (hT : T ≤ ∑ a ∈ s, q a) : ∃ p : α → ℕ, (∀ a, p a ≤ q a) ∧ ∑ a ∈ s, p a = T := by
  induction s using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨0, fun _ => Nat.zero_le _, ?_⟩
    simp only [Finset.sum_empty, Pi.zero_apply] at hT ⊢
    omega
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hT
    obtain ⟨p, hpq, hps⟩ := ih (min T (∑ x ∈ s, q x)) (min_le_right _ _)
    refine ⟨Function.update p a (T - min T (∑ x ∈ s, q x)), fun x => ?_, ?_⟩
    · rcases eq_or_ne x a with rfl | hx
      · rw [Function.update_self]; omega
      · rw [Function.update_of_ne hx]; exact hpq x
    · have hrest : ∀ x ∈ s, Function.update p a (T - min T (∑ x ∈ s, q x)) x = p x :=
        fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _
      rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl hrest, hps]
      omega

theorem exists_le_of_entrySum_eq (w : ι → ℤ) : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ m ∈ weightKernel w, ∀ r : ℕ, 1 ≤ r → entrySum m = r * d₀ →
    ∃ u ∈ weightKernel w, u ≤ m ∧ entrySum u = d₀ := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : Finset (ι → ℕ), (H : Set (ι → ℕ)) = hilbertBasis w :=
    ⟨_, (hilbertBasis_finite w).coe_toFinset⟩
  have hmemH : ∀ h ∈ H, h ∈ hilbertBasis w := fun h hh => by rw [← hH]; exact hh
  have hepos : ∀ h ∈ H, 0 < entrySum h := fun h hh => entrySum_pos (hmemH h hh).2.1
  set L := ∏ h ∈ H, entrySum h with hL
  have hLpos : 0 < L := Finset.prod_pos hepos
  have ht : ∀ h ∈ H, L / entrySum h * entrySum h = L :=
    fun h hh => Nat.div_mul_cancel (Finset.dvd_prod_of_mem entrySum hh)
  have htpos : ∀ h ∈ H, 0 < L / entrySum h := by
    intro h hh
    rcases Nat.eq_zero_or_pos (L / entrySum h) with h0 | h0
    · have := ht h hh
      rw [h0, zero_mul] at this
      omega
    · exact h0
  refine ⟨(H.card + 1) * L, Nat.mul_pos (Nat.succ_pos _) hLpos, ?_⟩
  intro m hm r hr hsum
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    exact ⟨m, hm, le_rfl, by rw [hsum, one_mul]⟩
  have hcl := mem_closure_hilbertBasis w m hm
  rw [← hH, AddSubmonoid.mem_closure_finset] at hcl
  obtain ⟨c, -, hc⟩ := hcl
  have hterm : ∀ h ∈ H, c h * entrySum h ≤ L * (c h / (L / entrySum h)) + L := by
    intro h hh
    have h3 := ht h hh
    have h2 := Nat.mod_lt (c h) (htpos h hh)
    generalize L / entrySum h = T at h2 h3 ⊢
    have h1 := Nat.div_add_mod (c h) T
    generalize c h / T = Q at h1 ⊢
    generalize c h % T = R at h1 h2
    rw [← h1, ← h3]
    nlinarith [Nat.mul_le_mul_right (entrySum h) h2.le]
  have hbound : ∑ h ∈ H, c h * entrySum h ≤ L * ∑ h ∈ H, c h / (L / entrySum h) + H.card * L := by
    calc ∑ h ∈ H, c h * entrySum h ≤ ∑ h ∈ H, (L * (c h / (L / entrySum h)) + L) :=
          Finset.sum_le_sum hterm
      _ = L * ∑ h ∈ H, c h / (L / entrySum h) + H.card * L := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
  have htot : entrySum m = ∑ h ∈ H, c h * entrySum h := by rw [← hc, entrySum_sum_smul]
  have key : (H.card + 2) * L ≤ (∑ h ∈ H, c h / (L / entrySum h)) * L := by
    nlinarith [Nat.mul_le_mul_right ((H.card + 1) * L) hr2]
  have hS : H.card + 1 ≤ ∑ h ∈ H, c h / (L / entrySum h) :=
    le_trans (by omega) (Nat.le_of_mul_le_mul_right key hLpos)
  obtain ⟨p, hpq, hps⟩ := exists_le_sum_eq H (fun h => c h / (L / entrySum h)) (H.card + 1) hS
  refine ⟨∑ h ∈ H, (p h * (L / entrySum h)) • h, ?_, ?_, ?_⟩
  · exact AddSubmonoid.sum_mem _ fun h hh => AddSubmonoid.nsmul_mem _ (hmemH h hh).1 _
  · rw [← hc]
    apply Finset.sum_le_sum
    intro h _ i
    simp only [Pi.smul_apply, smul_eq_mul]
    apply Nat.mul_le_mul_right
    calc p h * (L / entrySum h) ≤ c h / (L / entrySum h) * (L / entrySum h) :=
          Nat.mul_le_mul_right _ (hpq h)
      _ ≤ c h := Nat.div_mul_le_self _ _
  · have hcong : ∀ h ∈ H, p h * (L / entrySum h) * entrySum h = p h * L :=
      fun h hh => by rw [mul_assoc, ht h hh]
    rw [entrySum_sum_smul, Finset.sum_congr rfl hcong, ← Finset.sum_mul, hps]

private lemma exists_le_mul_of_le {w : ι → ℤ} {d₀ : ℕ}
    (H : ∀ m ∈ weightKernel w, ∀ r : ℕ, 1 ≤ r → entrySum m = r * d₀ →
      ∃ u ∈ weightKernel w, u ≤ m ∧ entrySum u = d₀) :
    ∀ j n : ℕ, j ≤ n → ∀ m ∈ weightKernel w, entrySum m = n * d₀ →
      ∃ u ∈ weightKernel w, u ≤ m ∧ entrySum u = j * d₀ := by
  intro j
  induction j with
  | zero =>
    intro n _ m _ _
    exact ⟨0, (weightKernel w).zero_mem, fun _ => Nat.zero_le _, by simp [entrySum]⟩
  | succ j ih =>
    intro n hjn m hm hs
    obtain ⟨u, hu, hum, hus⟩ := ih n (by omega) m hm hs
    have hrest : entrySum (m - u) = (n - j) * d₀ := by
      have := entrySum_sub_add hum
      rw [hs, hus] at this
      rw [Nat.sub_mul]
      omega
    obtain ⟨v, hv, hvle, hvs⟩ :=
      H (m - u) (sub_mem_weightKernel hu hm hum) (n - j) (by omega) hrest
    refine ⟨u + v, add_mem hu hv, fun i => ?_, ?_⟩
    · have h1 := hvle i
      have h2 := hum i
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
      omega
    · rw [entrySum_add, hus, hvs]
      ring

private lemma exists_split_aux {w : ι → ℤ} {d₀ : ℕ}
    (H : ∀ m ∈ weightKernel w, ∀ r : ℕ, 1 ≤ r → entrySum m = r * d₀ →
      ∃ u ∈ weightKernel w, u ≤ m ∧ entrySum u = d₀) (d : ℕ) (hd : d₀ ∣ d) :
    ∀ r : ℕ, ∀ m ∈ weightKernel w, entrySum m = r * d →
      ∃ P : Fin r → (ι → ℕ), (∀ j, P j ∈ weightKernel w ∧ entrySum (P j) = d) ∧ ∑ j, P j = m := by
  obtain ⟨k, rfl⟩ := hd
  intro r
  induction r with
  | zero =>
    intro m _ hs
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    rw [zero_mul] at hs
    funext i
    have := Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ _)
    simp [this]
  | succ r ih =>
    intro m hm hs
    obtain ⟨u, hu, hum, hus⟩ := exists_le_mul_of_le H k ((r + 1) * k)
      (Nat.le_mul_of_pos_left k (Nat.succ_pos r)) m hm (by rw [hs]; ring)
    have hrest : entrySum (m - u) = r * (d₀ * k) := by
      have := entrySum_sub_add hum
      rw [hs, hus] at this
      have e : (r + 1) * (d₀ * k) = r * (d₀ * k) + k * d₀ := by ring
      omega
    obtain ⟨P, hP, hPs⟩ := ih (m - u) (sub_mem_weightKernel hu hm hum) hrest
    refine ⟨Fin.cons u P, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · refine ⟨by simpa using hu, ?_⟩
        simp only [Fin.cons_zero]
        rw [hus, mul_comm]
      · simpa using hP j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hPs]
      funext i
      have h2 : u i ≤ m i := hum i
      simp only [Pi.add_apply, Pi.sub_apply]
      omega

theorem exists_split (w : ι → ℤ) : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ r : ℕ, ∀ m ∈ weightKernel w, entrySum m = r * d₀ →
    ∃ P : Fin r → (ι → ℕ), (∀ j, P j ∈ weightKernel w ∧ entrySum (P j) = d₀) ∧ ∑ j, P j = m := by
  obtain ⟨d₀, hd₀, H⟩ := exists_le_of_entrySum_eq w
  exact ⟨d₀, hd₀, fun r m hm hs => exists_split_aux H d₀ dvd_rfl r m hm hs⟩

theorem exists_split_of_dvd (w : ι → ℤ) : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d : ℕ, d₀ ∣ d → ∀ r : ℕ, ∀ m ∈ weightKernel w, entrySum m = r * d →
    ∃ P : Fin r → (ι → ℕ), (∀ j, P j ∈ weightKernel w ∧ entrySum (P j) = d) ∧ ∑ j, P j = m := by
  obtain ⟨d₀, hd₀, H⟩ := exists_le_of_entrySum_eq w
  exact ⟨d₀, hd₀, fun d hd r m hm hs => exists_split_aux H d hd r m hm hs⟩

end Desingularization.WeakFactorization.InvariantCharts
