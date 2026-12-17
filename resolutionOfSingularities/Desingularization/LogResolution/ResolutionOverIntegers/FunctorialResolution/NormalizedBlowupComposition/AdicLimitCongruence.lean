import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence

variable {A : Type*} [CommRing A]

theorem smodEq_pow_smul_top_iff_sub_mem (I : Ideal A) (n : ℕ) (a b : A) :
    a ≡ b [SMOD (I ^ n • ⊤ : Submodule A A)] ↔ a - b ∈ I ^ n := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem eq_of_forall_sub_mem_pow (J : Ideal A) (hJ : IsHausdorff J A) (g : ℕ → A) (L L' : A)
    (hL : ∀ N, L - g N ∈ J ^ N) (hL' : ∀ N, L' - g N ∈ J ^ N) : L = L' := by
  rw [← sub_eq_zero]
  apply hJ.haus
  intro n
  rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
  have : L - L' = (L - g n) - (L' - g n) := by ring
  rw [this]
  exact Ideal.sub_mem _ (hL n) (hL' n)

def HasLimitCongruence (J : Ideal A) (K : Ideal A) : Prop :=
  ∀ (g : ℕ → A) (L : A), (∀ k, g (k + 1) - g k ∈ K * J ^ k) → (∀ N, L - g N ∈ J ^ N) → L - g 0 ∈ K

theorem hasLimitCongruence_span_singleton (J : Ideal A) (hJ : IsAdicComplete J A) (x : A) : HasLimitCongruence J (Ideal.span {x}) := by
  unfold HasLimitCongruence
  intro g L hg hL
  obtain ⟨L', hL'⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_limit_of_sub_mem_span_mul_pow J hJ.toIsPrecomplete x g hg
  have e : L = L' := eq_of_forall_sub_mem_pow J hJ.toIsHausdorff g L L' hL
    (fun N => Ideal.mul_le_right (hL' N))
  rw [e]
  exact Ideal.mul_le_left (hL' 0)

theorem sum_range_sub_sum_range_mem_pow (J : Ideal A) (a : ℕ → A) (ha : ∀ k, a k ∈ J ^ k) {m n : ℕ} (h : m ≤ n) :
    (∑ k ∈ Finset.range n, a k) - (∑ k ∈ Finset.range m, a k) ∈ J ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    exact Ideal.add_mem _ ih (Ideal.pow_le_pow_right hmn (ha n))

theorem exists_sub_sum_range_mem_pow_of_isPrecomplete (J : Ideal A) (hJ : IsPrecomplete J A) (a : ℕ → A) (ha : ∀ k, a k ∈ J ^ k) :
    ∃ L, ∀ N, L - ∑ k ∈ Finset.range N, a k ∈ J ^ N := by
  obtain ⟨Y, hY⟩ := hJ.prec (f := fun n => ∑ k ∈ Finset.range n, a k)
    (fun {m n} h => by rw [smodEq_pow_smul_top_iff_sub_mem, ← Ideal.neg_mem_iff, neg_sub]; exact sum_range_sub_sum_range_mem_pow J a ha h)
  exact ⟨Y, fun N => by rw [← Ideal.neg_mem_iff, neg_sub]; exact (smodEq_pow_smul_top_iff_sub_mem _ N _ _).1 (hY N)⟩

theorem hasLimitCongruence_sup (J : Ideal A) (hJ : IsAdicComplete J A) (K₁ K₂ : Ideal A)
    (h₁ : HasLimitCongruence J K₁) (h₂ : HasLimitCongruence J K₂) : HasLimitCongruence J (K₁ ⊔ K₂) := by
  unfold HasLimitCongruence at h₁ h₂ ⊢
  intro g L hg hL
  have hs : ∀ k, ∃ a b, a ∈ K₁ * J ^ k ∧ b ∈ K₂ * J ^ k ∧ g (k + 1) - g k = a + b := by
    intro k
    have := hg k
    rw [Ideal.sup_mul] at this
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 this
    exact ⟨a, b, ha, hb, hab.symm⟩
  choose a b ha hb hab using hs
  have haJ : ∀ k, a k ∈ J ^ k := fun k => Ideal.mul_le_right (ha k)
  have hbJ : ∀ k, b k ∈ J ^ k := fun k => Ideal.mul_le_right (hb k)
  obtain ⟨La, hLa⟩ := exists_sub_sum_range_mem_pow_of_isPrecomplete J hJ.toIsPrecomplete a haJ
  obtain ⟨Lb, hLb⟩ := exists_sub_sum_range_mem_pow_of_isPrecomplete J hJ.toIsPrecomplete b hbJ
  have hstepA : ∀ k, (∑ i ∈ Finset.range (k + 1), a i) - (∑ i ∈ Finset.range k, a i) ∈ K₁ * J ^ k := by
    intro k; rw [Finset.sum_range_succ, add_sub_cancel_left]; exact ha k
  have hstepB : ∀ k, (∑ i ∈ Finset.range (k + 1), b i) - (∑ i ∈ Finset.range k, b i) ∈ K₂ * J ^ k := by
    intro k; rw [Finset.sum_range_succ, add_sub_cancel_left]; exact hb k
  have hA := h₁ _ La hstepA hLa
  have hB := h₂ _ Lb hstepB hLb
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at hA hB
  have htel : ∀ n, g n = g 0 + (∑ k ∈ Finset.range n, a k) + ∑ k ∈ Finset.range n, b k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linear_combination (hab n) + ih
  have e : L = g 0 + La + Lb := eq_of_forall_sub_mem_pow J hJ.toIsHausdorff g _ _ hL (fun N => by
    have : g 0 + La + Lb - g N = (La - ∑ k ∈ Finset.range N, a k) + (Lb - ∑ k ∈ Finset.range N, b k) := by
      rw [htel N]; ring
    rw [this]; exact Ideal.add_mem _ (hLa N) (hLb N))
  rw [e, show g 0 + La + Lb - g 0 = La + Lb by ring]
  exact Submodule.add_mem_sup hA hB

theorem hasLimitCongruence_of_fg (J : Ideal A) (hJ : IsAdicComplete J A) (K : Ideal A) (hK : K.FG) : HasLimitCongruence J K := by
  induction K, hK using Submodule.fg_induction with
  | singleton x => exact hasLimitCongruence_span_singleton J hJ x
  | sup K₁ K₂ _ _ h₁ h₂ => exact hasLimitCongruence_sup J hJ K₁ K₂ h₁ h₂

theorem isAdicComplete_of_le_of_fg (J : Ideal A) (hJ : IsAdicComplete J A) (I : Ideal A) (hI : I.FG)
    (hLe : I ≤ J) : IsAdicComplete I A := by
  have hH : IsHausdorff I A := ⟨fun x hx => hJ.toIsHausdorff.haus x fun n => by
    have := (smodEq_pow_smul_top_iff_sub_mem I n x 0).1 (hx n)
    exact (smodEq_pow_smul_top_iff_sub_mem J n x 0).2 (Ideal.pow_right_mono hLe n this)⟩
  refine { toIsHausdorff := hH, toIsPrecomplete := ⟨fun {f} hf => ?_⟩ }
  · have hfI : ∀ {m n : ℕ}, m ≤ n → f n - f m ∈ I ^ m := fun {m n} h => by
      rw [← Ideal.neg_mem_iff, neg_sub]; exact (smodEq_pow_smul_top_iff_sub_mem I m _ _).1 (hf h)
    obtain ⟨L, hL⟩ := hJ.toIsPrecomplete.prec (f := f)
      (fun {m n} h => (smodEq_pow_smul_top_iff_sub_mem J m _ _).2 (by
        rw [← Ideal.neg_mem_iff, neg_sub]; exact Ideal.pow_right_mono hLe m (hfI h)))
    refine ⟨L, fun n => ?_⟩
    rw [smodEq_pow_smul_top_iff_sub_mem, ← Ideal.neg_mem_iff, neg_sub]
    have hLJ : ∀ N, L - f N ∈ J ^ N := fun N => by
      rw [← Ideal.neg_mem_iff, neg_sub]; exact (smodEq_pow_smul_top_iff_sub_mem J N _ _).1 (hL N)
    have := hasLimitCongruence_of_fg J hJ (I ^ n) (Ideal.FG.pow hI) (fun k => f (n + k)) L
      (fun k => by
        have h1 := hfI (m := n + k) (n := n + k + 1) (by omega)
        rw [pow_add] at h1
        exact Ideal.mul_mono_right (Ideal.pow_right_mono hLe k) h1)
      (fun N => Ideal.pow_le_pow_right (by omega) (hLJ (n + N)))
    simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdicLimitCongruence
