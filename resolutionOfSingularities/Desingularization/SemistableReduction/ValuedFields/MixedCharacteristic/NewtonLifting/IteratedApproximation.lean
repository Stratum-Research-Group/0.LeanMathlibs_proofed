import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.NewtonLifting.NewtonIteration
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting

open MvPolynomial

theorem exists_approximating_seq {α : Type*} (P : ℕ → α → Prop) (Q : ℕ → α → α → Prop) (a0 : α) (h0 : P 0 a0)
    (step : ∀ n a, P n a → ∃ a', P (n + 1) a' ∧ Q n a a') :
    ∃ s : ℕ → α, s 0 = a0 ∧ ∀ n, P n (s n) ∧ Q n (s n) (s (n + 1)) := by
  choose nx h1 h2 using step
  let t : (n : ℕ) → {a // P n a} := fun n =>
    Nat.rec ⟨a0, h0⟩ (fun n a => ⟨nx n a.1 a.2, h1 n a.1 a.2⟩) n
  exact ⟨fun n => (t n).1, rfl, fun n => ⟨(t n).2, h2 n (t n).1 (t n).2⟩⟩

variable {B : Type*} {ι : Type*} {R : Type*} [CommRing B] [CommRing R] [Algebra B R]

theorem top_pow_smul (ε : R) (n : ℕ) :
    ((Ideal.span {ε}) ^ n • ⊤ : Submodule R R) = Ideal.span {ε ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

theorem exists_limit (ε : R) [IsPrecomplete (Ideal.span {ε}) R] (a : ℕ → R)
    (h : ∀ n, a (n + 1) - a n ∈ Ideal.span {ε ^ n}) : ∃ L, ∀ n, L - a n ∈ Ideal.span {ε ^ n} := by
  have hc : AdicCompletion.IsAdicCauchy (Ideal.span {ε}) R a := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [top_pow_smul, SModEq.sub_mem, ← neg_sub]
    exact neg_mem (h n)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› hc
  refine ⟨L, fun n => ?_⟩
  have hn := hL n
  rw [top_pow_smul, SModEq.sub_mem, ← neg_sub] at hn
  simpa using neg_mem hn

theorem eq_zero_of_forall_mem (ε : R) [IsHausdorff (Ideal.span {ε}) R] (x : R)
    (h : ∀ n, x ∈ Ideal.span {ε ^ n}) : x = 0 := by
  refine IsHausdorff.haus ‹_› x (fun n => ?_)
  rw [top_pow_smul, SModEq.sub_mem, sub_zero]
  exact h n

theorem eq_of_apply_X_eq (J : Ideal R) (g g' : MvPolynomial ι B →ₐ[B] R)
    (h : ∀ i, g' (X i) - g (X i) ∈ J) (p : MvPolynomial ι B) : g' p - g p ∈ J := by
  have hc : (Ideal.Quotient.mkₐ B J).comp g' = (Ideal.Quotient.mkₐ B J).comp g :=
    MvPolynomial.algHom_ext (fun i => by
      simpa using (Ideal.Quotient.eq.2 (h i)))
  have h2 := congrArg (fun φ => φ p) hc
  exact Ideal.Quotient.eq.1 (by simpa using h2)

theorem mem_span_pow_of_le (ε y : R) {m n : ℕ} (h : m ≤ n) : y * ε ^ n ∈ Ideal.span {ε ^ m} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Ideal.mem_span_singleton'.2 ⟨y * ε ^ k, by ring⟩

theorem span_le_of_le (ε y : R) {m n : ℕ} (h : m ≤ n) :
    Ideal.span {y * ε ^ n} ≤ Ideal.span {ε ^ m} :=
  (Ideal.span_singleton_le_iff_mem _).2 (mem_span_pow_of_le ε y h)

theorem NewtonIterationData.exists_lift {I : Ideal (MvPolynomial ι B)} {ϖ : B}
    {hh : ι → MvPolynomial ι B} (N : NewtonIterationData I ϖ hh)
    (hϖ : ∀ r : R, algebraMap B R ϖ * r = 0 → r = 0) (ε : R)
    [IsAdicComplete (Ideal.span {ε}) R] (K : ℕ)
    (hK : ε ^ K ∈ Ideal.span {algebraMap B R ϖ * ε})
    (g : MvPolynomial ι B →ₐ[B] R)
    (hg : ∀ h ∈ I, g h ∈ Ideal.span {algebraMap B R ϖ ^ 2 * ε}) :
    ∃ G : MvPolynomial ι B →ₐ[B] R, (∀ h ∈ I, G h = 0) ∧
      ∀ p, G p - g p ∈ Ideal.span {algebraMap B R ϖ * ε} := by
  set w := algebraMap B R ϖ with hw
  obtain ⟨s, hs0, hs⟩ := exists_approximating_seq
    (fun n (g : MvPolynomial ι B →ₐ[B] R) => ∀ h ∈ I, g h ∈ Ideal.span {w ^ 2 * ε ^ 2 ^ n})
    (fun n g g' => ∀ p, g' p - g p ∈ Ideal.span {w * ε ^ 2 ^ n}) g (by simpa using hg)
    (fun n g hg => by
      obtain ⟨g', h1, h2⟩ := N.exists_next_approx hϖ (ε ^ 2 ^ n) g hg
      refine ⟨g', ?_, h2⟩
      rwa [← pow_mul, ← pow_succ] at h1)
  have hlim : ∀ i, ∃ L, ∀ n, L - s n (X i) ∈ Ideal.span {ε ^ n} := fun i =>
    exists_limit ε (fun n => s n (X i))
      (fun n => span_le_of_le ε w (Nat.lt_two_pow_self).le ((hs n).2 (X i)))
  choose L hL using hlim
  have hG : ∀ n p, aeval L p - s n p ∈ Ideal.span {ε ^ n} := fun n p =>
    eq_of_apply_X_eq _ (s n) (aeval L) (fun i => by rw [aeval_X]; exact hL i n) p
  refine ⟨aeval L, fun h hI => eq_zero_of_forall_mem ε _ (fun n => ?_), fun p => ?_⟩
  · have hm := Ideal.add_mem _ (hG n h)
      (span_le_of_le ε (w ^ 2) (Nat.lt_two_pow_self).le ((hs n).1 h hI))
    simpa using hm
  · have h1 : ∀ n, s n p - g p ∈ Ideal.span {w * ε} := fun n => by
      induction n with
      | zero => simp [hs0]
      | succ n ih =>
        have h2 : s (n + 1) p - s n p ∈ Ideal.span {w * ε} := by
          obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 ((hs n).2 p)
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := n))
          exact Ideal.mem_span_singleton'.2 ⟨a * ε ^ k, by rw [← ha, hk]; ring⟩
        have hm := Ideal.add_mem _ h2 ih
        simpa using hm
    have h3 : aeval L p - s K p ∈ Ideal.span {w * ε} :=
      (Ideal.span_singleton_le_iff_mem _).2 hK (hG K p)
    have hm := Ideal.add_mem _ h3 (h1 K)
    simpa using hm

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.NewtonLifting
