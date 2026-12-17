import Foliation.Curves.GlobalStep.InvariantIdealBlowupStatements
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section DStable
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L) {B : Subalgebra k L}

theorem isDerivationStable_mul {I J : Ideal B} (hI : IsDerivationStable δ I) (hJ : IsDerivationStable δ J) : IsDerivationStable δ (I * J) := by
  intro x hx
  refine Submodule.mul_induction_on (C := fun (x : B) => ∃ z ∈ I * J, (z : L) = δ (x : L)) hx ?_ ?_
  · intro m hm n hn
    obtain ⟨z1, hz1, e1⟩ := hI m hm
    obtain ⟨z2, hz2, e2⟩ := hJ n hn
    refine ⟨m * z2 + z1 * n, Ideal.add_mem _ (Ideal.mul_mem_mul hm hz2) (Ideal.mul_mem_mul hz1 hn), ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, e1, e2, Derivation.leibniz, smul_eq_mul]
    ring
  · rintro x y ⟨z1, hz1, e1⟩ ⟨z2, hz2, e2⟩
    exact ⟨z1 + z2, Ideal.add_mem _ hz1 hz2, by simp only [Subalgebra.coe_add, e1, e2, map_add]⟩

theorem isDerivationStable_sup {I J : Ideal B} (hI : IsDerivationStable δ I) (hJ : IsDerivationStable δ J) : IsDerivationStable δ (I ⊔ J) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨z1, hz1, e1⟩ := hI y hy
  obtain ⟨z2, hz2, e2⟩ := hJ z hz
  exact ⟨z1 + z2, Submodule.mem_sup.2 ⟨z1, hz1, z2, hz2, rfl⟩, by simp only [Subalgebra.coe_add, e1, e2, map_add]⟩

theorem isDerivationStable_pow {I : Ideal B} (hI : IsDerivationStable δ I) : ∀ n : ℕ, 0 < n → IsDerivationStable δ (I ^ n)
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by rw [pow_one]; exact hI
  | n + 2, _ => by rw [pow_succ]; exact isDerivationStable_mul δ (isDerivationStable_pow hI (n + 1) (Nat.succ_pos n)) hI

end DStable

theorem isInvariant_iff_isInvariantIdealExponentOne (k K : Type u) [Field k] [Field K] [Algebra k K] (D : Derivation k K K) (X W V : Model k K)
    (c : IdealSheaf k K) : IsInvariantIdeal D X W V c ↔ IsInvariantIdealExponentOne D X W V c := by
  constructor
  · intro h R hR
    obtain ⟨L, _, _, _, _, ch, hRA, N, hN, c', hst, hsame⟩ := h R hR
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRA, c' ^ N,
      isDerivationStable_pow ch.δ hst N hN, ?_⟩
    unfold PowSameIntegralClosure at hsame ⊢
    rwa [pow_one]
  · intro h R hR
    obtain ⟨L, _, _, _, _, ch, hRA, c', hst, hsame⟩ := h R hR
    exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ch, hRA, 1, one_pos, c', hst, hsame⟩

section Val
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem le_val_sum_of_forall_le (μ : AddValuation L (WithTop ℤ)) {ι : Type*} (s : Finset ι) (f : ι → L) (b : WithTop ℤ)
    (h : ∀ i ∈ s, b ≤ μ (f i)) : b ≤ μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
      (AddValuation.map_add μ _ _)

theorem le_val_of_mem_span_pow (μ : AddValuation L (WithTop ℤ)) {B : Subalgebra k L} (hB : ∀ b ∈ B, 0 ≤ μ b)
    {I : Set L} {t : ℤ} (_ht : 0 ≤ t) (hI : ∀ x ∈ I, (t : WithTop ℤ) ≤ μ x) :
    ∀ (j : ℕ), ∀ x ∈ ((Submodule.span B I) ^ j : Submodule B L), (((j : ℤ) * t : ℤ) : WithTop ℤ) ≤ μ x := by
  have hspan : ∀ x ∈ Submodule.span B I, (t : WithTop ℤ) ≤ μ x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => (t : WithTop ℤ) ≤ μ x) ?_ ?_ ?_ ?_ hx
    · exact hI
    · simp
    · intro a b _ _ ha hb; exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)
    · intro r a _ ha
      rw [Subalgebra.smul_def, smul_eq_mul, AddValuation.map_mul]
      have := hB r r.2
      calc (t : WithTop ℤ) = 0 + t := by simp
        _ ≤ μ r + μ a := add_le_add this ha
  intro j
  induction j with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    obtain ⟨b, rfl⟩ := (Submodule.mem_one).1 hx
    simpa using hB _ b.2
  | succ j ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x => ((((j + 1 : ℕ) : ℤ) * t : ℤ) : WithTop ℤ) ≤ μ x) hx ?_ ?_
    · intro m hm n hn
      rw [AddValuation.map_mul]
      have h1 := ih m hm
      have h2 := hspan n hn
      have e : (((j + 1 : ℕ) : ℤ) * t : ℤ) = (j : ℤ) * t + t := by push_cast; ring
      rw [e, WithTop.coe_add]
      exact add_le_add h1 h2
    · intro a b ha hb; exact le_trans (le_min ha hb) (AddValuation.map_add μ _ _)

theorem le_val_of_mem_icl (μ : AddValuation L (WithTop ℤ)) {B : Subalgebra k L} (hB : ∀ b ∈ B, 0 ≤ μ b)
    {I : Set L} {t : ℤ} (ht : 0 ≤ t) (hI : ∀ x ∈ I, (t : WithTop ℤ) ≤ μ x) :
    ∀ f ∈ integralClosureIdeal B I, (t : WithTop ℤ) ≤ μ f := by
  intro f hf
  obtain ⟨n, c, hn, hc, heq⟩ := hf
  by_contra hlt
  push Not at hlt
  have hf0 : f ≠ 0 := by
    rintro rfl; rw [AddValuation.map_zero] at hlt; exact not_top_lt hlt
  obtain ⟨a, ha⟩ : ∃ a : ℤ, μ f = a := by
    have h1 : μ f ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hf0
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 h1
    exact ⟨a, ha.symm⟩
  have hat : a < t := by rw [ha] at hlt; exact_mod_cast hlt
  have hfn : μ (f ^ n) = (((n : ℤ) * a : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_pow, ha, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hsum : ((((n : ℤ) * a + 1 : ℤ)) : WithTop ℤ) ≤ μ (∑ i ∈ Finset.range n, c (n - i) * f ^ i) := by
    apply le_val_sum_of_forall_le
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [AddValuation.map_mul, AddValuation.map_pow, ha]
    have hc' := le_val_of_mem_span_pow μ hB ht hI (n - i) (c (n - i)) (hc (n - i))
    have hle : (n : ℤ) * a + 1 ≤ ((n - i : ℕ) : ℤ) * t + (i : ℤ) * a := by
      have : ((n - i : ℕ) : ℤ) = (n : ℤ) - i := by rw [Nat.cast_sub hi'.le]
      rw [this]
      have h1 : (1 : ℤ) ≤ (n : ℤ) - i := by omega
      nlinarith
    calc ((((n : ℤ) * a + 1 : ℤ)) : WithTop ℤ) ≤ (((((n - i : ℕ) : ℤ) * t + (i : ℤ) * a) : ℤ) : WithTop ℤ) := by
          exact_mod_cast hle
      _ = ((((n - i : ℕ) : ℤ) * t : ℤ) : WithTop ℤ) + i • ((a : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_nsmul, ← WithTop.coe_add, nsmul_eq_mul]
      _ ≤ μ (c (n - i)) + i • ((a : ℤ) : WithTop ℤ) := add_le_add hc' le_rfl
  have hlt2 : μ (f ^ n) < μ (∑ i ∈ Finset.range n, c (n - i) * f ^ i) := by
    rw [hfn]; refine lt_of_lt_of_le ?_ hsum; exact_mod_cast (lt_add_one _)
  have := AddValuation.map_add_eq_of_lt_left μ hlt2
  rw [heq, AddValuation.map_zero, hfn] at this
  exact WithTop.top_ne_coe this

end Val

end Foliation.Curves.GlobalStep
