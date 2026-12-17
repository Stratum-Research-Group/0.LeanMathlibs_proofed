import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

private lemma coe_generator_mul_generator {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {ν ν' : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν') :
    ((Q.generator hx * Q.generator hy : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
      AddMonoidAlgebra.single (ν + ν') (x * y) := by
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]

private lemma eval_generator_step_swap {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    {Q : BigradedData A K} {Λ : Type u} [CommRing Λ] (P : Q.FibrePoint Λ) {a b c d : ℕ} {x y : K}
    (hx : x ∈ Q.piece (a, b + 1)) (hy : y ∈ Q.piece (c, d + 1)) :
    P.eval (Q.generator (Q.piece_step a b hx)) * P.eval (Q.generator hy) =
      P.eval (Q.generator hx) * P.eval (Q.generator (Q.piece_step c d hy)) := by
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  rw [coe_generator_mul_generator, coe_generator_mul_generator]
  congr 1
  exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)

theorem existsUnique_T_value : Rees.ReesPointUniqueExceptionalValue := by
  intro A K _ _ _ Q Λ _ P
  obtain ⟨n, n', m₁, m₂, h₁, h₂, hu⟩ := P.eval_spec
  have hu₂ : IsUnit (P.eval (Q.generator h₂)) := isUnit_of_mul_isUnit_right hu
  refine ⟨P.eval (Q.generator (Q.piece_step 0 n' h₂)) * ↑hu₂.unit⁻¹, ?_, ?_⟩
  · intro a b x hx
    have hs := eval_generator_step_swap P hx h₂
    calc P.eval (Q.generator (Q.piece_step a b hx))
        = P.eval (Q.generator (Q.piece_step a b hx)) * P.eval (Q.generator h₂) * ↑hu₂.unit⁻¹ := by
          rw [mul_assoc, hu₂.mul_val_inv, mul_one]
      _ = P.eval (Q.generator hx) * P.eval (Q.generator (Q.piece_step 0 n' h₂)) * ↑hu₂.unit⁻¹ := by
          rw [hs]
      _ = P.eval (Q.generator (Q.piece_step 0 n' h₂)) * ↑hu₂.unit⁻¹ * P.eval (Q.generator hx) := by
          ring
  · intro t ht
    have h := ht 0 n' m₂ h₂
    rw [h, mul_assoc, hu₂.mul_val_inv, mul_one]

theorem add_pow_char_pow_of_algebra (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type u} [CommRing A]
    [Algebra k A] (e : ℕ) (x y : A) : (x + y) ^ (p ^ e) = x ^ (p ^ e) + y ^ (p ^ e) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  · haveI : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
    exact add_pow_char_pow x y p e

theorem sub_pow_char_pow_of_algebra (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type u} [CommRing A]
    [Algebra k A] (e : ℕ) (x y : A) : (x - y) ^ (p ^ e) = x ^ (p ^ e) - y ^ (p ^ e) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  · haveI : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
    exact sub_pow_char_pow x y e (p := p)

theorem exists_pow_prime_pow_eq (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∀ (e : ℕ) (c : k), ∃ d : k, d ^ (p ^ e) = c := by
  intro e
  induction e with
  | zero => intro c; exact ⟨c, by simp⟩
  | succ e ih =>
    intro c
    obtain ⟨d', hd'⟩ := ih c
    obtain ⟨d, hd⟩ := surjective_frobenius k p d'
    refine ⟨d, ?_⟩
    rw [pow_succ', pow_mul, ← hd', ← hd, frobenius_def]

theorem frobenius_lift_well_defined (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type u} [CommRing A]
    [Algebra k A] {IS : Ideal A} {e m : ℕ} (hrad : IS.IsRadical) (hm : m ≤ p ^ e) (a b : A)
    (h : (Ideal.Quotient.mk IS a) ^ (p ^ e) = (Ideal.Quotient.mk IS b) ^ (p ^ e)) :
    Ideal.Quotient.mk (IS ^ m) (a ^ (p ^ e)) = Ideal.Quotient.mk (IS ^ m) (b ^ (p ^ e)) := by
  have hq : Ideal.Quotient.mk IS (a ^ (p ^ e)) = Ideal.Quotient.mk IS (b ^ (p ^ e)) := by
    rw [map_pow, map_pow, h]
  rw [Ideal.Quotient.eq] at hq ⊢
  rw [← sub_pow_char_pow_of_algebra k p] at hq ⊢
  have hab : a - b ∈ IS := hrad ⟨p ^ e, hq⟩
  exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hab _)

theorem exists_eq_pow_of_mem_frobeniusImage (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (e : ℕ) :
    ∀ z ∈ powerSubalgebra k IS (p ^ e), ∃ a : A, z = (Ideal.Quotient.mk IS a) ^ (p ^ e) := by
  intro z hz
  change z ∈ Algebra.adjoin k _ at hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, rfl⟩
  | algebraMap r =>
    obtain ⟨d, hd⟩ := exists_pow_prime_pow_eq k p e r
    exact ⟨algebraMap k A d, by rw [Ideal.Quotient.mk_algebraMap, ← map_pow, hd]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [map_add, add_pow_char_pow_of_algebra k p]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, by rw [map_mul, mul_pow]⟩

theorem exists_frobenius_power_lift : Rees.ExistsFrobeniusTruncation := by
  intro k _ _ p _ _ A _ _ IS e m hrad hm
  classical
  have hex : ∀ z : powerSubalgebra k IS (p ^ e), ∃ a : A, (z : A ⧸ IS) = (Ideal.Quotient.mk IS a) ^ (p ^ e) :=
    fun z => exists_eq_pow_of_mem_frobeniusImage k p IS e z.1 z.2
  let f : powerSubalgebra k IS (p ^ e) → A ⧸ IS ^ m :=
    fun z => Ideal.Quotient.mk (IS ^ m) ((hex z).choose ^ (p ^ e))
  have hf : ∀ (z : powerSubalgebra k IS (p ^ e)) (a : A), (z : A ⧸ IS) = (Ideal.Quotient.mk IS a) ^ (p ^ e) →
      f z = Ideal.Quotient.mk (IS ^ m) (a ^ (p ^ e)) := fun z a ha =>
    frobenius_lift_well_defined k p hrad hm _ _ ((hex z).choose_spec.symm.trans ha)
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ }, ?_⟩
  · change f 1 = 1
    rw [hf 1 1 (by simp)]
    simp
  · intro z w
    change f (z * w) = f z * f w
    obtain ⟨a, ha⟩ := hex z
    obtain ⟨b, hb⟩ := hex w
    rw [hf z a ha, hf w b hb, hf (z * w) (a * b) (by rw [Subalgebra.coe_mul, ha, hb, map_mul, mul_pow]),
      mul_pow, map_mul]
  · change f 0 = 0
    rw [hf 0 0 (by simp [zero_pow hq])]
    simp [zero_pow hq]
  · intro z w
    change f (z + w) = f z + f w
    obtain ⟨a, ha⟩ := hex z
    obtain ⟨b, hb⟩ := hex w
    rw [hf z a ha, hf w b hb,
      hf (z + w) (a + b) (by rw [Subalgebra.coe_add, ha, hb, map_add, add_pow_char_pow_of_algebra k p]),
      add_pow_char_pow_of_algebra k p, map_add]
  · intro r
    change f _ = _
    obtain ⟨d, hd⟩ := exists_pow_prime_pow_eq k p e r
    rw [hf _ (algebraMap k A d) (by rw [Subalgebra.coe_algebraMap, Ideal.Quotient.mk_algebraMap, ← map_pow, hd]),
      ← map_pow, hd, Ideal.Quotient.mk_algebraMap]
  · intro x
    exact hf _ x rfl

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
