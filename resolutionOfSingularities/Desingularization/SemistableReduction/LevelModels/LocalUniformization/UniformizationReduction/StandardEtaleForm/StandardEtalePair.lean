import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
universe u_1

theorem Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LocalizationAtCenter.standardEtalePair_exists_mul_pow_eq_aeval {R : Type u_1} [CommRing R] (P : StandardEtalePair R) (z : P.Ring) :
    ∃ (p : Polynomial R) (n : ℕ), z * (Polynomial.aeval P.X P.g) ^ n = Polynomial.aeval P.X p := by
  classical
  let I : Ideal (Polynomial (Polynomial R)) :=
    Ideal.span {Polynomial.C P.f, Polynomial.X * Polynomial.C P.g - 1}
  let π : Polynomial (Polynomial R) →ₐ[R] P.Ring := Ideal.Quotient.mkₐ R I
  let G : P.Ring := Polynomial.aeval P.X P.g
  let Good : P.Ring → Prop := fun w => ∃ (p : Polynomial R) (n : ℕ), w * G ^ n = Polynomial.aeval P.X p
  have hadd : ∀ a b, Good a → Good b → Good (a + b) := by
    rintro a b ⟨p, m, hp⟩ ⟨q, k, hq⟩
    refine ⟨p * P.g ^ k + q * P.g ^ m, m + k, ?_⟩
    simp only [map_add, map_mul, map_pow, ← hp, ← hq]
    ring
  have hmul : ∀ a b, Good a → Good b → Good (a * b) := by
    rintro a b ⟨p, m, hp⟩ ⟨q, k, hq⟩
    refine ⟨p * q, m + k, ?_⟩
    simp only [map_mul, ← hp, ← hq]
    ring
  have hπ : ∀ a : Polynomial R, π (Polynomial.C a) = Polynomial.aeval P.X a := by
    intro a
    have hX : (π.comp Polynomial.CAlgHom) Polynomial.X = P.X := rfl
    rw [← hX, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
    rfl
  have hC : ∀ a : Polynomial R, Good (π (Polynomial.C a)) := fun a => ⟨a, 0, by rw [pow_zero, mul_one, hπ]⟩
  have hY : Good (π Polynomial.X) := by
    refine ⟨1, 1, ?_⟩
    rw [pow_one, map_one]
    show π Polynomial.X * Polynomial.aeval P.X P.g = 1
    rw [← hπ, ← map_mul, ← map_one π]
    show Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I z
  show Good (π q)
  induction q using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact hadd _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul]
    exact hmul _ _ h hY
