import Desingularization.SemistableReduction.TaylorPolydiscs.PowerCharExpansionUniqueness
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {j : ℕ} {H : Type u} [Field H] (p : ℕ)

def digitEquiv (a : ℕ) : Fin (p ^ a) × Fin p ≃ Fin (p ^ (a + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p a).symm)

lemma digitEquiv_val (a : ℕ) (x : Fin (p ^ a) × Fin p) : (digitEquiv p a x : ℕ) = x.2 + p * x.1 := by
  simp [digitEquiv, finProdFinEquiv]

def boxProdEquiv (a : ℕ) : (Fin j → Fin (p ^ a)) × (Fin j → Fin p) ≃ (Fin j → Fin (p ^ (a + 1))) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => digitEquiv p a)

lemma boxProdEquiv_apply (a : ℕ) (e : Fin j → Fin (p ^ a)) (i : Fin j → Fin p) (m : Fin j) :
    (boxProdEquiv p a (e, i) m : ℕ) = i m + p * e m := by
  simp [boxProdEquiv, digitEquiv_val]

variable [Fact p.Prime] [CharP H p] (y : Fin j → H)

theorem exists_eq_sum_mul_pow_char_pow (hy : ∀ x : H, ∃ c : (Fin j → Fin p) → H, x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p)
    (a : ℕ) : ∀ x : H, ∃ c : (Fin j → Fin (p ^ a)) → H,
      x = ∑ I, (∏ m, y m ^ (I m : ℕ)) * c I ^ p ^ a := by
  induction a with
  | zero =>
    intro x
    refine ⟨fun _ => x, ?_⟩
    have h0 : 0 < p ^ 0 := by rw [pow_zero]; exact Nat.one_pos
    have hu : ∀ I : Fin j → Fin (p ^ 0), I = fun _ => ⟨0, h0⟩ := fun I => funext fun m =>
      Fin.ext (by
        have h1 : (I m : ℕ) < 1 := by simpa using (I m).isLt
        show (I m : ℕ) = 0; omega)
    rw [Finset.sum_eq_single (fun _ => ⟨0, h0⟩)]
    · simp
    · intro b _ hb; exact absurd (hu b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ a ih =>
    intro x
    obtain ⟨c, hc⟩ := hy x
    choose d hd using fun I => ih (c I)
    refine ⟨fun E => d ((boxProdEquiv p a).symm E).2 ((boxProdEquiv p a).symm E).1, ?_⟩
    rw [← Equiv.sum_comp (boxProdEquiv p a), Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [hc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hd I, sum_pow_char, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_succ, ← mul_assoc]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [boxProdEquiv_apply, ← pow_mul, ← pow_add, mul_comm p]

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration
