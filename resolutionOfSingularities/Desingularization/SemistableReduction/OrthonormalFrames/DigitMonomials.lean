import Desingularization.SemistableReduction.OrthonormalFrames.ClosureApproximation
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j : ℕ} (u : Fin j → K')

noncomputable def reducedMonomial (I : Fin j → Fin p) : E := ∏ i, ((u i : K') : E) ^ (I i : ℕ)

noncomputable def digitMonomial {a : ℕ} (D : Fin a → Fin j → Fin p) : E :=
  ∏ t : Fin a, (reducedMonomial u (D t)) ^ (p ^ (t : ℕ))

lemma reducedMonomial_mem (I : Fin j → Fin p) : reducedMonomial u I ∈ K' :=
  K'.prod_mem fun i _ => K'.pow_mem (u i).2 _

lemma digitMonomial_mem {a : ℕ} (D : Fin a → Fin j → Fin p) : digitMonomial u D ∈ K' :=
  K'.prod_mem fun t _ => K'.pow_mem (reducedMonomial_mem u _) _

lemma digitMonomial_cons {a : ℕ} (I : Fin j → Fin p) (D : Fin a → Fin j → Fin p) :
    digitMonomial u (Fin.cons I D : Fin (a + 1) → Fin j → Fin p) = reducedMonomial u I * (digitMonomial u D) ^ p := by
  simp only [digitMonomial, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    pow_one, Fin.val_succ, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← pow_mul, pow_succ]

lemma digitMonomial_fin_zero (D : Fin 0 → Fin j → Fin p) : digitMonomial u D = 1 := by simp [digitMonomial]

lemma sum_digitMonomial_succ_eq_sum_reducedMonomial {a : ℕ} (c : (Fin (a + 1) → Fin j → Fin p) → E) :
    ∑ D, digitMonomial u D * c D ^ (p ^ (a + 1)) =
      ∑ I, reducedMonomial u I * (∑ D : Fin a → Fin j → Fin p, digitMonomial u D * c (Fin.cons I D) ^ (p ^ a)) ^ p := by
  rw [← (Fin.consEquiv fun _ : Fin (a + 1) => Fin j → Fin p).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [sum_pow_char, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  show digitMonomial u (Fin.cons I D : Fin (a + 1) → Fin j → Fin p) * c (Fin.cons I D) ^ (p ^ (a + 1)) = _
  rw [digitMonomial_cons, mul_pow, ← pow_mul, ← pow_succ, mul_assoc]

variable {u}

lemma exists_eq_sum_reducedMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    ∀ x ∈ K', ∃ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') ∧ x = ∑ I, reducedMonomial u I * a I ^ p := by
  intro x hx
  obtain ⟨a, ha⟩ := hu.1 ⟨x, hx⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg Subtype.val ha
  push_cast at this
  simpa [reducedMonomial] using this

lemma norm_pow_le_norm_sum_reducedMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    ∀ a : (Fin j → Fin p) → E, (∀ I, a I ∈ K') → ∀ J, ‖a J‖ ^ p ≤ ‖∑ I, reducedMonomial u I * a I ^ p‖ := by
  intro a ha J
  have h1 := (hu.2 (fun I => ⟨a I, ha I⟩) J).1
  have h2 : ((∑ I, (∏ m, u m ^ (I m : ℕ)) * (⟨a I, ha I⟩ : K') ^ p : K') : E) =
      ∑ I, reducedMonomial u I * a I ^ p := by
    push_cast; rfl
  calc ‖a J‖ ^ p = ‖(⟨a J, ha J⟩ : K')‖ ^ p := rfl
    _ ≤ _ := h1
    _ = _ := by rw [← h2]; rfl

lemma norm_pBasis_le_one (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (m : Fin j) : ‖((u m : K') : E)‖ ≤ 1 :=
  (hu.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

theorem exists_eq_sum_digitMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) :
    ∀ x ∈ K', ∃ c : (Fin a → Fin j → Fin p) → E, (∀ D, c D ∈ K') ∧
      x = ∑ D, digitMonomial u D * c D ^ (p ^ a) := by
  induction a with
  | zero =>
    intro x hx
    refine ⟨fun _ => x, fun _ => hx, ?_⟩
    simp [digitMonomial_fin_zero]
  | succ a ih =>
    intro x hx
    obtain ⟨b, hbK, hb⟩ := exists_eq_sum_reducedMonomial_mul_pow hu x hx
    choose c hcK hc using fun I => ih (b I) (hbK I)
    refine ⟨fun D => c (D 0) (Fin.tail D), fun D => hcK _ _, ?_⟩
    rw [sum_digitMonomial_succ_eq_sum_reducedMonomial, hb]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hc I]
    simp

theorem norm_pow_le_norm_sum_digitMonomial_mul_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : ℕ) :
    ∀ c : (Fin a → Fin j → Fin p) → E, (∀ D, c D ∈ K') →
      ∀ D0, ‖c D0‖ ^ (p ^ a) ≤ ‖∑ D, digitMonomial u D * c D ^ (p ^ a)‖ := by
  induction a with
  | zero =>
    intro c _ D0
    have : ∀ D : Fin 0 → Fin j → Fin p, D = D0 := fun D => Subsingleton.elim _ _
    simp [digitMonomial_fin_zero]
    exact le_of_eq (congrArg _ (congrArg c (Subsingleton.elim _ _)))
  | succ a ih =>
    intro c hc D0
    rw [sum_digitMonomial_succ_eq_sum_reducedMonomial]
    have hb : ∀ I, (∑ D : Fin a → Fin j → Fin p, digitMonomial u D * c (Fin.cons I D) ^ (p ^ a)) ∈ K' :=
      fun I => K'.sum_mem fun D _ => K'.mul_mem (digitMonomial_mem u D) (K'.pow_mem (hc _) _)
    have h1 := norm_pow_le_norm_sum_reducedMonomial_mul_pow hu _ hb (D0 0)
    have h2 := ih (fun D => c (Fin.cons (D0 0) D)) (fun D => hc _) (Fin.tail D0)
    simp only [Fin.cons_self_tail] at h2
    calc ‖c D0‖ ^ (p ^ (a + 1)) = (‖c D0‖ ^ (p ^ a)) ^ p := by rw [← pow_mul, pow_succ]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 p
      _ ≤ _ := h1

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
