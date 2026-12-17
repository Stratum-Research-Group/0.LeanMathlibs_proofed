import Mathlib
open IsLocalRing Polynomial Ideal

namespace Desingularization.WeakFactorization.QuotientPullback.RegularParameters

theorem range_fin_append {α : Type*} {m n : ℕ} (u : Fin m → α) (w : Fin n → α) :
    Set.range (Fin.append u w) = Set.range u ∪ Set.range w := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left u w j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right u w j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left u w j⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right u w j⟩

theorem ncard_range_fin_le {α : Type*} {n : ℕ} (u : Fin n → α) : (Set.range u).ncard ≤ n := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  simp [Set.ncard_univ]

variable {R : Type*} [CommRing R]

theorem exists_regular_parameters_localization_polynomial [IsRegularLocalRing R] {m : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = m)
    (p : Ideal R[X]) [p.IsPrime] (max : p.comap C = maximalIdeal R) :
    ∃ n : ℕ, ∃ y : Fin n → Localization.AtPrime p,
      Ideal.span (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i))) ∪ Set.range y) =
        maximalIdeal (Localization.AtPrime p) ∧
      ringKrullDim (Localization.AtPrime p) = ((m + n : ℕ) : WithBot ℕ∞) := by
  classical
  haveI hL : IsRegularLocalRing (Localization.AtPrime p) :=
    Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal R p max
  set q : Ideal R[X] := (maximalIdeal R).map C with hq
  have hqspan : q = Ideal.span (Set.range (fun i => C (z i))) := by
    rw [hq, ← hz, Ideal.map_span, ← Set.range_comp]
    rfl
  have hqle : q ≤ p := by
    rw [hq, ← max]
    exact Ideal.map_comap_le
  haveI hqprime : q.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hhtq : q.height = (m : ℕ∞) := by
    rw [hq, Polynomial.height_map_C]
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hdim] at h
    exact_mod_cast h
  have hdimL : ringKrullDim (Localization.AtPrime p) = p.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
  have hmapp : p.map (algebraMap R[X] (Localization.AtPrime p)) =
      maximalIdeal (Localization.AtPrime p) := Localization.AtPrime.map_eq_maximalIdeal
  have hzmap : Ideal.span (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i)))) =
      q.map (algebraMap R[X] (Localization.AtPrime p)) := by
    rw [hqspan, Ideal.map_span, ← Set.range_comp]
    rfl
  have upper : ∀ (n : ℕ) (y : Fin n → Localization.AtPrime p),
      Ideal.span (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i))) ∪
        Set.range y) = maximalIdeal (Localization.AtPrime p) →
      ringKrullDim (Localization.AtPrime p) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
    intro n y hy
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, ← hy]
    have hfin : (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i))) ∪
        Set.range y).Finite := (Set.finite_range _).union (Set.finite_range _)
    have hle := (Submodule.spanFinrank_span_le_ncard_of_finite (R := Localization.AtPrime p) hfin).trans
      ((Set.ncard_union_le _ _).trans
        (add_le_add (ncard_range_fin_le _) (ncard_range_fin_le y)))
    exact_mod_cast hle
  by_cases hpq : p = q
  · have hspan : Ideal.span (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i))) ∪
        Set.range (Fin.elim0 : Fin 0 → Localization.AtPrime p)) =
        maximalIdeal (Localization.AtPrime p) := by
      rw [Set.range_eq_empty (Fin.elim0 : Fin 0 → Localization.AtPrime p), Set.union_empty, hzmap,
        ← hmapp, ← hpq]
    refine ⟨0, Fin.elim0, hspan, le_antisymm (upper 0 _ hspan) ?_⟩
    have hph : p.height = (m : ℕ∞) := by rw [← hhtq, ← hpq]
    rw [hdimL, hph]
    simp
  · have hlt : q < p := lt_of_le_of_ne hqle (Ne.symm hpq)
    obtain ⟨f, -, hf⟩ := Polynomial.exists_monic_span_sup_map_eq R p
      (by rw [max]; exact maximalIdeal.isMaximal R) (by rw [max]; exact hpq)
    rw [max, ← hq] at hf
    let y : Fin 1 → Localization.AtPrime p := fun _ => algebraMap R[X] (Localization.AtPrime p) f
    have hspan : Ideal.span (Set.range (fun i => algebraMap R[X] (Localization.AtPrime p) (C (z i))) ∪
        Set.range y) = maximalIdeal (Localization.AtPrime p) := by
      have hy : Set.range y = {algebraMap R[X] (Localization.AtPrime p) f} := Set.range_const
      rw [hy, Ideal.span_union, hzmap, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_sup,
        ← hf, hmapp]
    refine ⟨1, y, hspan, le_antisymm (upper 1 y hspan) ?_⟩
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [hhtq] at h1
    rw [hdimL]
    exact_mod_cast h1

end Desingularization.WeakFactorization.QuotientPullback.RegularParameters
