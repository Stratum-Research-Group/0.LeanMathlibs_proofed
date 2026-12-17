import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TotalOrder
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma limit_stabilizes (s : ℕ → series j P)
    (hs : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (s (l + 1) - s l) = 0)
    (I : Fin j →₀ ℕ) (n : ℕ) : coeff I (s (I.degree + 1 + n)) = coeff I (s (I.degree + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hs (I.degree + 1 + n) I (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [← add_assoc, h, ih]

theorem exists_tendsto (s : ℕ → series j P)
    (hs : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (s (l + 1) - s l) = 0) :
    ∃ u : series j P, ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0 := by
  let u : series j P := fun I => coeff I (s (I.degree + 1))
  have hu : ∀ I, coeff I u = coeff I (s (I.degree + 1)) := fun _ => rfl
  refine ⟨u, fun l I hI => ?_⟩
  rw [map_sub, sub_eq_zero, hu]
  obtain ⟨n, rfl⟩ : ∃ n, l = I.degree + 1 + n := ⟨l - (I.degree + 1), by omega⟩
  exact (limit_stabilizes s hs I n).symm

lemma coeff_eq_of_tendsto (u : series j P) (s : ℕ → series j P)
    (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) (I : Fin j →₀ ℕ) (l : ℕ)
    (hl : I.degree < l) : coeff I u = coeff I (s l) := by
  have h := hu l I hl
  rwa [map_sub, sub_eq_zero] at h

theorem eq_zero_of_limit (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (u : series j P) (s : ℕ → series j P)
    (hs : ∀ l, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q (s l)) (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.Annihilates T i q u := by
  intro n hn hnq
  ext I
  set K : Fin j →₀ ℕ := Finsupp.single i n
  set d := I.degree + K.degree + 1
  have h := order_coeff_T T hT (u - s d) d (hu d) K I (by omega)
  rw [map_sub, map_sub, map_sub, hs d n hn hnq, map_zero, sub_zero] at h
  rw [h, map_zero]

theorem isIntegral_of_tendsto (u : series j P) (s : ℕ → series j P)
    (hs : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (s l)) (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral u := by
  intro I
  rw [coeff_eq_of_tendsto u s hu I (I.degree + 1) (by omega)]
  exact hs _ I

theorem limit_mul_left (a u : series j P) (s : ℕ → series j P)
    (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) :
    ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (a * u - a * s l) = 0 := by
  classical
  intro l I hI
  rw [← mul_sub, coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.2.degree ≤ I.degree := by
    rw [← hx, map_add]; omega
  rw [hu l x.2 (by omega), mul_zero]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
