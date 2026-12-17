import Desingularization.SemistableReduction.PthRootSeries.LeadingVarQuotient
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_eq_of_degreewise_cauchy (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hs : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (s (l + 1) - s l) = 0)
    (I : Fin j →₀ ℕ) (n : ℕ) : coeff I (s (I.degree + 1 + n)) = coeff I (s (I.degree + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hs (I.degree + 1 + n) I (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [← add_assoc, h, ih]

theorem exists_degreewise_limit (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hs : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (s (l + 1) - s l) = 0) :
    ∃ u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0 := by
  let u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I (s (I.degree + 1))
  have hu : ∀ I, coeff I u = coeff I (s (I.degree + 1)) := fun _ => rfl
  refine ⟨u, fun l I hI => ?_⟩
  rw [map_sub, sub_eq_zero, hu]
  obtain ⟨n, rfl⟩ : ∃ n, l = I.degree + 1 + n := ⟨l - (I.degree + 1), by omega⟩
  exact (coeff_eq_of_degreewise_cauchy s hs I n).symm

lemma coeff_eq_of_degreewise_limit (u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) (I : Fin j →₀ ℕ) (l : ℕ)
    (hl : I.degree < l) : coeff I u = coeff I (s l) := by
  have h := hu l I hl
  rwa [map_sub, sub_eq_zero] at h

theorem isKilledByHasseDerivs_of_degreewise_limit (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hs : ∀ l, Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q (s l)) (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) :
    Desingularization.SemistableReduction.ArtinSchreierDiscs.IsKilledByHasseDerivs T i q u := by
  intro n hn hnq
  ext I
  set K : Fin j →₀ ℕ := Finsupp.single i n
  set d := I.degree + K.degree + 1
  have h := coeff_coeff_taylor_eq_zero_of_degree_lt T hT (u - s d) d (hu d) K I (by omega)
  rw [map_sub, map_sub, map_sub, hs d n hn hnq, map_zero, sub_zero] at h
  rw [h, map_zero]

theorem isIntegral_of_degreewise_limit (u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hs : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (s l)) (hu : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (u - s l) = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs u := by
  intro I
  rw [coeff_eq_of_degreewise_limit u s hu I (I.degree + 1) (by omega)]
  exact hs _ I

theorem degreewise_limit_mul_left (a u : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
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

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
