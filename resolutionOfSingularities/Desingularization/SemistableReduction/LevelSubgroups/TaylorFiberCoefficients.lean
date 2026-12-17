import Desingularization.SemistableReduction.LevelSubgroups.ClosedFieldOfSameFiberNorm
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

theorem evalTsum_fiberCoeff_eq_evalTsum_taylor {H P : Type u} [NormedField H] [IsUltrametricDist H] [NormedField P]
    [IsUltrametricDist P] [CompleteSpace P] (ι : H →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) {n j : ℕ}
    (hj : j ≤ n) (T : H →+* MvPowerSeries (Fin n) H) (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : H)) * coeff (J + K) (T x))
    {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (x : H) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (frameCoeff hj (map ι (T x)) I) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (extendBasePoint hj a₀) (map ι (T (coeff (Finsupp.mapDomain Subtype.val I) (T x)))) := by
  rw [evalAt_extendBasePoint hj a₀]
  congr 1
  ext K₀
  set J : Fin n →₀ ℕ := Finsupp.mapDomain Subtype.val I with hJ
  set K : Fin n →₀ ℕ := Finsupp.mapDomain (Fin.castLE hj) K₀ with hK
  show coeff (K + J) (map ι (T x)) =
    coeff (K + Finsupp.mapDomain Subtype.val (0 : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ)) (map ι (T (coeff J (T x))))
  rw [Finsupp.mapDomain_zero, add_zero, coeff_map, coeff_map, hiter]
  have hb : ∀ s, ((J s + K s).choose (K s) : H) = 1 := by
    intro s
    by_cases hs : (s : ℕ) < j
    · have hJs : J s = 0 := by
        rw [hJ]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, rfl⟩
        exact absurd y.2 (not_le.2 hs)
      rw [hJs, zero_add, Nat.choose_self, Nat.cast_one]
    · have hKs : K s = 0 := by
        rw [hK]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨y, rfl⟩
        exact hs y.2
      rw [hKs, Nat.choose_zero_right, Nat.cast_one]
  rw [Finset.prod_eq_one fun s _ => hb s, one_mul, add_comm]

end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
