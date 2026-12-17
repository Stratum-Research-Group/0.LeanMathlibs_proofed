import Desingularization.SemistableReduction.InitialFrames.ArtinSchreierCoordinateSubstitution
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

abbrev InvariantBoundedSeries (a : Fin j) (π : P) (C0 : ℝ) : Type u := {q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs q ∧ Desingularization.NonarchimedeanAnalysis.supNorm q ≤ C0 ∧ IsTranslationInvariant a π q}

noncomputable def divisionStep (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : InvariantBoundedSeries a π C0) : InvariantBoundedSeries a π C0 :=
  ⟨(exists_eq_restrictVarAt_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose, (exists_eq_restrictVarAt_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.1,
    (exists_eq_restrictVarAt_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.1.trans x.2.2.1,
    (exists_eq_restrictVarAt_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.1⟩

lemma eq_restrictVarAt_add_mul_divisionStep (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : InvariantBoundedSeries a π C0) :
    x.1 = restrictVarAt a 0 x.1 + artinSchreierCoord p a π * (divisionStep hP p a hπ0 hπ C0 x).1 :=
  (exists_eq_restrictVarAt_add_artinSchreierCoord_mul hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.2

theorem exists_eq_subst_artinSchreierSubst_of_isTranslationInvariant (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hinv : IsTranslationInvariant a π g) :
    ∃ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ g = subst (UniversalPolydiscs.artinSchreierSubst p a π) h := by
  classical
  set C0 := Desingularization.NonarchimedeanAnalysis.supNorm g
  let x0 : InvariantBoundedSeries a π C0 := ⟨g, hg, le_rfl, hinv⟩
  let qs : ℕ → InvariantBoundedSeries a π C0 := fun n => (divisionStep hP p a hπ0 hπ C0)^[n] x0
  have hqs : ∀ n, qs (n + 1) = divisionStep hP p a hπ0 hπ C0 (qs n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  let gs : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n => restrictVarAt a 0 (qs n).1
  have hgs : ∀ n, IndependentOfVar a (gs n) := fun n => independentOfVar_restrictVarAt a 0 _
  have h0 : ‖(0 : P)‖ ≤ 1 := by simp
  have hexp : ∀ N, g = ∑ n ∈ Finset.range N, gs n * artinSchreierCoord p a π ^ n + artinSchreierCoord p a π ^ N * (qs N).1 := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]; rfl
    | succ N ih =>
      rw [ih, eq_restrictVarAt_add_mul_divisionStep hP p a hπ0 hπ C0 (qs N), ← hqs N, Finset.sum_range_succ]
      ring
  let h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff (I.erase a) (gs (I a))
  have hcoeff : ∀ I, coeff I h = coeff (I.erase a) (gs (I a)) := fun I => rfl
  have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h := ⟨C0, fun I => by
    rw [hcoeff]
    exact (norm_coeff_restrictVarAt_le_supN (qs (I a)).2.1 a h0 _).trans (qs (I a)).2.2.1⟩
  refine ⟨h, hbdd, ?_⟩
  have hAS := hasSubst_artinSchreierSubst p a π
  ext J
  set N := J a + 1
  have hdiv : (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ N ∣ h - ∑ n ∈ Finset.range N, gs n * X a ^ n := by
    rw [X_pow_dvd_iff]
    intro I hI
    rw [map_sub, map_sum]
    simp only [coeff_mul_X_pow_of_independentOfVar (hgs _)]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hI), hcoeff, sub_self]
  obtain ⟨hN, he⟩ := hdiv
  have hh : h = ∑ n ∈ Finset.range N, gs n * X a ^ n + X a ^ N * hN := by rw [← he]; ring
  have hsub : subst (UniversalPolydiscs.artinSchreierSubst p a π) h = ∑ n ∈ Finset.range N, gs n * artinSchreierCoord p a π ^ n + artinSchreierCoord p a π ^ N * subst (UniversalPolydiscs.artinSchreierSubst p a π) hN := by
    rw [hh]
    simp only [← MvPowerSeries.substAlgHom_apply hAS, map_add, map_sum, map_mul, map_pow]
    simp only [MvPowerSeries.substAlgHom_apply, subst_artinSchreierSubst_X, subst_artinSchreierSubst_of_independentOfVar p π (hgs _)]
  have hdiff : subst (UniversalPolydiscs.artinSchreierSubst p a π) h - g = artinSchreierCoord p a π ^ N * (subst (UniversalPolydiscs.artinSchreierSubst p a π) hN - (qs N).1) := by
    rw [hsub]; conv_lhs => rw [hexp N]
    ring
  have hdvd : (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ N ∣ subst (UniversalPolydiscs.artinSchreierSubst p a π) h - g := by
    rw [hdiff, artinSchreierCoord_eq_X_mul p a π, mul_pow, mul_assoc]
    exact Dvd.intro _ rfl
  have := (X_pow_dvd_iff.1 hdvd) J (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance
