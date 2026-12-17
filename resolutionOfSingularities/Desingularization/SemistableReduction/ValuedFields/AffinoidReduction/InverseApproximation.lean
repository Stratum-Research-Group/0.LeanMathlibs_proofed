import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BasicSubstitution
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

abbrev state (a : Fin j) (π : P) (C0 : ℝ) : Type u := {q : series j P // IsBounded q ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm q ≤ C0 ∧ invariant a π q}

noncomputable def nextState (hP : LargeAction k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : state a π C0) : state a π C0 :=
  ⟨(approx_succ hP p a hπ0 hπ x.2.1 x.2.2.2).choose, (approx_succ hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.1,
    (approx_succ hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.1.trans x.2.2.1,
    (approx_succ hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.1⟩

lemma approx_eq (hP : LargeAction k P) (p : ℕ) [Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) (C0 : ℝ) (x : state a π C0) :
    x.1 = boundedRing a 0 x.1 + layerVariables p a π * (nextState hP p a hπ0 hπ C0 x).1 :=
  (approx_succ hP p a hπ0 hπ x.2.1 x.2.2.2).choose_spec.2.2.2

theorem inverse_basicSubst (hP : LargeAction k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : series j P} (hg : IsBounded g) (hinv : invariant a π g) :
    ∃ h : series j P, IsBounded h ∧ g = subst (HullDynamics.artinSchreier p a π) h := by
  classical
  set C0 := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g
  let x0 : state a π C0 := ⟨g, hg, le_rfl, hinv⟩
  let qs : ℕ → state a π C0 := fun n => (nextState hP p a hπ0 hπ C0)^[n] x0
  have hqs : ∀ n, qs (n + 1) = nextState hP p a hπ0 hπ C0 (qs n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  let gs : ℕ → series j P := fun n => boundedRing a 0 (qs n).1
  have hgs : ∀ n, IsFree a (gs n) := fun n => freeTerm_remainder a 0 _
  have h0 : ‖(0 : P)‖ ≤ 1 := by simp
  have hexp : ∀ N, g = ∑ n ∈ Finset.range N, gs n * layerVariables p a π ^ n + layerVariables p a π ^ N * (qs N).1 := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]; rfl
    | succ N ih =>
      rw [ih, approx_eq hP p a hπ0 hπ C0 (qs N), ← hqs N, Finset.sum_range_succ]
      ring
  let h : series j P := fun I => coeff (I.erase a) (gs (I a))
  have hcoeff : ∀ I, coeff I h = coeff (I.erase a) (gs (I a)) := fun I => rfl
  have hbdd : IsBounded h := ⟨C0, fun I => by
    rw [hcoeff]
    exact (bddAbove_norm_remainder (qs (I a)).2.1 a h0 _).trans (qs (I a)).2.2.1⟩
  refine ⟨h, hbdd, ?_⟩
  have hAS := hasSubst_basicSubst p a π
  ext J
  set N := J a + 1
  have hdiv : (X a : series j P) ^ N ∣ h - ∑ n ∈ Finset.range N, gs n * X a ^ n := by
    rw [X_pow_dvd_iff]
    intro I hI
    rw [map_sub, map_sum]
    simp only [coeff_freeTerm_mul_X_pow (hgs _)]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hI), hcoeff, sub_self]
  obtain ⟨hN, he⟩ := hdiv
  have hh : h = ∑ n ∈ Finset.range N, gs n * X a ^ n + X a ^ N * hN := by rw [← he]; ring
  have hsub : subst (HullDynamics.artinSchreier p a π) h = ∑ n ∈ Finset.range N, gs n * layerVariables p a π ^ n + layerVariables p a π ^ N * subst (HullDynamics.artinSchreier p a π) hN := by
    rw [hh]
    simp only [← substAlgHom_apply hAS, map_add, map_sum, map_mul, map_pow]
    simp only [substAlgHom_apply, subst_basicSubst_X, subst_basicSubst_freeTerm p π (hgs _)]
  have hdiff : subst (HullDynamics.artinSchreier p a π) h - g = layerVariables p a π ^ N * (subst (HullDynamics.artinSchreier p a π) hN - (qs N).1) := by
    rw [hsub]; conv_lhs => rw [hexp N]
    ring
  have hdvd : (X a : series j P) ^ N ∣ subst (HullDynamics.artinSchreier p a π) h - g := by
    rw [hdiff, substFactor_eq_mul p a π, mul_pow, mul_assoc]
    exact Dvd.intro _ rfl
  have := (X_pow_dvd_iff.1 hdvd) J (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion
