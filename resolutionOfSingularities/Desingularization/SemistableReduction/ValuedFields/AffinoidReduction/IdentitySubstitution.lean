import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockConjugacy
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InitialCharts
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma subst_X_self (f : series j P) : subst (fun m : Fin j => (X m : series j P)) f = f :=
  congrFun (subst_self (σ := Fin j) (R := P)) f

lemma eval_X (a : Fin j → P) (m : Fin j) : evalAt a (X m : series j P) = a m := by
  classical
  rw [evalAt, tsum_eq_single (Finsupp.single m 1) (fun I hI => by simp [coeff_X, hI])]
  simp

lemma isIntegral_X (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X m : series j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma isIntegral_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (1 : series j P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma jacobian_X : jacobian (fun m : Fin j => (X m : series j P)) = 1 := by
  classical
  have h : (Matrix.of fun a b : Fin j => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (X a : series j P)) = 1 := by
    ext a b I
    have h0 : coeff I (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (X a : series j P)) =
        ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) (X a : series j P) := rfl
    rw [Matrix.of_apply, h0, coeff_X, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      by_cases hI : I = 0
      · subst hI; simp
      · have : I + Finsupp.single a 1 ≠ Finsupp.single a 1 := fun h => hI (by simpa using h)
        simp [this, hI, coeff_one]
    · have : I + Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h => by
        have h1 := DFunLike.congr_fun h b
        simp [Ne.symm hab] at h1
      simp [this, hab]
  rw [jacobian, h, Matrix.det_one]

lemma norm_const_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (1 : series j P) := by
  classical
  refine ⟨by simp, fun I => ?_⟩
  simpa using isIntegral_one (j := j) (P := P) I

lemma supNorm_zero_eq : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (0 : series j P) = 0 := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm]

lemma isQuotient_X (p : ℕ) : IsQuotient p (fun m : Fin j => (X m : series j P)) := by
  classical
  refine ⟨fun m => ⟨isIntegral_X m, by simp⟩, by rw [jacobian_X]; exact norm_const_one,
    ⟨1, fun _ => 1, fun _ => isIntegral_one, fun f _ => ⟨fun _ => f, fun _ => ‹_›, ?_⟩, fun c _ i => ?_⟩,
    0, 0, one_pos.trans_le' le_rfl, fun f hf => ⟨f, hf, ?_⟩⟩
  · simp [subst_X_self]
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [subst_X_self]
  · simp [subst_X_self, supNorm_zero_eq]

lemma automorphism_X : HullDynamics.autIdentityComponent (fun m : Fin j => (X m : series j P)) := by
  classical
  refine ⟨⟨fun m => ⟨isIntegral_X m, by simp⟩, ?_⟩, fun m => by simp⟩
  rw [jacobian_X]; simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isBounded_coefficients (S : ChartPredatum p ι t j) (hj : j ≤ n) (m : Fin j) : IsBounded (beta S hj m) :=
  ⟨_, fun _ => S.vc.contr _ _⟩

theorem isLevel_top (S : ChartPredatum p ι t j) (hj : j ≤ n) :
    IsTowerLevel S hj .top (fun m => (X m : series j P)) (beta S hj) := by
  classical
  refine ⟨isQuotient_X p, ⟨0, HullDynamics.IsTower.base _ automorphism_X⟩, fun m => ⟨isBounded_coefficients S hj m, (subst_X_self _).symm⟩,
    fun a a' ha _ => ?_, fun E S' _ a a' ha _ => ?_⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [eval_X] using h m⟩,
      fun h m => by rw [h.2]⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [map_X, eval_X] using h m⟩,
      fun h m => by rw [h.2]⟩
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InitialCharts
