import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentations
import Desingularization.CompleteValuedFields.EvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.InitialModel
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma subst_X (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : subst (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) f = f :=
  congrFun (subst_self (σ := Fin j) (R := P)) f

lemma evalAt_X (a : Fin j → P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum a (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = a m := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.evalTsum, tsum_eq_single (Finsupp.single m 1) (fun I hI => by simp [coeff_X, hI])]
  simp

lemma isInt_X (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

lemma isInt_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  intro I
  rw [coeff_one]
  split_ifs <;> simp

lemma jac_X : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
  classical
  have h : (Matrix.of fun a b : Fin j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = 1 := by
    ext a b I
    have h0 : coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) =
        ((I b + 1 : ℕ) : P) * coeff (I + Finsupp.single b 1) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl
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
  rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, h, Matrix.det_one]

lemma constN_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  refine ⟨by simp, fun I => ?_⟩
  simpa using isInt_one (j := j) (P := P) I

lemma supN_zero : Desingularization.NonarchimedeanAnalysis.supNorm (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp [Desingularization.NonarchimedeanAnalysis.supNorm]

lemma isQuot_X (p : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  classical
  refine ⟨fun m => ⟨isInt_X m, by simp⟩, by rw [jac_X]; exact constN_one,
    ⟨1, fun _ => 1, fun _ => isInt_one, fun f _ => ⟨fun _ => f, fun _ => ‹_›, ?_⟩, fun c _ i => ?_⟩,
    0, 0, one_pos.trans_le' le_rfl, fun f hf => ⟨f, hf, ?_⟩⟩
  · simp [subst_X]
  · have : i = 0 := Subsingleton.elim _ _
    subst this
    simp [subst_X]
  · simp [subst_X, supN_zero]

lemma isAutFixingOrigin_X : UniversalPolydiscs.IsAutFixingOrigin (fun m : Fin j => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  classical
  refine ⟨⟨fun m => ⟨isInt_X m, by simp⟩, ?_⟩, fun m => by simp⟩
  rw [jac_X]; simp
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}

lemma isBdd_baseMap (S : PowerSeriesModel p ι t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) :=
  ⟨_, fun _ => S.vc.contr _ _⟩

theorem isQuotientCoordinates_full_X (S : PowerSeriesModel p ι t j) (hj : j ≤ n) :
    IsQuotientCoordinates S hj .top (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (baseMap S hj) := by
  classical
  refine ⟨isQuot_X p, ⟨0, UniversalPolydiscs.IsArtinSchreierTower.base _ isAutFixingOrigin_X⟩, fun m => ⟨isBdd_baseMap S hj m, (subst_X _).symm⟩,
    fun a a' ha _ => ?_, fun E S' _ a a' ha _ => ?_⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [evalAt_X] using h m⟩,
      fun h m => by rw [h.2]⟩
  · exact ⟨fun h => ⟨ha, funext fun m => by simpa only [map_X, evalAt_X] using h m⟩,
      fun h m => by rw [h.2]⟩
end

end Desingularization.SemistableReduction.AffinoidFrames.InitialModel
