import Desingularization.SemistableReduction.PthRootSeries.TranslateComposition
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def substVariable (i : Fin j) (g : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := PowerSeries.subst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) g

lemma coeff_substVariable (i : Fin j) (g : PowerSeries P) (J : Fin j →₀ ℕ) :
    coeff J (substVariable i g) = if J = Finsupp.single i (J i) then PowerSeries.coeff (J i) g else 0 := by
  classical
  unfold substVariable
  convert PowerSeries.coeff_subst_single i g J

lemma coeff_single_substVariable (i : Fin j) (g : PowerSeries P) (n : ℕ) :
    coeff (Finsupp.single i n) (substVariable i g) = PowerSeries.coeff n g := by
  rw [coeff_substVariable]
  simp

lemma substVariable_injective (i : Fin j) : Function.Injective (substVariable (P := P) i) := fun f g h => by
  ext n
  rw [← coeff_single_substVariable i f n, ← coeff_single_substVariable i g n, h]

lemma constantCoeff_substVariable (i : Fin j) (g : PowerSeries P) : constantCoeff (substVariable i g) = PowerSeries.constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero i, coeff_single_substVariable,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeffsNormLeOne_substVariable (i : Fin j) {g : PowerSeries P} (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (substVariable i g) := fun J => by
  rw [coeff_substVariable]
  split_ifs
  · exact hg _
  · simp

lemma coeffsNormLeOne_of_substVariable (i : Fin j) {g : PowerSeries P} (hg : CoeffsNormLeOne (substVariable i g)) : CoeffsNormLeOne g := fun J => by
  have h1 := hg (Finsupp.single i (J ()))
  rw [coeff_single_substVariable] at h1
  have hJ : J = Finsupp.single () (J ()) := by
    ext
    simp
  rw [hJ]
  exact h1

lemma hasSubst_X (i : Fin j) : PowerSeries.HasSubst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := PowerSeries.HasSubst.X i

lemma substVariable_C (i : Fin j) (c : P) : substVariable i (PowerSeries.C c) = C c := PowerSeries.subst_C c

lemma substVariable_X (i : Fin j) : substVariable i (PowerSeries.X : PowerSeries P) = X i := PowerSeries.subst_X (hasSubst_X i)

lemma substVariable_mul (i : Fin j) (f g : PowerSeries P) : substVariable i (f * g) = substVariable i f * substVariable i g :=
  PowerSeries.subst_mul (hasSubst_X i) f g

lemma substVariable_add (i : Fin j) (f g : PowerSeries P) : substVariable i (f + g) = substVariable i f + substVariable i g :=
  PowerSeries.subst_add (hasSubst_X i) f g

lemma substVariable_sub (i : Fin j) (f g : PowerSeries P) : substVariable i (f - g) = substVariable i f - substVariable i g :=
  PowerSeries.subst_sub (hasSubst_X i) f g

lemma substVariable_pow (i : Fin j) (f : PowerSeries P) (n : ℕ) : substVariable i (f ^ n) = substVariable i f ^ n :=
  PowerSeries.subst_pow (hasSubst_X i) f n

lemma substVariable_subst {σ : Type} [Finite σ] (i : Fin j) {u : σ → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (F : MvPowerSeries σ P) :
    substVariable i (subst u F) = subst (fun m => substVariable i (u m)) F := by
  unfold substVariable
  rw [PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i)]
  rfl

lemma subst_substVariable {k : ℕ} (i : Fin j) {b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries k P} (hb : ∀ m, constantCoeff (b m) = 0)
    (g : PowerSeries P) : subst b (substVariable i g) = PowerSeries.subst (b i) g := by
  unfold substVariable
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i) (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext _
  exact subst_X (hasSubst_of_constantCoeff_zero hb) i

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower
