import Desingularization.LogResolution.ContractionFlows.TranslateSubstComposition
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def substVar (i : Fin j) (g : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := PowerSeries.subst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) g

lemma coeff_substVar (i : Fin j) (g : PowerSeries P) (J : Fin j →₀ ℕ) :
    coeff J (substVar i g) = if J = Finsupp.single i (J i) then PowerSeries.coeff (J i) g else 0 := by
  classical
  unfold substVar
  convert PowerSeries.coeff_subst_single i g J

lemma coeff_single_substVar (i : Fin j) (g : PowerSeries P) (n : ℕ) :
    coeff (Finsupp.single i n) (substVar i g) = PowerSeries.coeff n g := by
  rw [coeff_substVar]
  simp

lemma substVar_injective (i : Fin j) : Function.Injective (substVar (P := P) i) := fun f g h => by
  ext n
  rw [← coeff_single_substVar i f n, ← coeff_single_substVar i g n, h]

lemma constantCoeff_substVar (i : Fin j) (g : PowerSeries P) : constantCoeff (substVar i g) = PowerSeries.constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero i, coeff_single_substVar,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeffNormLeOne_substVar (i : Fin j) {g : PowerSeries P} (hg : CoeffNormLeOne g) : CoeffNormLeOne (substVar i g) := fun J => by
  rw [coeff_substVar]
  split_ifs
  · exact hg _
  · simp

lemma coeffNormLeOne_of_coeffNormLeOne_substVar (i : Fin j) {g : PowerSeries P} (hg : CoeffNormLeOne (substVar i g)) : CoeffNormLeOne g := fun J => by
  have h1 := hg (Finsupp.single i (J ()))
  rw [coeff_single_substVar] at h1
  have hJ : J = Finsupp.single () (J ()) := by
    ext
    simp
  rw [hJ]
  exact h1

lemma hasSubst_X (i : Fin j) : PowerSeries.HasSubst (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := PowerSeries.HasSubst.X i

lemma substVar_C (i : Fin j) (c : P) : substVar i (PowerSeries.C c) = C c := PowerSeries.subst_C c

lemma substVar_X (i : Fin j) : substVar i (PowerSeries.X : PowerSeries P) = X i := PowerSeries.subst_X (hasSubst_X i)

lemma substVar_mul (i : Fin j) (f g : PowerSeries P) : substVar i (f * g) = substVar i f * substVar i g :=
  PowerSeries.subst_mul (hasSubst_X i) f g

lemma substVar_add (i : Fin j) (f g : PowerSeries P) : substVar i (f + g) = substVar i f + substVar i g :=
  PowerSeries.subst_add (hasSubst_X i) f g

lemma substVar_sub (i : Fin j) (f g : PowerSeries P) : substVar i (f - g) = substVar i f - substVar i g :=
  PowerSeries.subst_sub (hasSubst_X i) f g

lemma substVar_pow (i : Fin j) (f : PowerSeries P) (n : ℕ) : substVar i (f ^ n) = substVar i f ^ n :=
  PowerSeries.subst_pow (hasSubst_X i) f n

lemma substVar_subst {σ : Type} [Finite σ] (i : Fin j) {u : σ → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (F : MvPowerSeries σ P) :
    substVar i (subst u F) = subst (fun m => substVar i (u m)) F := by
  unfold substVar
  rw [PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i)]
  rfl

lemma subst_substVar {k : ℕ} (i : Fin j) {b : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries k P} (hb : ∀ m, constantCoeff (b m) = 0)
    (g : PowerSeries P) : subst b (substVar i g) = PowerSeries.subst (b i) g := by
  unfold substVar
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i) (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext _
  exact subst_X (hasSubst_of_constantCoeff_zero hb) i

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
