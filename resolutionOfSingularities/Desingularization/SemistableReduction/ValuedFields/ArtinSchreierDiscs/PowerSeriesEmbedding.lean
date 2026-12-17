import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RescaleCompRecenter
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

noncomputable def embedding (i : Fin j) (g : PowerSeries P) : series j P := PowerSeries.subst (X i : series j P) g

lemma embed_coeff (i : Fin j) (g : PowerSeries P) (J : Fin j →₀ ℕ) :
    coeff J (embedding i g) = if J = Finsupp.single i (J i) then PowerSeries.coeff (J i) g else 0 := by
  classical
  unfold embedding
  convert PowerSeries.coeff_subst_single i g J

lemma embed_coeff_single (i : Fin j) (g : PowerSeries P) (n : ℕ) :
    coeff (Finsupp.single i n) (embedding i g) = PowerSeries.coeff n g := by
  rw [embed_coeff]
  simp

lemma embed_injective (i : Fin j) : Function.Injective (embedding (P := P) i) := fun f g h => by
  ext n
  rw [← embed_coeff_single i f n, ← embed_coeff_single i g n, h]

lemma embed_constantCoeff (i : Fin j) (g : PowerSeries P) : constantCoeff (embedding i g) = PowerSeries.constantCoeff g := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← Finsupp.single_zero i, embed_coeff_single,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma embed_isIntegral (i : Fin j) {g : PowerSeries P} (hg : IntegralityCondition g) : IntegralityCondition (embedding i g) := fun J => by
  rw [embed_coeff]
  split_ifs
  · exact hg _
  · simp

lemma isIntegral_of_embed (i : Fin j) {g : PowerSeries P} (hg : IntegralityCondition (embedding i g)) : IntegralityCondition g := fun J => by
  have h1 := hg (Finsupp.single i (J ()))
  rw [embed_coeff_single] at h1
  have hJ : J = Finsupp.single () (J ()) := by
    ext
    simp
  rw [hJ]
  exact h1

lemma hasSubst_X (i : Fin j) : PowerSeries.HasSubst (X i : series j P) := PowerSeries.HasSubst.X i

lemma embed_C (i : Fin j) (c : P) : embedding i (PowerSeries.C c) = C c := PowerSeries.subst_C c

lemma embed_X (i : Fin j) : embedding i (PowerSeries.X : PowerSeries P) = X i := PowerSeries.subst_X (hasSubst_X i)

lemma embed_mul (i : Fin j) (f g : PowerSeries P) : embedding i (f * g) = embedding i f * embedding i g :=
  PowerSeries.subst_mul (hasSubst_X i) f g

lemma embed_add (i : Fin j) (f g : PowerSeries P) : embedding i (f + g) = embedding i f + embedding i g :=
  PowerSeries.subst_add (hasSubst_X i) f g

lemma embed_sub (i : Fin j) (f g : PowerSeries P) : embedding i (f - g) = embedding i f - embedding i g :=
  PowerSeries.subst_sub (hasSubst_X i) f g

lemma embed_pow (i : Fin j) (f : PowerSeries P) (n : ℕ) : embedding i (f ^ n) = embedding i f ^ n :=
  PowerSeries.subst_pow (hasSubst_X i) f n

lemma embed_subst {σ : Type} [Finite σ] (i : Fin j) {u : σ → PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0) (F : MvPowerSeries σ P) :
    embedding i (subst u F) = subst (fun m => embedding i (u m)) F := by
  unfold embedding
  rw [PowerSeries.subst_def, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i)]
  rfl

lemma subst_embed {k : ℕ} (i : Fin j) {b : Fin j → series k P} (hb : ∀ m, constantCoeff (b m) = 0)
    (g : PowerSeries P) : subst b (embedding i g) = PowerSeries.subst (b i) g := by
  unfold embedding
  rw [PowerSeries.subst_def, PowerSeries.subst_def, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X i) (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext _
  exact subst_X (hasSubst_of_constantCoeff_zero hb) i

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
