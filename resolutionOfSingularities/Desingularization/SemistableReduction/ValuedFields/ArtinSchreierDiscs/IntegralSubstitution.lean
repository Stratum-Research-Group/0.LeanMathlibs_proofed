import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UniversalSplitting
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IntegralSeriesUnitBall
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdmissibleAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {R : Type u} [CommRing R]

lemma hasSubst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (h : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero h

lemma subst_subst {σ τ υ : Type} [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ R}
    {b : τ → MvPowerSeries υ R} (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ t, constantCoeff (b t) = 0)
    (f : MvPowerSeries σ R) : subst b (subst a f) = subst (fun s => subst b (a s)) f :=
  subst_comp_subst_apply (hasSubst ha) (hasSubst hb) f

lemma constantCoeff_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) : constantCoeff (subst a f) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst ha) ha hf

lemma subst_X {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    (s : σ) : subst a (X s : MvPowerSeries σ R) = a s := MvPowerSeries.subst_X (hasSubst ha) s

lemma subst_C {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (r : R) :
    subst a (C r : MvPowerSeries σ R) = C r := MvPowerSeries.subst_C r

lemma subst_map {S : Type u} [CommRing S] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (h : R →+* S) (f : MvPowerSeries σ R) :
    map h (subst a f) = subst (fun s => map h (a s)) (map h f) := map_subst (hasSubst ha) f

lemma coeff_map {S : Type u} [CommRing S] {σ : Type} {f : MvPowerSeries σ R} (h : R →+* S)
    (hf : constantCoeff f = 0) : constantCoeff (map h f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_map {Q : Type u} [NormedField Q] {σ : Type} {i : P →+* Q} (hi : iso i)
    {f : MvPowerSeries σ P} (hf : IntegralityCondition f) : IntegralityCondition (map i f) := fun I => by
  rw [MvPowerSeries.coeff_map, hi]; exact hf I

lemma sub_mem_ideal {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, IntegralityCondition (a s)) {f : MvPowerSeries σ P} (hf : IntegralityCondition f) : IntegralityCondition (subst a f) :=
  isIntegral_subst ha0 ha hf

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
