import Desingularization.LogResolution.ContractionFlows.ArtinSchreierUniversal
import Desingularization.LogResolution.ContractionFlows.ClosedUnitBallSeries
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {R : Type u} [CommRing R]

lemma hasSubst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (h : ∀ s, constantCoeff (a s) = 0) :
    HasSubst a := hasSubst_of_constantCoeff_zero h

lemma subst_subst {σ τ υ : Type} [Finite σ] [Finite τ] {a : σ → MvPowerSeries τ R}
    {b : τ → MvPowerSeries υ R} (ha : ∀ s, constantCoeff (a s) = 0) (hb : ∀ t, constantCoeff (b t) = 0)
    (f : MvPowerSeries σ R) : subst b (subst a f) = subst (fun s => subst b (a s)) f :=
  subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero ha) (hasSubst_of_constantCoeff_eq_zero hb) f

lemma constantCoeff_subst_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    {f : MvPowerSeries σ R} (hf : constantCoeff f = 0) : constantCoeff (subst a f) = 0 :=
  MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero ha) ha hf

lemma subst_X_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (ha : ∀ s, constantCoeff (a s) = 0)
    (s : σ) : subst a (X s : MvPowerSeries σ R) = a s := subst_X (hasSubst_of_constantCoeff_eq_zero ha) s

lemma subst_C {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R} (r : R) :
    subst a (C r : MvPowerSeries σ R) = C r := MvPowerSeries.subst_C r

lemma map_subst {S : Type u} [CommRing S] {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, constantCoeff (a s) = 0) (h : R →+* S) (f : MvPowerSeries σ R) :
    map h (subst a f) = subst (fun s => map h (a s)) (map h f) := MvPowerSeries.map_subst (hasSubst_of_constantCoeff_eq_zero ha) f

lemma constantCoeff_map_eq_zero {S : Type u} [CommRing S] {σ : Type} {f : MvPowerSeries σ R} (h : R →+* S)
    (hf : constantCoeff f = 0) : constantCoeff (map h f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf, map_zero]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_map {Q : Type u} [NormedField Q] {σ : Type} {i : P →+* Q} (hi : IsIsometric i)
    {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (map i f) := fun I => by
  rw [coeff_map, hi]; exact hf I

lemma coeffNormLeOne_subst_of_constantCoeff_eq_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, CoeffNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (subst a f) :=
  coeffNormLeOne_subst ha0 ha hf

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
