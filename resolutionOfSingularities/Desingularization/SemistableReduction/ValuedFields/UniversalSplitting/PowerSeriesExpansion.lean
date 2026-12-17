import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.BoundedCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredEvaluation
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P]

def extensionUnit : Unit ≃ Fin 1 := finOneEquiv.symm

noncomputable def toInitialData : PowerSeries P ≃ₐ[P] GlobalFrames.series 1 P := MvPowerSeries.renameEquiv P extensionUnit

theorem single_fin_one (J : Fin 1 →₀ ℕ) : J = Finsupp.single 0 (J 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

theorem single_isUnit (J : Unit →₀ ℕ) : J = Finsupp.single () (J ()) := by
  ext; simp

theorem coeff_toPowerSeries (f : PowerSeries P) (J : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff J (toInitialData f) = PowerSeries.coeff (J 0) f := by
  obtain ⟨n, rfl⟩ : ∃ n, J = Finsupp.single 0 n := ⟨J 0, single_fin_one J⟩
  have h1 : (Finsupp.single 0 n : Fin 1 →₀ ℕ) =
      Finsupp.embDomain extensionUnit.toEmbedding (Finsupp.single () n) := by
    rw [Finsupp.embDomain_single]; rfl
  rw [Finsupp.single_eq_same, h1]
  exact MvPowerSeries.coeff_embDomain_rename extensionUnit.toEmbedding f _

theorem toPowerSeries_C (a : P) : toInitialData (PowerSeries.C a) = MvPowerSeries.C a := by
  ext J; rw [coeff_toPowerSeries, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  rw [single_fin_one J]; simp

theorem toPowerSeries_X : toInitialData (PowerSeries.X : PowerSeries P) = MvPowerSeries.X 0 := by
  ext J; rw [coeff_toPowerSeries, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  rw [single_fin_one J]; simp

theorem hasBoundedCoeffs_toPowerSeries_iff (f : PowerSeries P) : IsBounded (toInitialData f) ↔ IsBounded f := by
  constructor
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    have := hC (Finsupp.single 0 (I ()))
    rw [coeff_toPowerSeries, Finsupp.single_eq_same] at this
    rwa [single_isUnit I]
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    rw [coeff_toPowerSeries]; exact hC _

theorem isIntegral_toPowerSeries_iff (f : PowerSeries P) : GlobalFrames.IsIntegral (toInitialData f) ↔ IntegralityCondition f := by
  constructor
  · intro h I
    have := h (Finsupp.single 0 (I ()))
    rw [coeff_toPowerSeries, Finsupp.single_eq_same] at this
    rwa [single_isUnit I]
  · intro h I; rw [coeff_toPowerSeries]; exact h _

noncomputable def precisionEquiv : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun n := Finsupp.single 0 n
  invFun d := d 0
  left_inv n := by simp
  right_inv d := (single_fin_one d).symm

theorem toPowerSeries_subst {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries P) :
    toInitialData (PowerSeries.subst a f) = MvPowerSeries.subst (fun _ : Fin 1 => toInitialData a) (toInitialData f) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have ha' : MvPowerSeries.constantCoeff (toInitialData a) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries]; simpa using ha
  have hs' : MvPowerSeries.HasSubst (fun _ : Fin 1 => toInitialData a) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => ha'
  ext J
  rw [coeff_toPowerSeries, PowerSeries.coeff_subst' hs, MvPowerSeries.coeff_subst hs',
    ← finsum_comp_equiv precisionEquiv]
  refine finsum_congr fun n => ?_
  simp only [precisionEquiv, Equiv.coe_fn_mk, smul_eq_mul]
  rw [coeff_toPowerSeries, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp), ← map_pow, coeff_toPowerSeries]

end

section
variable {P : Type u} [NormedField P]

theorem coeff_X_add_C_pow (c : P) (n m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.X + PowerSeries.C c) ^ n) = c ^ (n - m) * (n.choose m : P) := by
  have : ((PowerSeries.X + PowerSeries.C c) ^ n : PowerSeries P) =
      (((Polynomial.X + Polynomial.C c) ^ n : Polynomial P) : PowerSeries P) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

theorem toPowerSeries_recenter (c : P) (f : PowerSeries P) :
    toInitialData (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter c f) = GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ => c) (toInitialData f) := by
  ext J
  rw [coeff_toPowerSeries, coeff_comp, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter, PowerSeries.coeff_mk, ← precisionEquiv.tsum_eq]
  set m := J 0
  have hJ : J = Finsupp.single 0 m := single_fin_one J
  have hterm : ∀ n, MvPowerSeries.coeff (precisionEquiv n) (toInitialData f) *
      MvPowerSeries.coeff J (monomialSet (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter fun _ => c) (precisionEquiv n))
      = PowerSeries.coeff n f * (c ^ (n - m) * (n.choose m : P)) := by
    intro n
    simp only [precisionEquiv, Equiv.coe_fn_mk, monomialSet]
    rw [coeff_toPowerSeries, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp)]
    have h2 : (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (fun _ : Fin 1 => c) 0) ^ n = toInitialData ((PowerSeries.X + PowerSeries.C c) ^ n) := by
      rw [map_pow, map_add, toPowerSeries_X, toPowerSeries_C, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, add_comm]
    rw [h2, coeff_toPowerSeries, coeff_X_add_C_pow]
  simp_rw [hterm]
  have hinj : Function.Injective fun l : ℕ => l + m := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun n => PowerSeries.coeff n f * (c ^ (n - m) * (n.choose m : P)))]
  · refine tsum_congr fun l => ?_
    rw [Nat.add_sub_cancel]
    ring
  · intro n hn
    by_contra hr
    apply hn
    have hlt : n < m := by
      by_contra hge; exact hr ⟨n - m, by simp only; omega⟩
    simp [Nat.choose_eq_zero_of_lt hlt]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArtinSchreierReduction
