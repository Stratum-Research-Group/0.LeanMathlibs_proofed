import Desingularization.LogResolution.PolydiscSubstitutions.ArtinSchreierCoeffBounds
import Desingularization.CompleteValuedFields.TranslateSubst
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P]

def unitEquivFinOne : Unit ≃ Fin 1 := finOneEquiv.symm

noncomputable def powerSeriesAlgEquivMvFinOne : PowerSeries P ≃ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries 1 P := MvPowerSeries.renameEquiv P unitEquivFinOne

theorem finsupp_fin_one_eq_single (J : Fin 1 →₀ ℕ) : J = Finsupp.single 0 (J 0) :=
  Finsupp.ext fun i => by fin_cases i; simp

theorem finsupp_unit_eq_single (J : Unit →₀ ℕ) : J = Finsupp.single () (J ()) := by
  ext; simp

theorem coeff_powerSeriesAlgEquivMvFinOne (f : PowerSeries P) (J : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff J (powerSeriesAlgEquivMvFinOne f) = PowerSeries.coeff (J 0) f := by
  obtain ⟨n, rfl⟩ : ∃ n, J = Finsupp.single 0 n := ⟨J 0, finsupp_fin_one_eq_single J⟩
  have h1 : (Finsupp.single 0 n : Fin 1 →₀ ℕ) =
      Finsupp.embDomain unitEquivFinOne.toEmbedding (Finsupp.single () n) := by
    rw [Finsupp.embDomain_single]; rfl
  rw [Finsupp.single_eq_same, h1]
  exact MvPowerSeries.coeff_embDomain_rename unitEquivFinOne.toEmbedding f _

theorem powerSeriesAlgEquivMvFinOne_C (a : P) : powerSeriesAlgEquivMvFinOne (PowerSeries.C a) = MvPowerSeries.C a := by
  ext J; rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
  rw [finsupp_fin_one_eq_single J]; simp

theorem powerSeriesAlgEquivMvFinOne_X : powerSeriesAlgEquivMvFinOne (PowerSeries.X : PowerSeries P) = MvPowerSeries.X 0 := by
  ext J; rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_X, MvPowerSeries.coeff_X]
  rw [finsupp_fin_one_eq_single J]; simp

theorem hasBoundedCoeffs_powerSeriesAlgEquivMvFinOne_iff (f : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (powerSeriesAlgEquivMvFinOne f) ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  constructor
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    have := hC (Finsupp.single 0 (I ()))
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same] at this
    rwa [finsupp_unit_eq_single I]
  · rintro ⟨C, hC⟩; refine ⟨C, fun I => ?_⟩
    rw [coeff_powerSeriesAlgEquivMvFinOne]; exact hC _

theorem hasIntegralCoeffs_powerSeriesAlgEquivMvFinOne_iff (f : PowerSeries P) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (powerSeriesAlgEquivMvFinOne f) ↔ CoeffNormLeOne f := by
  constructor
  · intro h I
    have := h (Finsupp.single 0 (I ()))
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same] at this
    rwa [finsupp_unit_eq_single I]
  · intro h I; rw [coeff_powerSeriesAlgEquivMvFinOne]; exact h _

noncomputable def natEquivFinsuppFinOne : ℕ ≃ (Fin 1 →₀ ℕ) where
  toFun n := Finsupp.single 0 n
  invFun d := d 0
  left_inv n := by simp
  right_inv d := (finsupp_fin_one_eq_single d).symm

theorem powerSeriesAlgEquivMvFinOne_subst {a : PowerSeries P} (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries P) :
    powerSeriesAlgEquivMvFinOne (PowerSeries.subst a f) = MvPowerSeries.subst (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne a) (powerSeriesAlgEquivMvFinOne f) := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have ha' : MvPowerSeries.constantCoeff (powerSeriesAlgEquivMvFinOne a) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powerSeriesAlgEquivMvFinOne]; simpa using ha
  have hs' : MvPowerSeries.HasSubst (fun _ : Fin 1 => powerSeriesAlgEquivMvFinOne a) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => ha'
  ext J
  rw [coeff_powerSeriesAlgEquivMvFinOne, PowerSeries.coeff_subst' hs, MvPowerSeries.coeff_subst hs',
    ← finsum_comp_equiv natEquivFinsuppFinOne]
  refine finsum_congr fun n => ?_
  simp only [natEquivFinsuppFinOne, Equiv.coe_fn_mk, smul_eq_mul]
  rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp), ← map_pow, coeff_powerSeriesAlgEquivMvFinOne]

end

section
variable {P : Type u} [NormedField P]

theorem coeff_X_add_C_pow (c : P) (n m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.X + PowerSeries.C c) ^ n) = c ^ (n - m) * (n.choose m : P) := by
  have : ((PowerSeries.X + PowerSeries.C c) ^ n : PowerSeries P) =
      (((Polynomial.X + Polynomial.C c) ^ n : Polynomial P) : PowerSeries P) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]

theorem powerSeriesAlgEquivMvFinOne_taylorShift (c : P) (f : PowerSeries P) :
    powerSeriesAlgEquivMvFinOne (taylorShift c f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (powerSeriesAlgEquivMvFinOne f) := by
  ext J
  rw [coeff_powerSeriesAlgEquivMvFinOne, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, taylorShift, PowerSeries.coeff_mk, ← natEquivFinsuppFinOne.tsum_eq]
  set m := J 0
  have hJ : J = Finsupp.single 0 m := finsupp_fin_one_eq_single J
  have hterm : ∀ n, MvPowerSeries.coeff (natEquivFinsuppFinOne n) (powerSeriesAlgEquivMvFinOne f) *
      MvPowerSeries.coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst fun _ => c) (natEquivFinsuppFinOne n))
      = PowerSeries.coeff n f * (c ^ (n - m) * (n.choose m : P)) := by
    intro n
    simp only [natEquivFinsuppFinOne, Equiv.coe_fn_mk, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
    rw [coeff_powerSeriesAlgEquivMvFinOne, Finsupp.single_eq_same, Finsupp.prod_single_index (by simp)]
    have h2 : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (fun _ : Fin 1 => c) 0) ^ n = powerSeriesAlgEquivMvFinOne ((PowerSeries.X + PowerSeries.C c) ^ n) := by
      rw [map_pow, map_add, powerSeriesAlgEquivMvFinOne_X, powerSeriesAlgEquivMvFinOne_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, add_comm]
    rw [h2, coeff_powerSeriesAlgEquivMvFinOne, coeff_X_add_C_pow]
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

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierUniversal
