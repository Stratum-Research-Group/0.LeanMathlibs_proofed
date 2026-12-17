import Desingularization.SemistableReduction.DerivationLifting.UniversalArtinSchreierOfReduction
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ) [hp : Fact p.Prime] [CharP P p]

theorem isUniversalArtinSchreierSolution_X_of_eq {π : P} {H y : PowerSeries P} (hπ : π ≠ 0) (hy : CoeffsNormLeOne y)
    (hyEq : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = H) : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsUniversalArtinSchreierSolution p π H PowerSeries.X y := by
  refine ⟨PowerSeries.constantCoeff_X, ?_, ⟨1, by simp⟩, by simp, hy, by rw [PowerSeries.X_subst, hyEq], ?_⟩
  · rw [coeffsNormLeOne_powerSeries_iff]; intro n; rw [PowerSeries.coeff_X]; split_ifs <;> simp
  intro Q _ _ i hi σ _ x f hx hx0 hf hf0 hxeq
  haveI : CharP Q p := charP_of_injective_ringHom i.injective p
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf0
  refine ⟨f, hf, hf0, by rw [PowerSeries.map_X, PowerSeries.subst_X hsf], ?_⟩
  have hc : i π ^ (p - 1) ≠ 0 := pow_ne_zero _ ((map_ne_zero i).2 hπ)
  refine eq_of_artinSchreier_eq_of_constantCoeff_eq p hc ?_ ?_
  · rw [hxeq, ← hyEq, map_sub, map_mul, PowerSeries.map_C, map_pow (PowerSeries.map i), PowerSeries.subst_sub hsf,
      PowerSeries.subst_pow hsf, subst_C_mul hf0, map_pow i]
  · rw [hx0, constantCoeff_subst hf0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]

end

section
variable {P : Type u} [CommRing P]

theorem coeff_one_subst {A B : PowerSeries P} (hA : PowerSeries.constantCoeff A = 0)
    (hB : PowerSeries.constantCoeff B = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst A B) = PowerSeries.coeff 1 A * PowerSeries.coeff 1 B := by
  have hA' : MvPowerSeries.constantCoeff A = 0 := hA
  have hs : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero hA'
  obtain ⟨B₁, rfl⟩ := PowerSeries.X_dvd_iff.2 hB
  obtain ⟨A₁, hA₁⟩ := PowerSeries.X_dvd_iff.2 hA
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  have h1 : PowerSeries.constantCoeff (PowerSeries.subst A B₁) = PowerSeries.constantCoeff B₁ := constantCoeff_subst hA' B₁
  have c1 : ∀ F : PowerSeries P, PowerSeries.coeff 1 (PowerSeries.X * F) = PowerSeries.constantCoeff F := fun F => by
    rw [show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hA1 : PowerSeries.coeff 1 A = PowerSeries.constantCoeff A₁ := by rw [hA₁, c1]
  have e1 : A * PowerSeries.subst A B₁ = PowerSeries.X * (A₁ * PowerSeries.subst A B₁) := by
    nth_rewrite 1 [hA₁]; ring
  rw [e1, c1, c1, map_mul, h1, hA1]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.UniversalArtinSchreier
