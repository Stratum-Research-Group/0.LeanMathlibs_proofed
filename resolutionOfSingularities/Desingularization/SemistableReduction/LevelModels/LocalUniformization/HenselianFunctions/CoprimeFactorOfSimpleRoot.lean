import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentation
noncomputable section
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition

section
variable {R : Type u} [CommRing R] [IsDomain R]

theorem exists_ne_zero_map_eq_C_mul (f : (FractionRing R)[X]) : ∃ (d : R) (f₀ : R[X]), d ≠ 0 ∧
    f₀.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) d) * f := by
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) f
  refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors R) f, nonZeroDivisors.ne_zero hbM, ?_⟩
  rw [hb]
  ext i
  rw [Polynomial.coeff_smul, coeff_C_mul, Algebra.smul_def]

theorem exists_mul_add_mul_eq_C_of_not_dvd [IsIntegrallyClosed R] {g u : R[X]} (hg : g.Monic) (hi : Irreducible g) (hu : ¬ g ∣ u) :
    ∃ (a b : R[X]) (η : R), η ≠ 0 ∧ a * g + b * u = C η := by
  have hinj := IsFractionRing.injective R (FractionRing R)
  have hi' : Irreducible (g.map (algebraMap R (FractionRing R))) :=
    (hg.irreducible_iff_irreducible_map_fraction_map).1 hi
  have hu' : ¬ g.map (algebraMap R (FractionRing R)) ∣ u.map (algebraMap R (FractionRing R)) :=
    fun h => hu ((map_dvd_map _ hinj hg).1 h)
  obtain ⟨a', b', hab⟩ := (hi'.coprime_iff_not_dvd).2 hu'
  obtain ⟨da, a₀, hda, ha⟩ := exists_ne_zero_map_eq_C_mul a'
  obtain ⟨db, b₀, hdb, hb⟩ := exists_ne_zero_map_eq_C_mul b'
  refine ⟨C db * a₀, C da * b₀, da * db, mul_ne_zero hda hdb, ?_⟩
  apply map_injective _ hinj
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ha, hb]
  rw [map_mul, C_mul]
  linear_combination (C (algebraMap R (FractionRing R) da) * C (algebraMap R (FractionRing R) db)) * hab
end

theorem existsCoprimeFactorOfSimpleRoot : ExistsCoprimeFactorOfSimpleRoot.{u} := by
  intro κ E _ _ n φ G hG h0 h1
  letI : Algebra κ E := (φ.comp (Polynomial.C.comp MvPolynomial.C)).toAlgebra
  obtain ⟨G₁, hm, hirr, ⟨S, hS⟩, hφ⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots.exists_monic_irreducible_factor φ hG h0
  have hφS : φ S ≠ 0 := by
    intro h
    apply h1
    rw [hS, derivative_mul, map_add, map_mul, map_mul, h, hφ, mul_zero, zero_mul, add_zero]
  refine ⟨G₁, S, hS, hφS, ?_, fun u hu => ?_⟩
  · exact exists_mul_add_mul_eq_C_of_not_dvd hm hirr fun ⟨c, hc⟩ => hφS (by rw [hc, map_mul, hφ, zero_mul])
  · exact exists_mul_add_mul_eq_C_of_not_dvd hm hirr fun ⟨c, hc⟩ => hu ⟨c, by rw [hS, hc]; ring⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
