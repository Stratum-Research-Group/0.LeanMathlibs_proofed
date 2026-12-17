import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FlatLocalBoundaryMapExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

namespace UnitMonomialDivisibility

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {r : ℕ}

theorem exists_eq_unit_mul_unitMonomial_of_dvd_pow (R : Subalgebra Λ K) (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ}
    (hα : α ∈ Q)
    (hC : ∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q)
    (hD : ∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) :
    ∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) →
      ∃ q ∈ Q, (∃ (n : ℕ) (f : Fin r → ℤ), f ∈ Q ∧ IsUnitIn R (unitMonomial e f) ∧ n • α + f - q ∈ Q) ∧
        ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q := by
  rintro m hm hm0 ⟨n, hn⟩
  obtain ⟨q, hq, u, hu, hmu⟩ := hC m hm hm0 ⟨n, hn⟩
  have hnα : n • α ∈ Q := AddSubmonoid.nsmul_mem _ hα n
  let E : Set (Fin r → ℤ) := {x | ∃ c ∈ Q, x = q + c}
  have hE : IsMonoidIdeal Q E := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩; exact Q.add_mem hq hc
    · rintro _ ⟨c, hc, rfl⟩ b hb; exact ⟨c + b, Q.add_mem hc hb, by abel⟩
  have hcoef : u * (unitMonomial e (n • α) / m) ∈ R := R.mul_mem hu.1 hn
  have heq : unitMonomial e (n • α) = u * (unitMonomial e (n • α) / m) * unitMonomial e q := by
    rw [mul_comm u, mul_assoc, ← hmu, div_mul_cancel₀ _ hm0]
  have hmem : unitMonomial e (n • α) ∈ monomialSpanOfSet R e E := by
    rw [heq]
    exact Submodule.smul_mem _ (⟨_, hcoef⟩ : R)
      (Submodule.subset_span ⟨q, ⟨0, Q.zero_mem, (add_zero q).symm⟩, rfl⟩)
  obtain ⟨b, hb, hbu, c, hc, hbc⟩ := (hD E hE _ hnα).1 hmem
  refine ⟨q, hq, ⟨n, b, hb, hbu, ?_⟩, u, hu, hmu⟩
  rw [hbc, add_sub_cancel_left]; exact hc

end UnitMonomialDivisibility

theorem chartMonomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ChartMonomialProperties Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ A r Q e α β _hpu T R hR hN
  have hR' := hR
  obtain ⟨P, hP, rfl⟩ := hR'
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  obtain ⟨z, hz, hBoundaryPrime, φ, hloc, hflat, hcomp⟩ := existsFlatLocalBoundaryMap Λ p κ red ee m₀ sb t ph hB K A Q e α β T _ hR hN
  letI := algebraMonoidAlgebra T.T.toToricFPair
  have H := boundaryPrimeFlatToricHypotheses.{u} p Q T.S T.T z ⟨hBoundaryPrime.1, hBoundaryPrime.2⟩
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
  have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.boundaryEquation) q := by
    intro q
    rw [hcomp ⟨unitMonomial e q, T.emem q q.2⟩ (hQR q q.2) _ (T.echi q), MonomialIdealExpansion.monomial_localizationQuotient, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.algebraMonoidAlgebra_single T.T.toToricFPair q]
  have hCα := MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_at_boundary H _ e φ hflat hQR hchi T.αmem
  have hD := MonomialIdealExpansion.unitMonomial_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi
  exact ⟨MonomialIdealExpansion.exists_reducedExpansion_at_boundary H _ e φ hflat hQR hchi, MonomialIdealExpansion.exists_valuation_at_boundary H _ e φ hflat hQR hchi,
    MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_at_boundary H _ e φ hflat hQR hchi T.βint.1, UnitMonomialDivisibility.exists_eq_unit_mul_unitMonomial_of_dvd_pow _ e T.αmem hCα hD, hD,
    MonomialIdealExpansion.monomialSpanOfSet_inter_and_colon_at_boundary H _ e φ hflat hQR hchi, MonomialIdealExpansion.sum_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
