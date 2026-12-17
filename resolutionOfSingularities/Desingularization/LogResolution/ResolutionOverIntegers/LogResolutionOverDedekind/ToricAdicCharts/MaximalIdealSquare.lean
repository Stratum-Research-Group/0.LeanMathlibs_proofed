import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.FlatLocalBoundaryMapExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryKrullDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace LogCoordinates
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {p : ℕ} {A : Subalgebra Λ K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} (T : ToricAdicChart p A Q e α β) (P : Ideal A) [P.IsPrime]
  (z : Ideal T.S) [z.IsPrime]

theorem exists_sub_mem_maximalIdeal_sq (hBoundaryPrime : IsBoundaryPrime T.T z) [IsLocalRing (LocalizationQuotient z T.T.boundaryEquation)] (φ : localizationAt A P →+* LocalizationQuotient z T.T.boundaryEquation) [IsLocalHom φ]
    (hcomp : ∀ (a : A) (ha : (a : K) ∈ localizationAt A P) (s : T.S), T.O.ι a = Ideal.Quotient.mk _ s →
      φ ⟨a, ha⟩ = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s))
    (o : LocalizationQuotient z T.T.boundaryEquation) : ∃ x : localizationAt A P, φ x - o ∈ maximalIdeal (LocalizationQuotient z T.T.boundaryEquation) ^ 2 := by
  have hFFz : T.T.boundaryEquation ∈ z := by
    have h1 : T.T.boundaryEquation = (p : T.S) - T.T.uniformizerCharacter * T.T.g := rfl
    rw [h1]
    exact z.sub_mem hBoundaryPrime.pz (z.mul_mem_right _ hBoundaryPrime.αz)
  set c : LocalizationQuotient z T.T.boundaryEquation := Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) T.T.uniformizerCharacter) with hc
  have hcm : c ∈ maximalIdeal (LocalizationQuotient z T.T.boundaryEquation) := by
    rw [mem_maximalIdeal, mem_nonunits_iff, hc, MonomialIdealExpansion.isUnit_mk_algebraMap_iff_notMem hFFz, not_not]
    exact hBoundaryPrime.αz
  have hS : ∀ s : T.S, ∃ x : localizationAt A P, ∃ w : LocalizationQuotient z T.T.boundaryEquation,
      φ x = Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s) - c ^ 2 * w := by
    intro s
    obtain ⟨a, w, hw⟩ := (T.O.modπ 2).1 s
    refine ⟨⟨a, le_localizationAt A P a.2⟩, Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) w), ?_⟩
    rw [hcomp a (le_localizationAt A P a.2) (s - T.T.uniformizerCharacter ^ 2 * w) (by rw [map_sub, ← hw, sub_sub_cancel]), hc]
    simp only [map_sub, map_mul, map_pow]
  obtain ⟨o', rfl⟩ := Ideal.Quotient.mk_surjective o
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective z.primeCompl o'
  have hst' : IsLocalization.mk' (LocalizationAt z) s t = o' := hst
  subst hst'
  obtain ⟨xs, ws, hs⟩ := hS s
  obtain ⟨xt, wt, ht⟩ := hS t
  have htu : IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.boundaryEquation})
      (algebraMap T.S (LocalizationAt z) (t : T.S))) :=
    (MonomialIdealExpansion.isUnit_mk_algebraMap_iff_notMem hFFz (t : T.S)).2 t.2
  have hxt : IsUnit (φ xt) := by
    by_contra hn
    have h1 : φ xt ∈ maximalIdeal (LocalizationQuotient z T.T.boundaryEquation) := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)
    have h2 : φ xt + c ^ 2 * wt ∈ maximalIdeal (LocalizationQuotient z T.T.boundaryEquation) :=
      Ideal.add_mem _ h1 (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hcm 2 two_pos))
    rw [ht, sub_add_cancel] at h2
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h2)) htu
  have hxt' : IsUnit xt := (isUnit_map_iff φ xt).1 hxt
  set o := Ideal.Quotient.mk (Ideal.span {algebraMap T.S (LocalizationAt z) T.T.boundaryEquation})
    (IsLocalization.mk' (LocalizationAt z) s t) with ho
  have hot : o * Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) (t : T.S)) =
      Ideal.Quotient.mk _ (algebraMap T.S (LocalizationAt z) s) := by
    rw [ho, ← map_mul, IsLocalization.mk'_spec]
  have key : φ xs - o * φ xt = c ^ 2 * (o * wt - ws) := by
    rw [hs, ht, mul_sub, hot]
    ring
  have h1 : φ xt * φ (↑hxt'.unit⁻¹ : localizationAt A P) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have h2 : φ (xs * ↑hxt'.unit⁻¹) - o = (φ xs - o * φ xt) * φ (↑hxt'.unit⁻¹ : localizationAt A P) := by
    rw [map_mul]
    linear_combination o * h1
  refine ⟨xs * ↑hxt'.unit⁻¹, ?_⟩
  rw [h2, key, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hcm 2)

end

end LogCoordinates
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
