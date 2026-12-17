import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.QuotientByParameter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
open IsLocalRing
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

def primeAndParameters (p : ℕ) {Λ : Type u} [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Fin (m + 1) → Λ := Fin.cons (p : Λ) t

theorem primeAndParameters_image_univ (p : ℕ) {Λ : Type u} [CommRing Λ] {m : ℕ} (t : Fin m → Λ) :
    primeAndParameters p t '' (Finset.univ : Finset (Fin (m + 1))) = insert (p : Λ) (Set.range t) := by
  rw [Finset.coe_univ, Set.image_univ, primeAndParameters, Fin.range_cons]

theorem isRegularLocalRing_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) : IsRegularLocalRing Λ := by
  have : IsNoetherianRing Λ := hB.noeth
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le (R := Λ) ?_
  rw [hB.dim, hB.maxl, ← primeAndParameters_image_univ]
  have hle : (Ideal.span (primeAndParameters p t '' (Finset.univ : Finset (Fin (m + 1))))).spanFinrank ≤ m + 1 := by
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)) ?_
    refine le_trans (Set.ncard_image_le (Finset.finite_toSet _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hle

theorem spanFinrank_maximalIdeal_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    (maximalIdeal Λ).spanFinrank = (Finset.univ : Finset (Fin (m + 1))).card := by
  have hreg := isRegularLocalRing_of_frobeniusLiftBase hB
  have h := (isRegularLocalRing_iff Λ).1 hreg
  rw [hB.dim] at h
  rw [Finset.card_univ, Fintype.card_fin]
  exact_mod_cast h

theorem mem_span_primeAndParameters_of_mul_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (S : Finset (Fin (m + 1))) {k : Fin (m + 1)} (hk : k ∉ S) (c : Λ)
    (hc : primeAndParameters p t k * c ∈ Ideal.span (primeAndParameters p t '' S)) : c ∈ Ideal.span (primeAndParameters p t '' S) := by
  have := isRegularLocalRing_of_frobeniusLiftBase hB
  have hm : maximalIdeal Λ = Ideal.span (primeAndParameters p t '' (Finset.univ : Finset (Fin (m + 1)))) := by
    rw [primeAndParameters_image_univ, hB.maxl]
  exact mem_span_of_mul_mem_of_maximalIdeal_eq_span S.card Λ (primeAndParameters p t) Finset.univ hm (spanFinrank_maximalIdeal_of_frobeniusLiftBase hB) S (Finset.subset_univ _) rfl k
    (Finset.mem_univ _) hk c hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
