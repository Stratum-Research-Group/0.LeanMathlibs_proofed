import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ResidueFieldPBasisOverPthPowers
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.QuotientAwayEquiv
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open IsLocalRing

theorem mem_closure_frobenius_range_union_residue_image (p : ℕ) [Fact p.Prime] {Rb : Type u} [CommRing Rb] (P : Ideal Rb) [P.IsPrime]
    (L : Type u) [CommRing L] [Algebra Rb L] [IsLocalization.AtPrime L P] [IsLocalRing L]
    [CharP (ResidueField L) p] (ι : Type*) (H0 : Set Rb)
    (hH : ∀ y : Rb, ∃ (u : Rb) (k : ℕ) (S : Finset ι) (c : ι → Rb), u ∈ H0 ∧ u ∉ P ∧ (∀ i ∈ S, c i ∈ H0) ∧
      y * u ^ k - ∑ i ∈ S, c i ∈ P) :
    ∀ z : ResidueField L, z ∈ Subring.closure (Set.range (frobenius (ResidueField L) p) ∪
      (fun b => residue L (algebraMap Rb L b)) '' H0) := by
  classical
  set T := Subring.closure (Set.range (frobenius (ResidueField L) p) ∪
      (fun b => residue L (algebraMap Rb L b)) '' H0) with hT
  have hfr : ∀ w : ResidueField L, w ^ p ∈ T := fun w =>
    Subring.subset_closure (Or.inl ⟨w, by rw [frobenius_def]⟩)
  have hH0 : ∀ b ∈ H0, residue L (algebraMap Rb L b) ∈ T := fun b hb =>
    Subring.subset_closure (Or.inr ⟨b, hb, rfl⟩)
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm
  have hinv : ∀ w : ResidueField L, w ∈ T → w⁻¹ ∈ T := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, inv_zero]; exact T.zero_mem
    · have e : w⁻¹ = w ^ (p - 1) * (w⁻¹) ^ p := by
        calc w⁻¹ = (w * w⁻¹) ^ (p - 1) * w⁻¹ := by rw [mul_inv_cancel₀ h0, one_pow, one_mul]
          _ = w ^ (p - 1) * (w⁻¹ ^ (p - 1) * w⁻¹) := by rw [mul_pow]; ring
          _ = w ^ (p - 1) * (w⁻¹) ^ p := by rw [← pow_succ, ← hp1]
      rw [e]; exact T.mul_mem (T.pow_mem hw _) (hfr _)
  have hy : ∀ y : Rb, residue L (algebraMap Rb L y) ∈ T := by
    intro y
    obtain ⟨u, k, S, c, huH, huP, hcH, hmem⟩ := hH y
    have hu0 : residue L (algebraMap Rb L u) ≠ 0 := by
      intro h0
      have hu : IsUnit (algebraMap Rb L u) := IsLocalization.map_units L (⟨u, huP⟩ : P.primeCompl)
      exact (residue_ne_zero_iff_isUnit _).2 hu h0
    have hz : residue L (algebraMap Rb L (y * u ^ k - ∑ i ∈ S, c i)) = 0 := by
      rw [residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).2 hmem
    rw [map_sub, map_sub, sub_eq_zero, map_mul, map_mul, map_pow, map_pow, map_sum, map_sum] at hz
    have e : residue L (algebraMap Rb L y) =
        (∑ i ∈ S, residue L (algebraMap Rb L (c i))) * (residue L (algebraMap Rb L u))⁻¹ ^ k := by
      rw [← hz, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu0), mul_one]
    rw [e]
    exact T.mul_mem (T.sum_mem fun i hi => hH0 _ (hcH i hi)) (T.pow_mem (hinv _ (hH0 _ huH)) _)
  intro z
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl w
  have e : residue L (IsLocalization.mk' L y s) =
      residue L (algebraMap Rb L y) * (residue L (algebraMap Rb L s))⁻¹ := by
    have hs : residue L (algebraMap Rb L s) ≠ 0 := by
      intro h0
      exact (residue_ne_zero_iff_isUnit _).2 (IsLocalization.map_units L s) h0
    rw [eq_mul_inv_iff_mul_eq₀ hs, ← map_mul, IsLocalization.mk'_spec]
  rw [e]
  exact T.mul_mem (hy y) (hinv _ (hy s))

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
