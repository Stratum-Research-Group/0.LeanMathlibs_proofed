import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExistsHomogeneousOutside
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem exists_isHomogeneousOutside_pow_mul {G : TorusGrading Λ K j} {A A' : Subalgebra Λ K} {P : Ideal A} {P' : Ideal A'} (hP : P.IsPrime)
    (hRR : localizationAt A P = localizationAt A' P') {s s' : K} (hs : IsHomogeneousOutside G A P s) (hs' : IsHomogeneousOutside G A' P' s')
    (hsub : A' ≤ adjoinInverse A s) : ∃ n : ℕ, IsHomogeneousOutside G A P (s ^ n * s') := by
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_adjoinInverse hs.1 hs.ne_zero (hsub hs'.1)
  refine ⟨n, hn, not_mem_of_inv_mem_localizationAt hP hn (mul_ne_zero (pow_ne_zero _ hs.ne_zero) hs'.ne_zero) ?_, ?_⟩
  · rw [mul_inv, ← inv_pow]
    exact mul_mem (pow_mem hs.inv_mem_localizationAt _) (hRR ▸ hs'.inv_mem_localizationAt)
  · obtain ⟨l, hl⟩ := hs.2.2
    obtain ⟨l', hl'⟩ := hs'.2.2
    exact ⟨n • l + l', G.mul _ _ _ _ (pow_mem_piece G hl n) hl'⟩

theorem adjoinInverse_mul_le_adjoinInverse_mul {A A' : Subalgebra Λ K} {s s' : K} (hs0 : s ≠ 0) (hs'0 : s' ≠ 0) (hs' : s' ∈ A') (n m : ℕ)
    (hA : A ≤ adjoinInverse A' s') (hu' : s' ^ m * s ∈ A') :
    adjoinInverse A (s * (s ^ n * s')) ≤ adjoinInverse A' (s' * (s' ^ m * s)) := by
  have hh0 : s' * (s' ^ m * s) ≠ 0 := mul_ne_zero hs'0 (mul_ne_zero (pow_ne_zero _ hs'0) hs0)
  have hAC : A ≤ adjoinInverse A' (s' * (s' ^ m * s)) := hA.trans (adjoinInverse_le_adjoinInverse_mul_of_mem_right hu' hh0)
  have hhi := inv_mem_adjoinInverse A' (s' * (s' ^ m * s))
  have hs'i : s'⁻¹ ∈ adjoinInverse A' (s' * (s' ^ m * s)) := by
    have e : s'⁻¹ = (s' ^ m * s) * (s' * (s' ^ m * s))⁻¹ := by field_simp
    rw [e]
    exact mul_mem (le_adjoinInverse A' _ hu') hhi
  have hsi : s⁻¹ ∈ adjoinInverse A' (s' * (s' ^ m * s)) := by
    have e : s⁻¹ = s' ^ (m + 1) * (s' * (s' ^ m * s))⁻¹ := by field_simp; ring
    rw [e]
    exact mul_mem (pow_mem (le_adjoinInverse A' _ hs') _) hhi
  refine Algebra.adjoin_le ?_
  rintro x (hx | hx)
  · exact hAC hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    have e : (s * (s ^ n * s'))⁻¹ = s⁻¹ ^ (n + 1) * s'⁻¹ := by
      rw [mul_inv, mul_inv, inv_pow, pow_succ]; ring
    rw [e]
    exact mul_mem (pow_mem hsi _) hs'i

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
universe u

theorem hasCommonHomogeneousPrincipalOpens (Λ : Type u) [CommRing Λ] : HasCommonHomogeneousPrincipalOpens Λ := by
  intro K _ _ j G X A A' R _hX _hA hA' hGA hGA' _ _ hRA hRA'
  obtain ⟨P, hP, rfl⟩ := hRA
  obtain ⟨P', hP', hRR⟩ := hRA'
  have hle : A' ≤ localizationAt A P := by rw [hRR]; exact le_localizationAt A' P'
  have hle' : A ≤ localizationAt A' P' := by rw [← hRR]; exact le_localizationAt A P
  obtain ⟨s, hs, hsA'⟩ := exists_isHomogeneousOutside_le_adjoinInverse hP hGA (A' := A') hA' hGA' hle
  obtain ⟨s', hs', hs'A⟩ := exists_isHomogeneousOutside_le_adjoinInverse hP' hGA' (A' := A) _hA hGA hle'
  obtain ⟨n, hn⟩ := exists_isHomogeneousOutside_pow_mul hP hRR hs hs' hsA'
  obtain ⟨m, hm⟩ := exists_isHomogeneousOutside_pow_mul hP' hRR.symm hs' hs hs'A
  have hh := hs.mul hP hn
  have hh' := hs'.mul hP' hm
  obtain ⟨hhA, hhP, l, hl⟩ := hh
  obtain ⟨hh'A, -, l', hl'⟩ := hh'
  refine ⟨s * (s ^ n * s'), s' * (s' ^ m * s), l, l', hhA, hh'A, hl, hl', (hs.mul hP hn).ne_zero,
    (hs'.mul hP' hm).ne_zero, le_antisymm (adjoinInverse_mul_le_adjoinInverse_mul hs.ne_zero hs'.ne_zero hs'.1 n m hs'A hm.1)
      (adjoinInverse_mul_le_adjoinInverse_mul hs'.ne_zero hs.ne_zero hs.1 m n hsA' hn.1), ?_⟩
  refine localizationAt_mem_spec_of_le hP (le_adjoinInverse A _) (Algebra.adjoin_le ?_)
  rintro x (hx | hx)
  · exact le_localizationAt A P hx
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact inv_mem_localizationAt hhP

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
