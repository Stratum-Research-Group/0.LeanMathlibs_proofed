import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.AdditivePolynomials.WoundStabilizerReduction
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.TriangularEchelonReduction

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem exists_character_vanishing_on_stabilizer : ExistsCharacterVanishingOnStabilizer.{u} := by
  intro κ _ m n T J mo hmo hn hJ hWd
  classical
  obtain ⟨r, G, π, h, hs⟩ := exists_isReducedEchelon_span_eq (mo := mo) J hJ
  obtain ⟨s1, hs1⟩ := exists_reducedSubs_ne_zero_of_isWound h hs T hn hWd
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => reducedSubs G π (MvPolynomial (Fin n) κ) T.S s ≠ 0)
    (fun s => mo.toSyn (π s)) ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
  have hWS0 : reducedSubs G π (MvPolynomial (Fin n) κ) T.S s0 ≠ 0 := (Finset.mem_filter.1 hs0).2
  have hlow' : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin r),
      mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubs G π R (T.S.map (aeval x)) s = 0 := by
    intro R _ _ x s hs'
    have h0 : reducedSubs G π (MvPolynomial (Fin n) κ) T.S s = 0 := by
      by_contra hc
      exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hs')
    rw [reducedSubs_matrix_map, h0, map_zero]
  refine ⟨candidateCharacter G π s0 (mo.degree (reducedSubs G π (MvPolynomial (Fin n) κ) T.S s0)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg g' hg'
    obtain ⟨x, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := hg'
    rw [aeval_candidateCharacter, aeval_candidateCharacter, aeval_candidateCharacter]
    refine coeff_reducedSubs_mul hmo h (isUnitriangular_unipotentTower_matrix_map T x) (isUnitriangular_unipotentTower_matrix_map T x') (hlow' R x') ?_
    rw [reducedSubs_matrix_map]
    exact map_mem_supportedLE _ (mem_supportedLE_iff.2 fun α hα => mo.le_degree hα)
  · rw [aeval_candidateCharacter]
    exact mo.coeff_degree_ne_zero_iff.2 hWS0
  · intro R _ _ g hg hst
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_candidateCharacter, (stabilizesSpan_iff_reducedSubs_eq_zero h hs (isUnitriangular_unipotentTower_matrix_map T x)).1 hst s0, MvPolynomial.coeff_zero_apply]
  · intro R _ _ O hO g hg hI
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_candidateCharacter]
    exact coeff_mem_of_hasMonicTriangularBasisOver_map_linearSubst hmo h hs O hO (isUnitriangular_unipotentTower_matrix_map T x) (hlow' R x) hI _

end Desingularization.SemistableReduction.AdditivePolynomials
