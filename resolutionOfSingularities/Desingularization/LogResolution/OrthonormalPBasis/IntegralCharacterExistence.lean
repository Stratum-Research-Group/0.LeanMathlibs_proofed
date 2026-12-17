import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalPBasis.WoundReducedSubstitution
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.TriangularSubstitution

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem existsIntegralCharacterVanishingOnStabilizer : ExistsIntegralCharacterVanishingOnStabilizer.{u} := by
  intro κ _ m n T J mo hmo hn hJ hWd
  classical
  obtain ⟨r, G, π, h, hs⟩ := exists_isReducedEchelon_span_eq (mo := mo) J hJ
  obtain ⟨s1, hs1⟩ := exists_reducedSubstitution_ne_zero_of_isWound h hs T hn hWd
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s ≠ 0)
    (fun s => mo.toSyn (π s)) ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
  have hWS0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0 ≠ 0 := (Finset.mem_filter.1 hs0).2
  have hlow' : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin r),
      mo.toSyn (π s) < mo.toSyn (π s0) → reducedSubstitution G π R (T.S.map (aeval x)) s = 0 := by
    intro R _ _ x s hs'
    have h0 : reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s = 0 := by
      by_contra hc
      exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hs')
    rw [reducedSubstitution_map, h0, map_zero]
  refine ⟨candidateCharacter G π s0 (mo.degree (reducedSubstitution G π (MvPolynomial (Fin n) κ) T.S s0)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg g' hg'
    obtain ⟨x, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := hg'
    rw [aeval_entries_candidateCharacter, aeval_entries_candidateCharacter, aeval_entries_candidateCharacter]
    refine coeff_reducedSubstitution_mul hmo h (unipotentCoordinateTower_isLowerUnitriangular T x) (unipotentCoordinateTower_isLowerUnitriangular T x') (hlow' R x') ?_
    rw [reducedSubstitution_map]
    exact map_mem_supportedLE _ (mem_supportedLE_iff.2 fun α hα => mo.le_degree hα)
  · rw [aeval_entries_candidateCharacter]
    exact mo.coeff_degree_ne_zero_iff.2 hWS0
  · intro R _ _ g hg hst
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter, (memUnitriangularStabilizer_iff_reducedSubstitution_eq_zero h hs (unipotentCoordinateTower_isLowerUnitriangular T x)).1 hst s0, MvPolynomial.coeff_zero_apply]
  · intro R _ _ O hO g hg hI
    obtain ⟨x, rfl⟩ := hg
    rw [aeval_entries_candidateCharacter]
    exact coeff_mem_subring_of_hasIntegralMonicTriangularBasis hmo h hs O hO (unipotentCoordinateTower_isLowerUnitriangular T x) (hlow' R x) hI _

end Desingularization.LogResolution.AdditivePolynomials
