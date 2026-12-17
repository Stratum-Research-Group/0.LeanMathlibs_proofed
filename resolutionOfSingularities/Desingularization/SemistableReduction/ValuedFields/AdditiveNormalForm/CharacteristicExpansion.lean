import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CharacterConstantCoeff
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem characteristicExpansion_exists : characterExtension.{u} := by
  intro κ _ m n T J mo hmo hn hJ hWd
  classical
  obtain ⟨r, G, π, h, hs⟩ := exists_echelonBasis (mo := mo) J hJ
  obtain ⟨s1, hs1⟩ := eq_of_isWound h hs T hn hWd
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun s => weight G π (MvPolynomial (Fin n) κ) T.S s ≠ 0)
    (fun s => mo.toSyn (π s)) ⟨s1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
  have hWS0 : weight G π (MvPolynomial (Fin n) κ) T.S s0 ≠ 0 := (Finset.mem_filter.1 hs0).2
  have hlow' : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R) (s : Fin r),
      mo.toSyn (π s) < mo.toSyn (π s0) → weight G π R (T.S.map (aeval x)) s = 0 := by
    intro R _ _ x s hs'
    have h0 : weight G π (MvPolynomial (Fin n) κ) T.S s = 0 := by
      by_contra hc
      exact absurd (hmin s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) (not_le.2 hs')
    rw [apply_natCast, h0, map_zero]
  refine ⟨coefficient G π s0 (mo.degree (weight G π (MvPolynomial (Fin n) κ) T.S s0)), ?_, ?_, ?_, ?_⟩
  · intro R _ _ g hg g' hg'
    obtain ⟨x, rfl⟩ := hg
    obtain ⟨x', rfl⟩ := hg'
    rw [eval_generator, eval_generator, eval_generator]
    refine apply_add hmo h (sequence_isUnit T x) (sequence_isUnit T x') (hlow' R x') ?_
    rw [apply_natCast]
    exact filtrationLe_map _ (mem_filtrationLe.2 fun α hα => mo.le_degree hα)
  · rw [eval_generator]
    exact mo.coeff_degree_ne_zero_iff.2 hWS0
  · intro R _ _ g hg hst
    obtain ⟨x, rfl⟩ := hg
    rw [eval_generator, (mem_stabilizer_iff h hs (sequence_isUnit T x)).1 hst s0, MvPolynomial.coeff_zero_apply]
  · intro R _ _ O hO g hg hI
    obtain ⟨x, rfl⟩ := hg
    rw [eval_generator]
    exact apply_intCast hmo h hs O hO (sequence_isUnit T x) (hlow' R x) hI _

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
