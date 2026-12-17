import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.RingHomExtensionToProductChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

namespace WeightDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension

variable {kb Kb KY : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field KY] [Algebra kb KY]
  (ib : Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY) (Rb : Subalgebra kb Kb) {j : ℕ}
  (Gb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading kb Kb j) (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j) (wβ : Fin N1 → Fin j → ℤ)

def HasWeight (w : Fin j → ℤ) (P : MvPolynomial (Fin N1) Rb) : Prop :=
  ∀ d ∈ P.support, ∃ w', ((P.coeff d : Rb) : Kb) ∈ Gb.pc w' ∧ w' + ∑ b, d b • wβ b = w

theorem isWeighted_iff (w : Fin j → ℤ) (P : MvPolynomial (Fin N1) Rb) :
    HasWeight Rb Gb wβ w P ↔ ∀ d, ((P.coeff d : Rb) : Kb) ∈ Gb.pc (w - ∑ b, d b • wβ b) := by
  constructor
  · intro h d
    by_cases hd : P.coeff d = 0
    · rw [hd]; exact (Gb.pc _).zero_mem
    · obtain ⟨w', hw', hs⟩ := h d (MvPolynomial.mem_support_iff.2 hd)
      rw [← hs, add_sub_cancel_right]; exact hw'
  · intro h d _
    exact ⟨_, h d, sub_add_cancel _ _⟩

theorem isWeighted_add {w : Fin j → ℤ} {P Q : MvPolynomial (Fin N1) Rb} (hP : HasWeight Rb Gb wβ w P) (hQ : HasWeight Rb Gb wβ w Q) :
    HasWeight Rb Gb wβ w (P + Q) := by
  rw [isWeighted_iff] at *
  intro d
  rw [MvPolynomial.coeff_add_apply, Subalgebra.coe_add]
  exact (Gb.pc _).add_mem (hP d) (hQ d)

theorem isWeighted_zero (w : Fin j → ℤ) : HasWeight Rb Gb wβ w (0 : MvPolynomial (Fin N1) Rb) := by
  intro d hd; simp at hd

variable {G} in
theorem pow_mem_piece {x : KY} {w : Fin j → ℤ} (hx : x ∈ G.pc w) (n : ℕ) : x ^ n ∈ G.pc (n • w) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem prod_generator_pow_mem_piece (hβ : ∀ b, β b ∈ G.pc (wβ b)) (d : Fin N1 →₀ ℕ) :
    (∏ b, β b ^ d b) ∈ G.pc (∑ b, d b • wβ b) := by
  classical
  have key : ∀ s : Finset (Fin N1), (∏ b ∈ s, β b ^ d b) ∈ G.pc (∑ b ∈ s, d b • wβ b) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using G.one
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (pow_mem_piece (hβ a) _) ih
  exact key _

theorem aeval_monomial_eq (d : Fin N1 →₀ ℕ) (c : Rb) :
    coeffMapEval ib β Rb (MvPolynomial.monomial d c) = ib (c : Kb) * ∏ b, β b ^ d b := by
  rw [coeffMapEval, RingHom.comp_apply, MvPolynomial.map_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem aeval_monomial_mem_piece (hι : ∀ w f, f ∈ Gb.pc w → ib f ∈ G.pc w) (hβ : ∀ b, β b ∈ G.pc (wβ b))
    (d : Fin N1 →₀ ℕ) (c : Rb) {w' : Fin j → ℤ} (hc : (c : Kb) ∈ Gb.pc w') :
    coeffMapEval ib β Rb (MvPolynomial.monomial d c) ∈ G.pc (w' + ∑ b, d b • wβ b) := by
  rw [aeval_monomial_eq]
  exact G.mul _ _ _ _ (hι _ _ hc) (prod_generator_pow_mem_piece β G wβ hβ d)

theorem aeval_mem_piece_of_isWeighted (hι : ∀ w f, f ∈ Gb.pc w → ib f ∈ G.pc w) (hβ : ∀ b, β b ∈ G.pc (wβ b))
    {w : Fin j → ℤ} {P : MvPolynomial (Fin N1) Rb} (hP : HasWeight Rb Gb wβ w P) : coeffMapEval ib β Rb P ∈ G.pc w := by
  classical
  have e := MvPolynomial.as_sum P
  rw [e, map_sum]
  refine Submodule.sum_mem _ (fun d hd => ?_)
  obtain ⟨w', hw', hs⟩ := hP d hd
  rw [← hs]
  exact aeval_monomial_mem_piece ib β Rb Gb G wβ hι hβ d _ hw'

end WeightDecomposition

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
