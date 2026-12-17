import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TruncatedRatioSeries
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace LiftedCoordinateAction
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L}

theorem coeff_comp_C_add_C_mul_X {R : Type*} [CommRing R] (q : Polynomial R) (a b : R) (m : ℕ) :
    (q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff m = (Polynomial.taylor a q).coeff m * b ^ m := by
  have e : q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) = (Polynomial.taylor a q).comp (Polynomial.C b * Polynomial.X) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_comm]
  rw [e, Polynomial.comp_C_mul_X_coeff]

variable [CompleteSpace Ω]

def HasHenselianPresentation (H : RadiusHypotheses A z') (f : L) : Prop :=
  ∃ c : (restrictValuation (normValuation Ω) L).integer, restrictValuation (normValuation Ω) L (c : L) = 1 ∧
    ∃ g : (MvPolynomial (Fin 1) (restrictValuation (normValuation Ω) L).integer →+* Ω) → Ω,
      IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer 1) g (MvPolynomial.C c) ∧
      ∀ P s, IsIsometricPoint (restrictValuation (normValuation Ω) L) P → (∀ i, ‖s i‖ ≤ 1) →
        axisAction H P s f = P f * g (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s)

theorem eval₂_liftedPolynomial (H : RadiusHypotheses A z') (G : Polynomial L)
    (p : ℕ → MvPolynomial (Fin A.D) (groundValuationRing k (normValuation Ω))) (hp : ∀ n, G.coeff n = MvPolynomial.aeval A.tt (p n))
    {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) (y : Ω) :
    (liftedPolynomial H G.natDegree p).eval₂ (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s) y =
      (G.map (axisAction H P s).toRingHom).eval y := by
  rw [← liftedPolynomial_map_evalPoint H G p hp hP hs, Polynomial.eval_map]

theorem eval_map_axisAction (H : RadiusHypotheses A z') (G : Polynomial L) (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) (y : L) :
    (G.map (axisAction H P s).toRingHom).eval (axisAction H P s y) = axisAction H P s (G.eval y) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply _ y

end LiftedCoordinateAction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
