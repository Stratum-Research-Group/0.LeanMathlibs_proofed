import Desingularization.SemistableReduction.StableCharts.TruncatedUnitSeries
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace HenselianPresentation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L}

theorem coeff_comp_C_add_C_mul_X {R : Type*} [CommRing R] (q : Polynomial R) (a b : R) (m : ℕ) :
    (q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X)).coeff m = (Polynomial.taylor a q).coeff m * b ^ m := by
  have e : q.comp (Polynomial.C a + Polynomial.C b * Polynomial.X) =
      (Polynomial.taylor a q).comp (Polynomial.C b * Polynomial.X) := by
    rw [Polynomial.taylor_apply, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.C_comp, add_comm]
  rw [e, Polynomial.comp_C_mul_X_coeff]

variable [CompleteSpace Ω]

def HasHenselianPresentation (H : RadiusHypotheses A z') (f : L) : Prop :=
  ∃ c : (Desingularization.restrict (normValuation Ω) L).integer, Desingularization.restrict (normValuation Ω) L (c : L) = 1 ∧
    ∃ g : (MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer →+* Ω) → Ω,
      Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1) g (MvPolynomial.C c) ∧
      ∀ P s, IsPointOverValuation (Desingularization.restrict (normValuation Ω) L) P → (∀ i, ‖s i‖ ≤ 1) →
        pointAction H P s f = P f * g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s)

theorem eval₂_liftedPolynomial_evalPoint (H : RadiusHypotheses A z') (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (G : Polynomial L)
    (p : ℕ → MvPolynomial (Fin A.D) k) (hp : ∀ n, G.coeff n = MvPolynomial.aeval A.tt (p n))
    {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1) (y : Ω) :
    (liftedPolynomial H hk G.natDegree p).eval₂ (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) y =
      (G.map (pointAction H P s).toRingHom).eval y := by
  rw [← liftedPolynomial_map_evalPoint H hk G p hp hP hs, Polynomial.eval_map]

theorem eval_map_pointAction (H : RadiusHypotheses A z') (G : Polynomial L) (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) (y : L) :
    (G.map (pointAction H P s).toRingHom).eval (pointAction H P s y) = pointAction H P s (G.eval y) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply _ y

end HenselianPresentation
end Desingularization.SemistableReduction.FormalFlows
