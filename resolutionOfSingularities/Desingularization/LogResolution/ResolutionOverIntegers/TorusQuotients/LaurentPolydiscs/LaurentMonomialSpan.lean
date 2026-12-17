import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTerms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

theorem laurentMonomial_single {K' : Type u} [Field K'] {l : ℕ} (v : Fin l → K') (i : Fin l) :
    laurentMonomial v (Finsupp.single i 1) = v i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj]) (by simp)]
  simp

theorem prod_zpow_single {F : Type u} [CommRing F] {l : ℕ} (γ : Fin l → Fˣ) (i : Fin l) :
    ((∏ j, γ j ^ (Finsupp.single i (1 : ℤ)) j : Fˣ) : F) = γ i := by
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, Ne.symm hj]) (by simp)]
  simp

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']

theorem mem_and_le_of_mem_spanIn {w : LocalSeminorm k K'} {R : Subalgebra k K'} (hc : w.IsCentredAt R) {S : Set K'} (hSR : S ⊆ R) {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ s ∈ S, w.v s ≤ M) {x : K'} (hx : x ∈ spanIn R S) : x ∈ R ∧ w.v x ≤ M := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hSR hx, hS x hx⟩
  | zero => exact ⟨zero_mem _, by rw [(w.supp 0 (hc.1 (zero_mem _))).2 (fun hU => hU.2.1 rfl)]; exact hM⟩
  | add x y _ _ hx hy =>
    exact ⟨add_mem hx.1 hy.1, (w.add x (hc.1 hx.1) y (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul r x _ hx =>
    refine ⟨mul_mem r.2 hx.1, ?_⟩
    show w.v ((r : K') * x) ≤ M
    rw [w.mul _ (hc.1 r.2) _ (hc.1 hx.1)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ r.2).1).trans hx.2
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
