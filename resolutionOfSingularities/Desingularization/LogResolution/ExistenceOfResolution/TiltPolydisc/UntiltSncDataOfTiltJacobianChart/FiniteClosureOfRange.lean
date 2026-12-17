import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteClosureOfRange
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_finset_closure_range {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    {B LL : Type u} [CommRing B] [Field LL] [Algebra B LL] [IsFractionRing B LL] (ψ : S' →+* B) (ιK : K →+* LL)
    (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
    (R : Subalgebra Λ K) (hDR : D.R ≤ R) (φ : R →+* B) (hφ : ∀ x : R, algebraMap B LL (φ x) = ιK x)
    (algΛ' : Λ →+* S') (hft : algΛ'.FiniteType) (hΦΛ : L.Φ.comp D.algΛ = algΛ') :
    ∃ G : Finset S', ∀ y : S', ψ y ∈ Subring.closure (Set.range φ ∪ ψ '' G) := by
  letI := algΛ'.toAlgebra
  obtain ⟨G, hG⟩ := (hft : Algebra.FiniteType Λ S').out
  refine ⟨G, fun y => ?_⟩
  have hy : y ∈ Algebra.adjoin Λ (G : Set S') := by
    rw [hG]
    exact Algebra.mem_top
  have hΛ : ∀ a : Λ, ψ (algΛ' a) ∈ Subring.closure (Set.range φ ∪ ψ '' G) := by
    intro a
    refine Subring.subset_closure (Or.inl ⟨⟨algebraMap Λ K a, hDR (algebraMap Λ D.R a).2⟩, ?_⟩)
    apply IsFractionRing.injective B LL
    rw [hφ, ← hΦΛ, RingHom.comp_apply]
    have h := hιK (algebraMap Λ D.R a) (D.algΛ a) (D.ιΛ a)
    rw [← h]
    rfl
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun a => hΛ a) (fun x w _ _ hx hw => ?_)
    (fun x w _ _ hx hw => ?_) hy
  · exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  · rw [map_add]
    exact Subring.add_mem _ hx hw
  · rw [map_mul]
    exact Subring.mul_mem _ hx hw

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.FiniteClosureOfRange
