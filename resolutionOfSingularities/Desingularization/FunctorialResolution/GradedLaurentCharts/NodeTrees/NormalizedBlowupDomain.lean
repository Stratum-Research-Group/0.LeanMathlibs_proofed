import Desingularization.FunctorialResolution.BlowupChartFiniteness.IntegrallyClosedSubalgebras
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NodeInvariantFacts
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NormalizedBlowupDomain
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_le {A : Type u} [CommRing A] {K : Type u} [CommRing K] [Algebra A K] {S S' : Subalgebra A K}
    (h : S ≤ S') {X : Set K} {x : K} (hx : x ∈ Submodule.span S X) : x ∈ Submodule.span S' X := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨a, h a.2⟩ : S') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_normalizedBlowup_of_mem {X G : Set (FractionRing A)} {g x : FractionRing A} (hx : x ∈ X) : x ∈ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra X G g := by
  unfold _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra _root_.Desingularization.FunctorialResolution.integralClosureSubalgebra
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G))
    (x := ⟨x, Algebra.subset_adjoin (Or.inl hx)⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.integrallyClosedPrincipal_normalizedBlowup (𝔞 : Ideal A) (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A)
    (hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 C) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞 (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g) := by
  have hle : C ≤ _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g := fun _ hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_normalizedBlowup_of_mem hx
  refine ⟨_root_.Desingularization.FunctorialResolution.BlowupChartFiniteness.isIntegrallyClosed_of_closed (R := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g)
    (fun z hz => _root_.Desingularization.FunctorialResolution.ValuativeIdealOverlaps.blowupChart_integrallyClosed (A := A) (C : Set (FractionRing A)) G g z hz), ?_⟩
  refine hC.2.elim fun t ht => ⟨t, hle ht.1, ht.2.1, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span C {t} := by
      rw [← ht.2.2]
      exact Submodule.subset_span hx
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_le hle hx'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have htm : t ∈ Submodule.span C (algebraMap A (FractionRing A) '' (𝔞 : Set A)) := by
      rw [ht.2.2]
      exact Submodule.mem_span_singleton_self t
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.mem_span_of_le hle htm

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeTrees.NormalizedBlowupDomain
