import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.DivisorGenerators.ChildContractionMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapChartSide
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapTauData
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.mem_span_of_idealOfSet_eq {T V R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hTV : T ≤ V) (hRT : R ≤ T)
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hG : G ⊆ R) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T G = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T G') :
    ∀ w ∈ G, w ∈ V → w ∈ Submodule.span V {w | w ∈ G' ∧ w ∈ V} := by
  intro w hw _
  have hm : (⟨w, hRT (hG hw)⟩ : T) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet T G := Ideal.subset_span hw
  rw [h] at hm
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.idealOfSet_le_span hTV _ _ hm

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.weightTwoUnit_of_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {τ : Fin r → FractionRing A} {Dset : Finset (Fin r)}
    {D : Fin r} (hD : D ∈ Dset)
    (hu : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    {V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} (hRV : R ≤ V) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D V (τ D) (2 • Pi.single D 1) :=
  ⟨(hu D hD).1, by simp, hRV (hu D hD).2.1, hRV (hu D hD).2.2.1⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.idealOfSet_eq_of_mutual_mem {U : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {S1 S2 : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}
    (h1 : ∀ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hy : y ∈ U), y ∈ S1 → (⟨y, hy⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U S2)
    (h2 : ∀ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) (hy : y ∈ U), y ∈ S2 → (⟨y, hy⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U S1) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U S1 = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U S2 :=
  le_antisymm (Ideal.span_le.2 fun x hx => h1 x.1 x.2 hx) (Ideal.span_le.2 fun x hx => h2 x.1 x.2 hx)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.OverlapTauData
