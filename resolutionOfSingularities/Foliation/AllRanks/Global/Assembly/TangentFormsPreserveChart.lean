import Foliation.AllRanks.Global.Assembly.FreeTangentModuleAssembly
import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecDerivationStable

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.CodimOne.PowerSeries

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

theorem tangentFormsPreserveChartRing : TangentFormsPreserveChartRing.{u} := by
  intro R P k E _ _ _ _ _ _ K F L D hD f Bq r x H θ hθ
  obtain ⟨hR, hP, hK, -, -, hDi, -, -, hDK, hf0, hσ, -, -, -, -, -, -, hloc, -, -⟩ := H
  obtain ⟨-, hθD, hθP⟩ := (InvariantIdeals.mem_foliationLogDerivationExtensions_iff K F D {(f : E)} θ).1 hθ
  have hfs : ((f : D) : E) ∈ spanIn D {((f : D) : E)} :=
    LocalGoodness.mem_span_iff_spanIn.2 (Submodule.subset_span rfl)
  have h1 := LocalGoodness.mem_span_iff_spanIn.1 (hθP _ f.2 hfs)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
  have hu : ∃ u ∈ D, θ (f : E) = u * f := ⟨a, a.2, by rw [← ha]; rfl⟩
  have h5 := resolvedLocalRingsDerivationStable R hR P hP k E K hK D hD hDi hDK f hf0 hσ θ hθD hu
  refine derivation_preserves_of_forall_isMaximal Bq θ (fun m hm z hz => ?_)
  haveI := hm.isPrime
  exact h5 _ (hloc _ ⟨m, hm.isPrime, Local.GoodLocus.coe_localizationAt_subalgebra_eq_locSet Bq m⟩) z hz

end Foliation.AllRanks.Global.Assembly
