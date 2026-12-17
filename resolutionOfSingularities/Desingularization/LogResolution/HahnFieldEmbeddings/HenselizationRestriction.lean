import Desingularization.LogResolution.HahnFieldEmbeddings.SimpleRootPresentation
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem isSmall_adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (hK : IsSmallFiniteTypeOverGround κg K) :
    IsSmall (adjoinTuple K a) := hK.2.adjoinTuple a

theorem eq_on_henselizationOver_of_eq_on (L : IntermediateField k Ω) (j j' : Ω →ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hj' : ∀ z, ‖j' z‖ = ‖z‖) (h : ∀ f ∈ L, j f = j' f) :
    ∀ x ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L, j x = j' x := by
  intro x hx
  have hc : IsClosed {y : Ω | j y = j' y} :=
    isClosed_eq (AddMonoidHomClass.isometry_of_norm j hj).continuous
      (AddMonoidHomClass.isometry_of_norm j' hj').continuous
  exact hc.closure_subset_iff.2 (fun f hf => h f hf) (RelativeHenselization.mem_closure_of_mem_henselizationOver hx)

noncomputable def integerToAmbient (L : IntermediateField k Ω) : (Desingularization.restrict (normValuation Ω) L).integer →+* Ω :=
  (L.val : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype

end Desingularization.LogResolution.AdditiveWords.GaussExtension
