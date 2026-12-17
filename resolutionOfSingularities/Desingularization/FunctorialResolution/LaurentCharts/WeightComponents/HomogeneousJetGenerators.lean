import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.KaehlerRank.PolynomialWeightSplitting
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
import Desingularization.FunctorialResolution.LaurentCharts.TorusActionOfWeights
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GenerationByComponents
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousJetGenerators
universe u

section

section

private theorem mem_of_mem_span_of_subset {A : Type u} [CommRing A] {K : Type u} [CommRing K] [Algebra A K] (X : Subalgebra A K)
    (T : Set K) (hT : T ⊆ X) {f : K} (hf : f ∈ Submodule.span X T) : f ∈ X := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact X.zero_mem
  | add x y _ _ hx hy => exact X.add_mem hx hy
  | smul a x _ hx => exact X.mul_mem a.2 hx

private theorem homogeneous_jet_generators_exist_of_torus_twists : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousJetGeneratorsExist.{u} := by
  intro k _ _ _ p _ _ A _ _ _ r _ _ 𝔈 IS Q q m _ S _ _ _ ι Λ _ _ Ach _ _ _ J _ d _ _ _ _ _ _ _ _ hSp hI wt hw
    mc cc _ _ hcc hPsi mn nnG hnn _ _ _ _ mJ JG hJC hJV hJN _ i l
  have hQ := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGradedModuleFamily_of_splits Q hSp
  have h1 : (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r 0 :=
    _root_.Desingularization.FunctorialResolution.KaehlerRank.mem_weightSubmodule_of_mul_eq_monomial (e := 1) (c := 1) (one_mem _) (by rw [MvPolynomial.monomial_zero', mul_one])
  have hT := _root_.Desingularization.FunctorialResolution.LaurentCharts.hasTorusAction_of_weights k A r Q q m S wt hSp h1 (fun _ _ _ _ hx hy => _root_.Desingularization.FunctorialResolution.KaehlerRank.weightSubmodule_mul_mem hx hy) hI hw
  have hX := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_overlapSubalgebra k cc nnG hcc hnn i l
  have hTX : Set.range (JG i l) ⊆ (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) :=
    fun x hx => hx.elim fun l' hl' => hl' ▸ (hJC.1 i l l').1
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneouslyGenerated_of_components_mem hX hTX fun f hfT n => ?_
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mem_span_of_norm_bound S Ach J d hQ hPsi wt hw hT _ hX _ (hJV i l) (fun κ _ _ hκ P t P₀ hP hO => ?_) f
    (mem_of_mem_span_of_subset _ _ hTX hfT) hfT n
  exact (hJN ⟨i, l⟩ κ hκ P t P₀ hP hO).elim fun i₀ h => h.elim fun y hy => ⟨i₀, y, hy.1⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.homogeneous_jet_generators_exist : _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousJetGeneratorsExist.{u} := homogeneous_jet_generators_exist_of_torus_twists

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousJetGenerators
