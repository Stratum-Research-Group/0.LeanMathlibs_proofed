import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.GoodPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelIdealSpans
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.modelIdeal_eq_spanIn_germ (I : S.IdealSheafData) (x : S) (U : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (f : Γ(S, (U : S.Opens))) (hf : I.ideal U = Ideal.span {f}) :
    M.idealOfSheaf I (M.point x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M.point x) {M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom f))} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.idealOfSheaf_point M I U x hx, hf]
  have hR : ∀ c : Γ(S, (U : S.Opens)), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (U : S.Opens) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem hx) c ∈ M.point x := fun c => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField_germ M (U : S.Opens) x hx c]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M).2 ⟨_, rfl⟩
  have hfe : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom f)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (U : S.Opens) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem hx) f := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField_germ M (U : S.Opens) x hx f]; rfl
  rw [hfe]
  apply le_antisymm
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    intro t ht
    refine (Submodule.span_le.2 ?_) ht
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    have : (⟨_, hR c⟩ : M.point x) • _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (U : S.Opens) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem hx) f ∈
        Submodule.span (M.point x) {_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.sectionsToField M (U : S.Opens) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.genericPoint_mem_of_mem hx) f} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact this
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    intro t ht
    refine (Submodule.span_le.2 ?_) ht
    rintro _ rfl
    exact Submodule.subset_span ⟨f, Ideal.subset_span rfl, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.modelIdeal_eq_spanIn_one_of_notMem_support (I : S.IdealSheafData) (x : S) (hx : x ∉ I.support) :
    M.idealOfSheaf I (M.point x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M.point x) {1} := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.one_mem_idealOfSheaf_of_not_mem_support M hx
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.idealOfSheaf_point_eq_spanIn_germGenerators M (fun a b h => _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.point_injective M h) I x] at h1 ⊢
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.germGenerators_subset_point M I x
  apply le_antisymm
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    intro t ht
    refine (Submodule.span_le.2 ?_) ht
    intro a ha
    have : (⟨a, hsub ha⟩ : M.point x) • (1 : K) ∈ Submodule.span (M.point x) {(1 : K)} :=
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    intro t ht
    refine (Submodule.span_le.2 ?_) ht
    rintro _ rfl
    exact h1
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.ModelIdealSpans
