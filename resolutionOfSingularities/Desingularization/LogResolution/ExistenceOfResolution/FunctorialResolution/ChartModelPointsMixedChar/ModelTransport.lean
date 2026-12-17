import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.GlobalSectionsToFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.IdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupport
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelTransport
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.exists_model_transport_iso {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (f : S' ⟶ S) [IsIso f] :
    ∃ M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f ∧ ∀ x, M'.point x = M.point (f.base x) := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel M f ⊤ dense_univ, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel _ _ _ _, fun x => ?_⟩
  set M' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.birationalModel M f ⊤ dense_univ
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.DominatingMorphisms.isFunctionFieldCompatible_birationalModel _ _ _ _
  have hs : Function.Surjective (f.stalkMap x).hom := (ConcreteCategory.bijective_of_isIso _).2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.point
  congr 1
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨b, (hC x b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, hC x b⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Type u} [CommRing A] [IsDomain A]
  (T : Subalgebra k K) (g : A ≃+* T) (f0 : k →+* A) (hft : f0.FiniteType)
  (hf0 : ∀ c, (g (f0 c) : K) = algebraMap k K c) (hfrac : ∀ x : K, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_ideal (I : (Spec (CommRingCat.of A)).IdealSheafData) (z : Spec (CommRingCat.of A)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac).idealOfSheaf I ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac).point z) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac).point z)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g '' ((I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) : Set Γ(Spec (CommRingCat.of A), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A).1)) :
          Set Γ(Spec (CommRingCat.of A), ⊤))) := by
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac
  have hinj : ∀ x y, M.point x = M.point y → x = y := fun x y h =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.eq_of_point_eq M (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.pointIsLocal k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.dominatesUniquePoint k) h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.idealOfSheaf_point_eq_spanIn_germGenerators M hinj I z]
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le
    intro y hy
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.germGenerators, Set.mem_iUnion, Set.mem_image] at hy
    obtain ⟨U, hU, a, ha, rfl⟩ := hy
    have hle : U ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A := fun _ _ => trivial
    rw [← I.map_ideal hle] at ha
    change a ∈ Submodule.span _ _ at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have e := TopCat.Presheaf.germ_res_apply (Spec (CommRingCat.of A)).presheaf (homOfLE hle) z hU s
      have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ T g f0 hft hf0 hfrac z s
      have : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom (((Spec (CommRingCat.of A)).presheaf.germ (↑U) z hU).hom
          (((Spec (CommRingCat.of A)).presheaf.map (homOfLE hle).op).hom s))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g s := by
        rw [← e2]; congr 2
      rw [this]
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => simp only [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      simp only [smul_eq_mul, map_mul]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.mul_mem_spanIn (Algebra.subset_adjoin ⟨_, rfl⟩) hx
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.spanIn_le
    rintro _ ⟨s, hs, rfl⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ T g f0 hft hf0 hfrac z s]
    apply Submodule.subset_span
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.germGenerators, Set.mem_iUnion, Set.mem_image]
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A, trivial, s, hs, rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelTransport
