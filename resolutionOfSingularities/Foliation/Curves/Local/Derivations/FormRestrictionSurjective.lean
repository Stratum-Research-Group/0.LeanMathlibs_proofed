import Foliation.Curves.Local.Derivations.FormValuationFinite
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

lemma boundedDerivationsKilling_anti {L L' : IntermediateField k Ω} (hLL : L ≤ L') : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L := fun θ hθ => by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hθ
  exact Submodule.mem_inf.mpr ⟨h1, fun a ha => h2 a (hLL ha)⟩

lemma range_inclusion_boundedDerivationsKilling_eq_dualCoannihilator {L L' : IntermediateField k Ω} (hle : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L) :
    LinearMap.range (Submodule.inclusion hle) =
      (Submodule.span Ω (boundedDifferential L '' (L' : Set Ω))).dualCoannihilator := by
  ext θ
  rw [LinearMap.mem_range, Submodule.mem_dualCoannihilator]
  constructor
  · rintro ⟨y, rfl⟩ φ hφ
    have hS : Submodule.span Ω (boundedDifferential L '' (L' : Set Ω)) ≤
        LinearMap.ker (Module.Dual.eval Ω (boundedDerivationsKilling L) (Submodule.inclusion hle y)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      show (y : Derivation k Ω Ω) a = 0
      exact (Submodule.mem_inf.mp y.2).2 a ha
    exact hS hφ
  · intro H
    refine ⟨⟨θ, Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp θ.2).1, fun a ha => ?_⟩⟩, rfl⟩
    exact H (boundedDifferential L a) (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem dualMap_inclusion_boundedDerivationsKilling_surjective_ker_eq_span_boundedDifferential (hL15 : MaxThickTowerDerivationStructure K F) (T : BlockTower Ω) (hT : T.IsBlockTower F)
    (hTh : T.IsThick F) (j j' : ℕ) (hjj : j ≤ j') (hj' : j' ≤ T.numBlocks) :
    ∃ hle : boundedDerivationsKilling (T.stageField F j') ≤ boundedDerivationsKilling (T.stageField F j),
      Function.Surjective (Submodule.inclusion hle).dualMap ∧
      LinearMap.ker (Submodule.inclusion hle).dualMap =
        Submodule.span Ω (boundedDifferential (T.stageField F j) '' (T.stageField F j' : Set Ω)) := by
  have hle : boundedDerivationsKilling (T.stageField F j') ≤ boundedDerivationsKilling (T.stageField F j) := boundedDerivationsKilling_anti (BlockTower.L_mono T F hjj)
  have hM : IsThickTowerMember F (T.stageField F j) := ⟨T, hT, hTh, j, hjj.trans hj', rfl⟩
  have := finiteDimensional_boundedDerivationsKilling hL15 hM
  refine ⟨hle, LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective hle), ?_⟩
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, range_inclusion_boundedDerivationsKilling_eq_dualCoannihilator hle,
    Subspace.dualCoannihilator_dualAnnihilator_eq]

lemma differentialVal_le_differentialVal_dualMap_inclusion {L L' : IntermediateField k Ω} (hle : boundedDerivationsKilling L' ≤ boundedDerivationsKilling L) (ω : BoundedDifferentials L) :
    differentialVal L ω ≤ differentialVal L' ((Submodule.inclusion hle).dualMap ω) := by
  refine (le_differentialVal_iff L' _ _).mpr fun θ hθ => ?_
  have hθ' : Submodule.inclusion hle θ ≠ 0 := fun h0 =>
    hθ (Submodule.inclusion_injective hle (by rw [h0, map_zero]))
  exact differentialVal_le L ω _ hθ'

end Foliation.Curves.Local.Derivations
