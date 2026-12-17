import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StalkIdealGeneralization
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S W : Scheme.{u}} [IsIntegral S] [IsIntegral W]

theorem one_mem_idealOfSheaf_of_not_mem_support (hK : StalkGeneralizationCorrespondence.{u}) (M : FunctionFieldModel S k K) (P : S.IdealSheafData) (x : S) (hx : x ∉ P.support) :
    (1 : K) ∈ M.idealOfSheaf P (M.point x) := by
  rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point, stalkIdeal_eq_top_of_not_mem_support hK P hx]
  exact ⟨1, trivial, map_one _⟩

theorem point_eq_point_base_of_not_mem_support (hK : StalkGeneralizationCorrespondence.{u}) (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S) (P : S.IdealSheafData)
    (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
    (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace) (w : W) (h : ν.base w ∉ P.support) :
    M'.point w = M.point (ν.base w) := by
  obtain ⟨y, hy⟩ := hoff w (Submodule.subset_span ⟨_, ⟨ν.base w, rfl⟩, hdom w, one_mem_idealOfSheaf_of_not_mem_support hK M P _ h⟩)
  have e : y = ν.base w := FunctionFieldModels.PullbackIdeal.eq_of_dominates_point_of_mem_spec M (M'.point w) y (ν.base w) (pointIsLocal k K W M' w)
    (by rw [hy]; exact LocalPoints.dominates_refl _) (hdom w)
  rw [← e, hy]

theorem exists_specializes_point_eq_of_le (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S)
    (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w))) (x : S) (w : W) (hle : M'.point w ≤ M.point x) :
    ∃ η, η ⤳ w ∧ M'.point η = M.point x ∧ ν.base η = x := by
  have : IsLocalRing (M.point x) := LocalPoints.instIsLocalRingPoint M x
  obtain ⟨η, h, hd⟩ := exists_specializes_dominates hK hB M' w (M.point x) hle
  have e : x = ν.base η := FunctionFieldModels.PullbackIdeal.eq_of_dominates_point_of_mem_spec M (M.point x) x (ν.base η) (pointIsLocal k K S M x)
    (LocalPoints.dominates_refl _) (LocalPoints.dominates_trans hd (hdom η))
  exact ⟨η, h, le_antisymm hd.1 ((congrArg M.point e).le.trans (hdom η).1), e.symm⟩

theorem mem_closureOfPoint_point_iff_specializes (M : FunctionFieldModel S k K) (x z : S) : z ∈ closureOfPoint M (M.point x) ↔ x ⤳ z := by
  have e : {y | M.point y = M.point x} = {x} := by
    ext y
    exact ⟨fun h => FunctionFieldModels.PullbackIdeal.point_injective M h, fun h => congrArg M.point h⟩
  show z ∈ closure {y | M.point y = M.point x} ↔ _
  rw [e, specializes_iff_mem_closure]

theorem mem_preimage_closureOfPoint_diff_support (M : FunctionFieldModel S k K) (ν : W ⟶ S) (P : S.IdealSheafData) (x : S) (hx : x ∉ P.support) (η : W)
    (hη : ν.base η = x) : η ∈ ν.base ⁻¹' ((closureOfPoint M (M.point x) : Set S) \ (P.support : Set S)) := by
  refine ⟨?_, ?_⟩
  · show ν.base η ∈ closureOfPoint M (M.point x)
    rw [hη]; exact (mem_closureOfPoint_point_iff_specializes M x x).2 specializes_rfl
  · show ν.base η ∉ P.support
    rw [hη]; exact hx

theorem exists_isGenericPoint_strictTransform_closureOfPoint (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S)
    (P : S.IdealSheafData) (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
    (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace) (x : S) (hx : x ∉ P.support) (w : W)
    (hw : w ∈ strictTransform ν (P.support : Set S) (closureOfPoint M (M.point x) : Set S)) :
    ∃ η, η ⤳ w ∧ M'.point η = M.point x ∧
      IsGenericPoint η (strictTransform ν (P.support : Set S) (closureOfPoint M (M.point x) : Set S) : Set W) := by
  set E : Set W := ν.base ⁻¹' ((closureOfPoint M (M.point x) : Set S) \ (P.support : Set S)) with hE
  have hw' : w ∈ closure E := hw
  have hlift : ∀ w' ∈ E, ∃ η, η ⤳ w' ∧ M'.point η = M.point x ∧ ν.base η = x := fun w' hw' => by
    have h1 : x ⤳ ν.base w' := (mem_closureOfPoint_point_iff_specializes M x _).1 hw'.1
    exact exists_specializes_point_eq_of_le hK hB M M' ν hdom x w'
      (by rw [point_eq_point_base_of_not_mem_support hK M M' ν P hdom hoff w' hw'.2]; exact point_le_of_specializes M h1)
  obtain ⟨w₀, hw₀⟩ : E.Nonempty := closure_nonempty_iff.1 ⟨w, hw'⟩
  obtain ⟨η, -, hη, hνη⟩ := hlift w₀ hw₀
  have hηE : η ∈ E := mem_preimage_closureOfPoint_diff_support M ν P x hx η hνη
  have hcl : closure {η} = closure E := by
    apply subset_antisymm (closure_mono (Set.singleton_subset_iff.2 hηE))
    refine closure_minimal (fun w' hw' => ?_) isClosed_closure
    obtain ⟨η', h', e', -⟩ := hlift w' hw'
    obtain rfl := FunctionFieldModels.PullbackIdeal.point_injective M' (e'.trans hη.symm)
    exact specializes_iff_mem_closure.1 h'
  exact ⟨η, specializes_iff_mem_closure.2 (hcl ▸ hw'), hη, hcl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform
