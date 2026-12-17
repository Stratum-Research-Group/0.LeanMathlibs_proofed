import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

variable {X : Scheme.{u}} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.ChartsInside (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (P : X.Opens) : Type u := {W : X.affineOpens // W ∈ g.St ∧ W.1 ≤ P}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_eventually_zero (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) (a : Γ(X, W.1)) :
    ∃ S : Finset ℤ, ∀ m ∉ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m = 0 := by
  classical
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  refine ⟨(decompose (g.wt W) a).support, fun m hm => ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  rw [DFinsupp.notMem_support_iff] at hm
  rw [hm]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.exists_section_restrict_eq_weightComponent (hg : g.IsGradedCover) {P : X.Opens} (hcov : ∀ z ∈ P, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ P)
    (s : Γ(X, P)) (m : ℤ) :
    ∃ t : Γ(X, P), ∀ W (hW : W ∈ g.St) (h : W.1 ≤ P), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h s) m := by
  let U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.ChartsInside g P → X.Opens := fun i => i.1.1
  let sf : ∀ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.ChartsInside g P, Γ(X, U i) := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg i.1 i.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom i.2.2 s) m
  have hc : TopCat.Presheaf.IsCompatible X.sheaf.1 U sf := by
    intro i j
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq (U i ⊓ U j) _ _ fun z hz => ?_
    obtain ⟨W3, hW3, hz3, h3i, h3j⟩ := hg.2.1 i.1 i.2.1 j.1 j.2.1 z hz.1 hz.2
    refine ⟨W3.1, le_inf h3i h3j, hz3, ?_⟩
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom (inf_le_left : U i ⊓ U j ≤ U i) (sf i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom (inf_le_right : U i ⊓ U j ≤ U j) (sf j))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
    simp only [sf]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_weightComponent hg i.2.1 hW3, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_weightComponent hg j.2.1 hW3, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom]
  have hcv : P ≤ iSup U := by
    intro z hz
    obtain ⟨W, hW, hzW, hWP⟩ := hcov z hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW, hWP⟩, hzW⟩
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U P (fun i => homOfLE i.2.2) hcv sf hc
  exact ⟨t, fun W hW h => ht ⟨W, hW, h⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.coeAddMonoidHom_weightSubgroup_surjective (hg : g.IsGradedCover) {P : X.Opens} (hP : IsCompact (P : Set X))
    (hcov : ∀ z ∈ P, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ P) :
    Function.Surjective (DirectSum.coeAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P)) := by
  classical
  intro s
  choose t ht using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.exists_section_restrict_eq_weightComponent hg hcov s
  have htm : ∀ m, t m ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P m := fun m W hW h => by rw [ht m W hW h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_mem_weight hg hW _ m
  obtain ⟨F, hF⟩ := hP.elim_finite_subcover (fun i : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.ChartsInside g P => (i.1.1 : Set X)) (fun i => i.1.1.isOpen) (by
    intro z hz
    obtain ⟨W, hW, hzW, hWP⟩ := hcov z hz
    exact Set.mem_iUnion.mpr ⟨⟨W, hW, hWP⟩, hzW⟩)
  choose Si hSi using fun i : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.ChartsInside g P => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_eventually_zero hg i.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom i.2.2 s)
  let S := F.biUnion Si
  refine ⟨∑ m ∈ S, DirectSum.of (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P l) m ⟨t m, htm m⟩, ?_⟩
  rw [map_sum]
  simp only [DirectSum.coeAddMonoidHom_of]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq P _ _ fun z hz => ?_
  obtain ⟨i, hiF, hzi⟩ := Set.mem_iUnion₂.mp (hF hz)
  refine ⟨i.1.1, i.2.2, hzi, ?_⟩
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom _ (∑ m ∈ S, t m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom _ s
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun m _ => ht m i.1 i.2.1 i.2.2)]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.sum_weightComponent hg i.2.1 _ S (fun m hm => hSi i m (fun h => hm (Finset.mem_biUnion.mpr ⟨i, hiF, h⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_isInternal (hg : g.IsGradedCover) {P : X.Opens} (hP : IsCompact (P : Set X))
    (hcov : ∀ z ∈ P, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ P) : DirectSum.IsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P) :=
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.coeAddMonoidHom_weightSubgroup_injective hg hcov, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.coeAddMonoidHom_weightSubgroup_surjective hg hP hcov⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.DirectSumDecomposition
