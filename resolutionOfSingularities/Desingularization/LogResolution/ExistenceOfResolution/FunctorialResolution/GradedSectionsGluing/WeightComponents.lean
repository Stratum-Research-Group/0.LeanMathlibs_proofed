import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.GradedIntegrality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
open AlgebraicGeometry CategoryTheory DirectSum

universe u

section

variable {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom {A B : X.Opens} (h : A ≤ B) : Γ(X, B) →+* Γ(X, A) := (X.presheaf.map (homOfLE h).op).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_restrictHom {A B C : X.Opens} (h1 : A ≤ B) (h2 : B ≤ C) (s : Γ(X, C)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h2 s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom (h1.trans h2) s := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup (P : X.Opens) (l : ℤ) : AddSubgroup Γ(X, P) where
  carrier := {s | ∀ W ∈ g.St, ∀ h : W.1 ≤ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h s ∈ g.wt W l}
  zero_mem' := fun W _ h => by rw [map_zero]; exact zero_mem _
  add_mem' := fun ha hb W hW h => by rw [map_add]; exact add_mem (ha W hW h) (hb W hW h)
  neg_mem' := fun ha W hW h => by rw [map_neg]; exact neg_mem (ha W hW h)

variable {g}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup_gradedMonoid (hg : g.IsGradedCover) (P : X.Opens) : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P) where
  one_mem := fun W hW h => by
    rw [map_one]; exact (hg.2.2.1 W hW).2.one_mem
  mul_mem := fun i j a b ha hb W hW h => by
    rw [map_mul]; exact (hg.2.2.1 W hW).2.mul_mem (ha W hW h) (hb W hW h)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent (hg : g.IsGradedCover) (W : X.affineOpens) (hW : W ∈ g.St) (a : Γ(X, W.1)) (m : ℤ) : Γ(X, W.1) :=
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  (decompose (g.wt W) a m : Γ(X, W.1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_of_mem_weight (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) {a : Γ(X, W.1)} {l : ℤ} (ha : a ∈ g.wt W l)
    (m : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m = if l = m then a else 0 := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  split_ifs with hlm
  · subst hlm; exact decompose_of_mem_same _ ha
  · exact decompose_of_mem_ne _ ha hlm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_add (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) (a b : Γ(X, W.1)) (m : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW (a + b) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW b m := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_zero (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) (m : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW 0 m = 0 := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  rw [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_mem_weight (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) (a : Γ(X, W.1)) (m : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m ∈ g.wt W m := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  exact SetLike.coe_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom_weightComponent (hg : g.IsGradedCover) {W W' : X.affineOpens} (hW : W ∈ g.St) (hW' : W' ∈ g.St) (h : W'.1 ≤ W.1)
    (a : Γ(X, W.1)) (m : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W' hW' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h a) m := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W') (hg.2.2.1 W' hW').1 (hg.2.2.1 W' hW').2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem (g.wt W) (g.wt W') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h)
    (fun l c hc => hg.2.2.2.1 W hW W' hW' h l c hc) a m).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.sum_weightComponent (hg : g.IsGradedCover) {W : X.affineOpens} (hW : W ∈ g.St) (a : Γ(X, W.1)) (S : Finset ℤ)
    (hS : ∀ m ∉ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m = 0) : ∑ m ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW a m = a := by
  classical
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent at hS ⊢
  have hsub : (decompose (g.wt W) a).support ⊆ S := by
    intro m hm
    by_contra hmS
    have := hS m hmS
    rw [DFinsupp.mem_support_iff] at hm
    exact hm (Subtype.ext this)
  rw [← Finset.sum_subset hsub (fun m _ hm => by
    rw [DFinsupp.notMem_support_iff] at hm; rw [hm]; rfl)]
  exact DirectSum.sum_support_decompose _ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_restrictHom_coe (hg : g.IsGradedCover) {P : X.Opens} (x : ⨁ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P l) {W : X.affineOpens} (hW : W ∈ g.St)
    (h : W.1 ≤ P) (m : ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent hg W hW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h (DirectSum.coeAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P) x)) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.restrictHom h (x m : Γ(X, P)) := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_zero]
  | of i a =>
    rw [DirectSum.coeAddMonoidHom_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_of_mem_weight hg hW (a.2 W hW h)]
    split_ifs with him
    · subst him; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P l) i m a (Ne.symm him)]; simp
  | add x y hx hy =>
    rw [map_add, map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_add, hx, hy, DirectSum.add_apply, AddMemClass.coe_add, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.coeAddMonoidHom_weightSubgroup_injective (hg : g.IsGradedCover) {P : X.Opens} (hcov : ∀ z ∈ P, ∃ W ∈ g.St, z ∈ W.1 ∧ W.1 ≤ P) :
    Function.Injective (DirectSum.coeAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightSubgroup g P)) := by
  intro x y hxy
  refine DFinsupp.ext fun m => Subtype.ext ?_
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq P _ _ fun z hz => ?_
  obtain ⟨W, hW, hzW, hWP⟩ := hcov z hz
  refine ⟨W.1, hWP, hzW, ?_⟩
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_restrictHom_coe hg x hW hWP m
  have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.weightComponent_restrictHom_coe hg y hW hWP m
  rw [hxy] at e1
  exact e1.symm.trans e2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.WeightComponents
