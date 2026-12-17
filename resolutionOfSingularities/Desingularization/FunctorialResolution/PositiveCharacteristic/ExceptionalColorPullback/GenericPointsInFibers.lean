import Desingularization.FunctorialResolution.GenericPoints.Specialization
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.GenericPointsInFibers

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

private lemma generalizingMap_of_isPullback_flat {A B C D : Scheme.{u}} {top : A ⟶ B}
    {l : A ⟶ C} {r : B ⟶ D} {bot : C ⟶ D} (hp : IsPullback top l r bot) (hb : Flat bot) :
    GeneralizingMap top := by
  have : Flat top := by
    first
    | exact MorphismProperty.of_isPullback (P := @Flat) hp hb
    | exact MorphismProperty.of_isPullback (P := @Flat) hp.flip hb
  exact Flat.generalizingMap top

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.exists_generization_lift_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (b : P) (t : X) (ht : t ⤳ fst b) (hft : f t = f (fst b)) :
    ∃ b' : P, b' ⤳ b ∧ snd b' = snd b ∧ fst b' = t := by
  have hw : f (fst b) = g (snd b) := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply]
  have hb : Flat (Spec.map (g.residueFieldMap (snd b))) := by
    infer_instance
  have hgen := generalizingMap_of_isPullback_flat
    (isPullback_fiberToSpecResidueField_of_isPullback h (snd b)) hb
  have e : pullback.map snd (Y.fromSpecResidueField (snd b)) f
      (Z.fromSpecResidueField (g (snd b))) fst (Spec.map (g.residueFieldMap (snd b))) g
      h.w.symm (by simp) ≫ f.fiberι (g (snd b)) = snd.fiberι (snd b) ≫ fst := by
    show _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ fst
    exact pullback.lift_fst _ _ _
  have key : ∀ x, f.fiberι (g (snd b)) (pullback.map snd (Y.fromSpecResidueField (snd b)) f
      (Z.fromSpecResidueField (g (snd b))) fst (Spec.map (g.residueFieldMap (snd b))) g
      h.w.symm (by simp) x) = fst (snd.fiberι (snd b) x) := by
    intro x
    have := congrArg (fun φ : snd.fiber (snd b) ⟶ X => φ x) e
    exact (Scheme.Hom.comp_apply _ _ x).symm.trans (this.trans (Scheme.Hom.comp_apply _ _ x))
  obtain ⟨q, hq⟩ : b ∈ Set.range (snd.fiberι (snd b)) := by
    rw [Scheme.Hom.range_fiberι]; rfl
  obtain ⟨p, hpt⟩ : t ∈ Set.range (f.fiberι (g (snd b))) := by
    rw [Scheme.Hom.range_fiberι]
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hft.trans hw))
  have hsp : p ⤳ pullback.map snd (Y.fromSpecResidueField (snd b)) f
      (Z.fromSpecResidueField (g (snd b))) fst (Spec.map (g.residueFieldMap (snd b))) g
      h.w.symm (by simp) q := by
    have e1 : f.fiberι (g (snd b)) (pullback.map snd (Y.fromSpecResidueField (snd b)) f
          (Z.fromSpecResidueField (g (snd b))) fst (Spec.map (g.residueFieldMap (snd b))) g
          h.w.symm (by simp) q) = fst b := (key q).trans (congrArg fst hq)
    have h1 : f.fiberι (g (snd b)) p ⤳ f.fiberι (g (snd b)) (pullback.map snd (Y.fromSpecResidueField (snd b)) f
          (Z.fromSpecResidueField (g (snd b))) fst (Spec.map (g.residueFieldMap (snd b))) g
          h.w.symm (by simp) q) :=
      (specializes_of_eq hpt).trans (ht.trans (specializes_of_eq e1.symm))
    exact (f.fiberι (g (snd b))).isEmbedding.toIsInducing.specializes_iff.mp h1
  obtain ⟨q', hq'q, hq'p⟩ := hgen hsp
  refine ⟨snd.fiberι (snd b) q', ?_, ?_, ?_⟩
  · exact (hq'q.map (snd.fiberι (snd b)).continuous).trans (specializes_of_eq hq)
  · have : snd.fiberι (snd b) q' ∈ Set.range (snd.fiberι (snd b)) := ⟨q', rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  · exact (key q').symm.trans ((congrArg (fun z => f.fiberι (g (snd b)) z) hq'p).trans hpt)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.exists_generic_point_in_fiber {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ∃ w : X, w ⤳ x ∧ f w = f x ∧ ∀ y : X, f y = f x → y ⤳ w → y = w := by
  have hirr : IsIrreducible (irreducibleComponent (f.asFiber x)) :=
    isIrreducible_irreducibleComponent
  have hg : IsGenericPoint hirr.genericPoint (irreducibleComponent (f.asFiber x)) :=
    hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent
  refine ⟨f.fiberι (f x) hirr.genericPoint, ?_, ?_, ?_⟩
  · exact ((hg.specializes mem_irreducibleComponent).map (f.fiberι (f x)).continuous).trans
      (specializes_of_eq (Scheme.Hom.fiberι_asFiber f x))
  · have : f.fiberι (f x) hirr.genericPoint ∈ Set.range (f.fiberι (f x)) := ⟨_, rfl⟩
    rw [Scheme.Hom.range_fiberι] at this
    exact this
  · intro y hy hyw
    obtain ⟨y₀, rfl⟩ : y ∈ Set.range (f.fiberι (f x)) := by
      rw [Scheme.Hom.range_fiberι]; exact hy
    have h2 : y₀ ⤳ hirr.genericPoint :=
      (f.fiberι (f x)).isEmbedding.toIsInducing.specializes_iff.mp hyw
    suffices hy₀ : y₀ = hirr.genericPoint by rw [hy₀]
    have hsub : irreducibleComponent (f.asFiber x) ⊆ closure {y₀} := by
      rw [← hg.def]
      exact specializes_iff_closure_subset.mp h2
    have heq : closure ({y₀} : Set _) = irreducibleComponent (f.asFiber x) :=
      eq_irreducibleComponent isIrreducible_singleton.closure.isPreirreducible hsub
    exact (isGenericPoint_def.mpr heq).eq hg

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorPullback.GenericPointsInFibers
