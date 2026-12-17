import Mathlib
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedBaseChange
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedFieldBaseChange
import ResolutionCharZero.Principalization.DivisorReduction.DivisorRedFieldLower
import ResolutionCharZero.Principalization.PrincipalizationSpec
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

theorem smooth_id_scheme :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem surjective_id_scheme :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem comap_comap_idealSheafData :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem smooth_of_isPullback_square :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem comap_ne_top_of_surjective_hom :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z hZ
  have hne : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact hZ ((Scheme.IdealSheafData.eq_top_iff_support_eq_empty Z).mpr he)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem flat_baseChangeFieldProj :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (baseChangeFieldProj T K f) := by
  intro T K _ f
  have hflat : AlgebraicGeometry.Flat (specMapField T.base K f) := specMapField_flat ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.structMap (specMapField T.base K f)).flip)
    hflat

theorem surjective_baseChangeFieldProj :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (baseChangeFieldProj T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (specMapField T.base K f) :=
    specMapField_surjective ..
  exact surjective_of_isPullback T.structMap
    (CategoryTheory.Limits.pullback.snd T.structMap (specMapField T.base K f))
    (specMapField T.base K f) (baseChangeFieldProj T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.structMap (specMapField T.base K f)).flip

theorem comap_baseChangeFieldProj_ne_top :
    ∀ (T : MarkedTriple.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (baseChangeFieldProj T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (baseChangeFieldProj T K f) :=
    surjective_baseChangeFieldProj T K f
  exact comap_ne_top_of_surjective_hom _ _ (baseChangeFieldProj T K f) I hI

end Hironaka
