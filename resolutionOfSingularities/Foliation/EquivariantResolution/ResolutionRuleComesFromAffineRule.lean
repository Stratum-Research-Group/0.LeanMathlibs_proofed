import Mathlib
import Foliation.EquivariantResolution.LiftInductionStatements
import ResolutionCharZero.MainTheorem

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace Foliation.EquivariantResolution

open Hironaka

theorem isStrongResolution_of_comesFromRule_of_isAffine (B : AffineRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsStrongResolution k Y p (B k Y p))
    (hetale : IsEtaleCoverCompatible B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : BlowupSeq Y) (hc : ComesFromRule B k Y p s) :
    IsStrongResolution k Y p s := by
  obtain ⟨W, q, g, hWaff, hWred, hqlft, hqqc, hget, hgsurj, hgq⟩ :=
    exists_affine_etale_cover_of_reduced Y p
  have := hWaff
  have := hWred
  have := hqlft
  have := hqqc
  have := hget
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : IsStrictPullbackSeq g (B k W q) s := hc W q g hgq hsurj
  have h2 : IsStrictPullbackSeq g (B k W q) (B k Y p) := hetale k Y W p q g hgq hsurj
  exact IsStrongResolution.of_equiv k Y p (h2.descend h1 (BlowupSeq.equiv_refl _)) (hres k Y p)

theorem isStrongResolution_of_comesFromRule (B : AffineRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsStrongResolution k Y p (B k Y p))
    (hetale : IsEtaleCoverCompatible B) (R : ResolutionRule.{u})
    (hcomes : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], ComesFromRule B k Y p (R k Y p))
    (hsmF : IsSmoothOfRelDimFunctorial R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    IsStrongResolution k X f (R k X f) := by
  have hOI : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have hRed : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := hOI i
    exact inferInstance
  have hLFT : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := hOI i
    exact inferInstance
  have hQC : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact quasiCompact_of_compactSpace_of_subsingleton (X.affineCover.f i ≫ f)
  have hSm : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := hOI i
    exact inferInstance
  have d : LocalData k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := hLFT i
          haveI := hQC i
          haveI := hRed i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := hLFT
        isResolution := ?_ }
    · intro i
      have := hLFT i
      have := hQC i
      have := hRed i
      have := hSm i
      exact hsmF k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := hLFT i
      have := hQC i
      have := hRed i
      exact isStrongResolution_of_comesFromRule_of_isAffine B hres hetale k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (hcomes k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.smooth_topMap_comp, d.isProper_topMap, d.isIso_topMap_restrict_smoothLocus, ?_,
    d.centersOver_singularLocus, d.isSNC_reducedPreimage⟩
  exact d.dense_preimage_smoothLocus

theorem exists_resolutionRule_comesFromRule_of_affineRule (B : AffineRule.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      IsStrongResolution k Y p (B k Y p))
    (hetale : IsEtaleCoverCompatible B) (hopen : IsOpenImmersionCompatible B)
    (hfield : IsFieldExtCompatible B) (hsmooth : IsSmoothOfRelDimCompatible B) :
    ∃ R : ResolutionRule.{u},
      IsResolutionRule R ∧ IsSmoothOfRelDimFunctorial R ∧ IsFieldFunctorial R ∧
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
        [LocallyOfFiniteType p] [QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        ComesFromRule B k Y p (R k Y p) := by
  have hcen : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact AffineRule.center_ne_top B hopen k Y p i hi
  have H := gluingExists_of_center_ne_top B hcen hetale
  obtain ⟨R, hcomes⟩ : ∃ R : ResolutionRule.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        ComesFromRule B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have hsmF : IsSmoothOfRelDimFunctorial R :=
    isSmoothOfRelDimFunctorial_of_comesFromRule B hsmooth R hcomes
  refine ⟨R, ?_, hsmF, fieldFunctorialOfRule B hopen hfield R hcomes, hcomes⟩
  refine (isResolutionRule_iff R).mpr ?_
  intro k _ _ X f _ _ _
  exact isStrongResolution_of_comesFromRule B hres hetale R hcomes hsmF k X f

theorem existsResolutionRuleFromAffineRule : ExistsResolutionRuleFromAffineRule.{u} :=
  exists_resolutionRule_comesFromRule_of_affineRule kollarAffineRule.{u} isStrongResolution_kollarAffineRule
    (isEtaleCoverCompatible_extractedAffineRule kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization chartExtractionWorks_kollarPrincipalization
      affineEmbedsInAffineSpace emptyFamilyIsSNCPosition affineSpaceIsSmooth
      extractionWorks_kollarPrincipalization twoEmbeddingsComparable)
    (isOpenImmersionCompatible_extractedAffineRule kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization chartExtractionWorks_kollarPrincipalization
      affineEmbedsInAffineSpace emptyFamilyIsSNCPosition affineSpaceIsSmooth
      extractionWorks_kollarPrincipalization twoEmbeddingsComparable)
    (isFieldExtCompatible_extractedAffineRule kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization chartExtractionWorks_kollarPrincipalization
      affineEmbedsInAffineSpace emptyFamilyIsSNCPosition affineSpaceIsSmooth
      extractionWorks_kollarPrincipalization twoEmbeddingsComparable)
    (isSmoothOfRelDimCompatible_extractedAffineRule kollarPrincipalization.{u}
      isPrincAlg_kollarPrincipalization chartExtractionWorks_kollarPrincipalization
      affineEmbedsInAffineSpace emptyFamilyIsSNCPosition affineSpaceIsSmooth
      extractionWorks_kollarPrincipalization twoEmbeddingsComparable)

end Foliation.EquivariantResolution
