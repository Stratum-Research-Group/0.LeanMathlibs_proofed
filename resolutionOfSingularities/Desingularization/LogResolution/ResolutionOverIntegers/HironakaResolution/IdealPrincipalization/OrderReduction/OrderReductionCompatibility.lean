import Mathlib
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.ClopenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.NoetherianBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IteratedBlowups.BlowupSequenceRelations
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossingsWithoutUnitIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.StrictNormalCrossingsSmoothBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.SmoothDivisorEtaleChart
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.DerivativeIdealSheafFieldBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.DerivativeIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.DerivativeIdealSheafSmoothPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.FieldBaseChangeAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IsoBlowupRemovalBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IsoBlowupRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.PullbackBlowupSequenceComposition
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.SmoothPullbackAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.StrictPullbackCriterion
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.DisjointUnionOfOpens
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformIsolation.VanishingIdealHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.MaxContactHypersurface
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.MaxContactIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.MaxContactEtaleUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.TunedSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.TunedSheafMultiplicativity
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.TunedIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.MaximalContactHypersurfaces.TunedSheafBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReductionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.CertificateOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.PrincipalizationCertificate
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.KrullDimEtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FiniteKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.DimensionRecursion
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.CanonicalPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MonomialCase.CenterInvariant
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MonomialCase.MonomialNearPoint
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MonomialCase.BoundaryRelabeling
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactHypersurfaceFieldBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.SmoothDivisorSmoothPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.TunedMarkedBlowupSeq
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.LowerDimReductionFieldBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.OrderCertificateDescent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactGeometryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.CoverDescent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.BoundarySeparation
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactResolution
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.CoverTriple
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.DescentHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MultiplicityOneCover
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactOrderReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.DerivedAndCoverTriples
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.EmptyOrderLocusAfterReduction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.OrderReductionFieldBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.FaithfullyFlatDescent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.RemoveUnitIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.EmptyOrderLocusPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactCover
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.EtalePullbackOfMaxContact
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactCoverDescent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.SmoothPullbackMaxContactCover
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.MaxContactCoverProperties
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.BoundarySeparationBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.OrderCertificatesMultiplicityOne
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.HypersurfaceReductionFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.SeparateBoundaryFieldBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.SameNontrivialBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.OrderReduction.LevelwiseIso
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FunctorialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.BlowupSequenceData
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.Append
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.ControlledTransform
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IsoInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.IdealBlowupSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.MarkedSequenceOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.SupportsAlongSequence
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedBlowupSequence.DimensionNonincreasing
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionProperties

theorem tunedSheafProperties : TunedSheafProperties.{u} :=
  tunedSheafProperties_of_succ_le_of_mul_le tunedSheaf_succ_le.{u} tunedSheaf_mul_le_add.{u}

theorem maxContactHypersurfacesEtaleEquivalent : MaxContactHypersurfacesEtaleEquivalent.{u} := by
  apply Desingularization.LogResolution.CharZeroEmbeddedResolution.exists_etale_equalizing_isMaxContactHypersurface

theorem validPullbackAlongSmooth : OrderReduction.ValidPullbackAlongSmooth.{u} := by
  rw [OrderReduction.validPullbackAlongSmooth_iff]
  intro T hV Y q h hsm hqc hq
  have : AlgebraicGeometry.Smooth h := hsm
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact MarkedIdealWithBoundary.isAdmissible_pullbackAlong_of_smooth T hV Y q h hq

theorem validBaseChange : OrderReductionFieldBaseChange.ValidBaseChange.{u} := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.ValidBaseChange
  intros
  apply MarkedIdealWithBoundary.isAdmissible_baseChange
  all_goals assumption

theorem orderAtBaseChangeEq : OrderReductionFieldBaseChange.OrderAtBaseChangeEq.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.structMap := by assumption
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal y

private theorem derivIdealSheafIter_comap_of_isPullback
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth pX] [AlgebraicGeometry.Smooth pY]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q pY pX (specMapOfFieldHom k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    derivIdealSheafIterate L pY r (I.comap q)
      = (derivIdealSheafIterate k pX r I).comap q := by
  have hspec : specMapOfFieldHom k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback pX (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd pX (Spec.map (CommRingCat.ofHom f)) = pY :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := derivIdealSheafIterate_comap_fieldBaseChange pX (CommRingCat.ofHom f) r I
  have h2 := derivIdealSheafIterate_comap L
      (pullback.snd pX (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst pX (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst pX (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have hc2 : (derivIdealSheafIterate k pX r I).comap
        (e.hom ≫ pullback.fst pX (Spec.map (CommRingCat.ofHom f)))
      = ((derivIdealSheafIterate k pX r I).comap
          (pullback.fst pX (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, hc2, h2, key]

theorem derivIdealSheafIterate_comm_baseChange : DerivIdealSheafIterateCommBaseChange.{u} := by
  unfold DerivIdealSheafIterateCommBaseChange
  intros
  apply derivIdealSheafIter_comap_of_isPullback <;> assumption

theorem isBalanced_baseChange (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.baseChange K f).structMap)
    (hB : T.IsBalanced hV.locallyOfFiniteType) :
    (T.baseChange K f).IsBalanced hft := by
  have : CharZero T.base := f.charZero
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hV.locallyOfFiniteType
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    clear hB
    cases hV
    assumption
  have hft' : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsDerivBalanced T.base T.structMap T.ideal T.mult := hB
  have hgoal : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsDerivBalanced K
      (CategoryTheory.Limits.pullback.snd T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.structMap
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply Desingularization.LogResolution.CharZeroEmbeddedResolution.isDerivBalanced_of_pow_le
    intro i hi
    rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.derivIdealSheafIterate_comap_fieldBaseChange (L := K) T.structMap
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.IsDerivBalanced.derivIdealSheafIterate_pow_le T.base T.structMap hB' hi
  exact hgoal

theorem forall_isAdmissible_dropTrivialBoundary : MaxContactFunctoriality.DropTrivialBoundaryAdmissible.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      MarkedIdealWithBoundary.SameNontrivialBoundary T.boundary L → (T.withBoundary L).IsAdmissible := by
    intro L hL
    have hL' := hL.symm
    apply MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption
  rw [MaxContactReduction.dropTrivialBoundary_def]
  apply key
  rw [MarkedIdealWithBoundary.sameNontrivialBoundary_iff]
  simp [MarkedIdealWithBoundary.nontrivialPart, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem filterNeTop_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop ((⊤ : X.IdealSheafData) :: L) = Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop L := by
  simp [Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop]

private theorem filterNeTop_cons_of_ne_top {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (D :: L) = D :: Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop L := by
  simp [Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop, hD]

private theorem filterNeTop_map_filter_append {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (List.map f (List.filter p L) ++ R)
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases hpD : p D = true
      · rw [List.filter_cons, if_pos hpD, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases hfD : f D = ⊤
        · rw [hfD, filterNeTop_cons_top, filterNeTop_cons_top]
          exact ih
        · rw [filterNeTop_cons_of_ne_top hfD, filterNeTop_cons_of_ne_top hfD, ih]
      · have hDtop : D = ⊤ := hp D (by simpa using hpD)
        rw [List.filter_cons, if_neg hpD, List.map_cons, List.cons_append, hDtop, hf,
          filterNeTop_cons_top]
        exact ih

private theorem filterNeTop_boundary_filter {X : Scheme.{u}}
    (d : BlowupSequenceData X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (d.boundary (List.filter p L) i)
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (d.boundary L i) := by
  rw [BlowupSequenceData.boundary_eq_map_iteratedStrictTransform_append d (List.filter p L) i,
    BlowupSequenceData.boundary_eq_map_iteratedStrictTransform_append d L i]
  exact filterNeTop_map_filter_append (d.iteratedStrictTransform i)
    (d.iteratedStrictTransform_top i) p hp (d.boundary [] i) L

theorem isMarked_of_isMarked_dropTrivialBoundary (T : MarkedIdealWithBoundary.{u}) (_hV : T.IsAdmissible)
    (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.IsMarked T.structMap I m (MaxContactReduction.dropTrivialBoundary T).boundary) :
    d.IsMarked T.structMap I m T.boundary := by
  refine ⟨h.divisible, h.center_order, h.center_smooth, ?_⟩
  intro i hi
  have key : Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (d.boundary (MaxContactReduction.dropTrivialBoundary T).boundary i)
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.filterNeTop (d.boundary T.boundary i) := by
    rw [MaxContactReduction.dropTrivialBoundary_boundary]
    refine filterNeTop_boundary_filter d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact hasStrictNormalCrossingsWith_of_filterNeTop_eq _ _ _ _ key (h.center_snc i hi)

theorem forall_isMarked_of_isMarked_dropTrivialBoundary : MaxContactFunctoriality.MarkedOfMarkedDropTrivialBoundary.{u} := by
  intro T hV d h
  exact isMarked_of_isMarked_dropTrivialBoundary T hV d T.ideal T.mult h

theorem orderCertificateLocalToGlobal : OrderCertificateLocalToGlobal.{u} := by
  intro k _ W p N μ Mem Z h
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderCertificate.localize (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem isSmoothDivisorStableUnderSmoothPullback : IsSmoothDivisorStableUnderSmoothPullback.{u} := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.IsSmoothDivisorStableUnderSmoothPullback
  intros
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.isSmoothDivisor_comap_of_mem_inStrictNormalCrossingPosition _ _ _
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.inStrictNormalCrossingPosition_singleton_of_isSmoothDivisor _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem maxContactHypersurfaceSmoothPullback : BoundarySeparationBaseChange.MaxContactHypersurfaceSmoothPullback.{u} :=
  maxContactHypersurfaceSmoothPullback_of_isSmoothDivisorStableUnderSmoothPullback isSmoothDivisorStableUnderSmoothPullback.{u}

private theorem isMaxContactInvariant_balancedTunedSheaf (htf : TunedSheafProperties.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxOrderEq I m) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsMaxContactInvariant k p (Desingularization.LogResolution.CharZeroEmbeddedResolution.balancedTunedSheaf k p I m) (Desingularization.LogResolution.CharZeroEmbeddedResolution.tuningExponent m) := by
  apply Desingularization.LogResolution.CharZeroEmbeddedResolution.isMaxContactInvariant_of_mul_le
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.maxContactIdeal_eq_derivIdealSheafIterate, Desingularization.LogResolution.CharZeroEmbeddedResolution.balancedTunedSheaf_eq]
  exact htf.derivIdealSheafIter_mul_derivIdealSheaf_le_tunedSheaf k X p I m hm hmax
    (Desingularization.LogResolution.CharZeroEmbeddedResolution.tuningExponent m) (Desingularization.LogResolution.CharZeroEmbeddedResolution.one_le_tuningExponent m)

theorem isMaxContactInvariantBalancedTuned_of_tunedSheafProperties (htf : TunedSheafProperties.{u}) :
    BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned.{u} := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationBaseChange.IsMaxContactInvariantBalancedTuned
  intros
  apply isMaxContactInvariant_balancedTunedSheaf htf
  all_goals assumption

theorem isAdmissible_withBoundary_ker_of_isSmoothDivisor (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : IsSmoothDivisor T.structMap (Scheme.Hom.ker e)) :
    (T.withBoundary [Scheme.Hom.ker e]).IsAdmissible := by
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsnc : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition T.structMap [Scheme.Hom.ker e] :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.inStrictNormalCrossingPosition_singleton_of_isSmoothDivisor T.structMap (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem removeUnitIdeals_eq_nontrivialPart {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.removeUnitIdeals L = Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart L := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.removeUnitIdeals Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem smoothPullbackTriple_eq_pullbackWithNontrivialBoundary (S : Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple S q = Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary
  rw [removeUnitIdeals_eq_nontrivialPart]
  rfl

theorem separateBoundary_pullback_of_smooth (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) :
    MaxContactFunctoriality.LoopCompatibleWithSmoothPullback hinv P A := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.LoopCompatibleWithSmoothPullback
  intro hMaxContact hin hMC hAdm hmono B hspec hshift T T' hPdimT hPdimOther S hV hO hdimS H hH hHsnc hBoundaryNeTop
    X' q hsm hV' hdim' hH' hH'snc
  have : AlgebraicGeometry.Smooth q := hsm
  have heq : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple S q = Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q :=
    smoothPullbackTriple_eq_pullbackWithNontrivialBoundary S q
  have hV2 : (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).IsAdmissible := by
    rw [← heq]; exact hV'
  have hdim2 : (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).krullDimSucc ≤ T'.krullDimSucc := by
    rw [← heq]; exact hdim'
  have hH2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).structMap],
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsMaxContactHypersurface (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).base
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).structMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).ideal
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).mult (H.comap q) := by
    intro inst
    have hft2 : AlgebraicGeometry.LocallyOfFiniteType
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple S q).structMap := inst
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isMaxContactHypersurface_of_triple_eq heq.symm inst hft2
      (H.comap q) (H.comap q) HEq.rfl hH'
  have hH2snc : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q).structMap
      [H.comap q] :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.inStrictNormalCrossingPosition_of_triple_eq heq.symm [H.comap q] [H.comap q]
      HEq.rfl hH'snc
  have hIsPullbackBlowupSeq := Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isPullbackBlowupSequence_reduceAlongHypersurface_lowerDimensionalFamily.{u, u} hMaxContact
    hin hMC hAdm hinv P hmono A B hspec hshift T T' hPdimT hPdimOther S hV hO hdimS hBoundaryNeTop H hH hHsnc q hV2
    hdim2 hH2 hH2snc
  have hstep : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.reduceAlongHypersurface hinv T'
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.lowerDimensionalFamily A T')
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple S q) (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups
      = (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.reduceAlongHypersurface hinv T' (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.lowerDimensionalFamily A T')
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.NontrivialBoundary.pullbackWithNontrivialBoundary S q) (H.comap q)).toMarkedSequenceOfBlowups.toSequenceOfBlowups :=
    eq_of_heq (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.reduceAlongHypersurface_toSequenceOfBlowups_heq hinv T'
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.lowerDimensionalFamily A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence q z
    (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.reduceAlongHypersurface hinv T (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.lowerDimensionalFamily A T) S
      H).toMarkedSequenceOfBlowups.toSequenceOfBlowups) hstep) hIsPullbackBlowupSeq

theorem orderReductionHypotheses : OrderReduction.OrderReductionHypotheses.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.existsMaxContactControlledTransforms.{u}
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.projectionToBase_mem_orderAtLeastLocus_of_mem_center
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.isBalanced_comap_of_smooth
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.krullDimSucc_le_of_etale f hdim
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.isLocallyNoetherian_schemeAt
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.blowupLiftEqOnControlledTransform.{u}
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.le_of_support_subset_of_smooth
  · exact maxContactHypersurfacesEtaleEquivalent.{u}
  · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionCorrectness.isStrictPullback_of_isPullback_of_center_nonempty
  · intro T hV Y q h hsm hqc hq
    have : AlgebraicGeometry.Smooth h := hsm
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact MarkedIdealWithBoundary.isAdmissible_pullbackAlong_of_smooth T hV Y q h hq

theorem maxContactCoverProperties : MaxContactCoverProperties.{u} :=
  Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReduction.maxContactCoverProperties_of_tunedSheafProperties.{u} tunedSheafProperties.{u} Desingularization.LogResolution.CharZeroEmbeddedResolution.dimensionNonincreasingAlongBlowups.{u}
    validPullbackAlongSmooth.{u}

theorem isBaseChangeInherited (P : ℕ → Prop) : IsBaseChangeInherited.{u} P := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.IsBaseChangeInherited
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨MarkedIdealWithBoundary.isAdmissible_baseChange T hV L f, ?_, ?_, ?_⟩
  · rw [MarkedIdealWithBoundary.dim_baseChange T hV L f]
    exact hP
  · intro y
    have hsm : AlgebraicGeometry.Smooth T.structMap := by
      cases hV
      assumption
    have := hsm
    have key := Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAt_comap_fieldBaseChange (k := T.base) (L := L) T.structMap
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact isBalanced_baseChange T hV L f hft (hB _)

theorem coverSequenceProperties_of_isBoundaryDivisorReduction (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L) :
    MaxContactFunctoriality.CoverSequenceProperties hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have hMaxContact : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hin : OrderReduction.OrderReductionHypotheses.{u} := orderReductionHypotheses
  have hopen : ∀ (k : Type u) [Field k], Desingularization.LogResolution.CharZeroEmbeddedResolution.OpenImmersionStability k :=
    fun k inst => @Desingularization.LogResolution.CharZeroEmbeddedResolution.openImmersionStability k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.center_coverMarkedBlowupData_ne_top hMaxContact hinv (fun d => d ≤ n) hmono A L
      hdiv T h i hi
  · intro T h hmult i hi
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.orderCertificate_coverMarkedBlowupData_of_mult_eq_one hMaxContact hopen hinv
      (fun d => d ≤ n) hmono A L hdiv T h hmult i hi
  · intro T h
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverDescent.exists_isStrictPullback_coverMarkedSequence hMaxContact hin hinv
      (fun d => d ≤ n) hmono A L hdiv
      (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u}) maxContactHypersurfaceSmoothPullback.{u} T h
  · intro T h hbd hmult Y q e hei _hq hD J _hJv hJ
    have : AlgebraicGeometry.IsClosedImmersion e := hei
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.isStrictPullbackBlowupSeq_coverMarkedBlowupData_of_isSmoothDivisor hMaxContact hin hinv
      (fun d => d ≤ n) hmono A L hdiv T h hbd hmult e hD J hJ
      (isAdmissible_withBoundary_ker_of_isSmoothDivisor T h.valid e hD)
  · intro T h
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.orderAtLeastLocus_coverMarkedBlowupData_eq_empty hMaxContact hinv (fun d => d ≤ n) hmono
      A L hdiv T h

theorem markingDescends (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop)
    (A : ℕ → PrincipalizationAssignment.{u}) :
    MaxContactFunctoriality.MarkingDescends hinv P A := by
  unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.MarkingDescends
  intro T h d hd
  have hv : T.IsAdmissible := h.valid
  have hcz : CharZero T.base := by
    cases hv
    assumption
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hv
    assumption
  have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hv.locallyOfFiniteType
  have hsurj : AlgebraicGeometry.Surjective (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap T hv) :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
  have hoi : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.IsLocalIsomorphism
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap T hv) :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactOpenCover.isLocalIsomorphism_coverMap T hv
  have hmult : 1 ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.tunedMult T := Desingularization.LogResolution.CharZeroEmbeddedResolution.one_le_tuningExponent T.mult
  have hMaxContact : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hlev := Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocallyNoetherian_schemeAt_coverBlowupSequence hinv A hMaxContact T h d hd
  have hmax : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxOrderEq T.ideal T.mult :=
    ⟨(Desingularization.LogResolution.CharZeroEmbeddedResolution.orderLE_iff T.ideal T.mult).2 h.orderLE, h.coSupport_nonempty⟩
  have key := Desingularization.LogResolution.CharZeroEmbeddedResolution.isMarked_balancedTunedIdeal_of_isStrictPullbackBlowupSeq hinv P A T h hoi hmult d hd hlev.1 hlev.2
    (fun D i hi =>
      Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h d D i hi)
  have htuned : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.balancedTunedIdeal T hv
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.balancedTunedSheaf T.base T.structMap T.ideal T.mult :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.balancedTunedIdeal_eq_balancedTunedSheaf T hv
  have htm : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.tunedMult T = Desingularization.LogResolution.CharZeroEmbeddedResolution.tuningExponent T.mult := rfl
  have key2 : d.IsMarked T.structMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.balancedTunedSheaf T.base T.structMap T.ideal T.mult)
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.tuningExponent T.mult) T.boundary := by
    rw [← htuned, ← htm]
    exact key
  exact ((tunedSheafProperties.{u}.isMarked_tuned_iff T.base T.scheme T.structMap T.ideal T.mult
    hv.one_le_mult hmax T.boundary d).1).mpr key2

private theorem coverFaithfullyFlat (P : ℕ → Prop) :
    MaxContactFunctoriality.CoverFaithfullyFlat.{u} P := by
  intro T h
  exact ⟨MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h,
    MaxContactFunctoriality.coverMap_flat T h⟩

private theorem pullback_snd_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem pullback_fst_of_isStableUnderBaseChange
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem isStrictPullbackBlowupSeq_maxContact_baseChange
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : T.krullDimSucc ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E')
    (hV' : ((T.baseChange K f).withBoundary E').IsAdmissible)
    (hP' : ((T.baseChange K f).withBoundary E').krullDimSucc ≤ n) :
    IsStrictPullbackBlowupSeq (pullback.fst T.structMap (specMapOfFieldHom T.base K f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChange K f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hcz : CharZero T.base := f.charZero
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hflat0 : AlgebraicGeometry.Flat (specMapOfFieldHom T.base K f) := inferInstance
  have hflat : AlgebraicGeometry.Flat
      (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) :=
    pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Flat.{u}) _ _ hflat0
  have hordS : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        = orderAt T.ideal ((pullback.fst T.structMap (specMapOfFieldHom T.base K f)) x) :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAt_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal
  have hcsS : orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
      ((T.baseChange K f).withBoundary E').mult
      = (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) ⁻¹' orderAtLeastLocus T.ideal T.mult :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus_comap_fieldBaseChange T.structMap (CommRingCat.ofHom f) T.ideal T.mult
  have hordBound : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        ≤ ((((T.baseChange K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hordS x]
    exact hO _
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hempS : orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult = ∅ := by
      rw [hcsS, hemp]
      exact Set.preimage_empty
    refine Desingularization.LogResolution.CharZeroEmbeddedResolution.IsStrictPullbackBlowupSeq.of_length_zero _ _ _ ?_ ?_
    · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.baseChange K f).withBoundary E') hV' hP' hordBound hempS
    · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
    have hneS : (orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
        ((T.baseChange K f).withBoundary E').mult).Nonempty := by
      rw [hcsS]
      exact Set.Nonempty.preimage hne
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.surjective_baseChange_fst T K f).1
    have hypS : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((T.baseChange K f).withBoundary E') := ⟨hP', hordBound, hneS, hV'⟩
    have htrimv : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).IsAdmissible := forall_isAdmissible_dropTrivialBoundary.{u} T hV
    have hyptrim : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) :=
      hyp.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}
    have htrEq : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary ((T.baseChange K f).withBoundary E')
        = (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f) :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundary_withBoundary_baseChange T K f E' hE
    have hypA : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) := by
      rw [← htrEq]
      exact hypS.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}
    have hA'v : ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)).IsAdmissible := hypA.valid
    have hDv : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
        ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).IsAdmissible :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hypA
    have hcoverAdm : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).IsAdmissible :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hyptrim
    have hCbcv : ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).IsAdmissible :=
      MarkedIdealWithBoundary.isAdmissible_baseChange _ hcoverAdm K
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))
    have hnD : AlgebraicGeometry.IsNoetherian
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
          ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).scheme := hDv.isNoetherian
    have hnC : AlgebraicGeometry.IsNoetherian
        ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := hCbcv.isNoetherian
    have hqcCover : AlgebraicGeometry.QuasiCompact
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
          ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v) := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥(Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
            ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcCbc : AlgebraicGeometry.QuasiCompact
        ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).structMap := by
      constructor
      intro U hU hU2
      have hns : TopologicalSpace.NoetherianSpace
          ↥((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
              htrimv).baseChange K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hqcSnd : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
            ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        hqcCover
    have hetSnd : AlgebraicGeometry.Etale
        (pullback.snd
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
            ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))) :=
      pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have hdimChart : ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        htrimv).baseChange K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseFieldHom (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f))).krullDimSucc ≤ (T.baseChange K f).krullDimSucc := by
      rw [MarkedIdealWithBoundary.dim_baseChange _ hcoverAdm, MarkedIdealWithBoundary.dim_baseChange T hV]
      have h1 := Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactOpenCover.krullDimSucc_coverTriple_scheme_le_dim (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv
      rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary_dim] at h1
      exact h1
    have hdimQ := Desingularization.LogResolution.CharZeroEmbeddedResolution.krullDimSucc_le_of_etale
      (pullback.snd
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
          ((Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).baseChange K
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)) hA'v)
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.coverBaseChangeMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv K
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.dropTrivialBoundaryBaseFieldHom T K f)))
      hCbcv.topologicalKrullDim_lt_top
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.isStrictPullbackBlowupSeq_baseChange_withBoundary
      maxContactCoverProperties orderReductionHypotheses (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u})
      maxContactHypersurfaceSmoothPullback.{u} derivIdealSheafIterate_comm_baseChange.{u} validBaseChange.{u} orderAtBaseChangeEq.{u}
      Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.maxContactHypersurfaceBaseChange.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L hdiv (isBaseChangeInherited (fun d => d ≤ n))
      (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
      (coverFaithfullyFlat (fun d => d ≤ n)) forall_isAdmissible_dropTrivialBoundary.{u} forall_isMarked_of_isMarked_dropTrivialBoundary.{u}
      T hV hP hO K f E' hE hV' hP' hdimChart
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcCbc)
      (le_trans hdimQ hdimChart)

private theorem center_maxContact_ne_top
    (hinv : ComapIsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → PrincipalizationAssignment.{u})
    (hsf : MaxContactFunctoriality.CoverSequenceProperties hinv P A)
    (hmd : MaxContactFunctoriality.MarkingDescends hinv P A)
    (S : MarkedIdealWithBoundary.{u}) (hS : MaxContactFunctoriality.OrderReductionHypotheses P S) :
    ∀ i < (MaxContactFunctoriality.maxContactPrincipalization hinv A S).toSequenceOfBlowups.length,
      (MaxContactFunctoriality.maxContactPrincipalization hinv A S).toSequenceOfBlowups.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hsf hmd forall_isAdmissible_dropTrivialBoundary.{u}
      forall_isMarked_of_isMarked_dropTrivialBoundary.{u} S hS
  rw [heq]
  exact hpb.center_ne_top_of_forall_center_ne_top
    (hsf.center_ne_top _ (hS.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}))

theorem maxContact_baseChange_isPullbackBlowupSequence
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : T.krullDimSucc ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange K f).scheme.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.baseChange K f).boundary E')
    (hV' : ((T.baseChange K f).withBoundary E').IsAdmissible)
    (hP' : ((T.baseChange K f).withBoundary E').krullDimSucc ≤ n)
    (hO' : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackBlowupSequence (pullback.fst T.structMap (specMapOfFieldHom T.base K f))
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChange K f).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hstrict := isStrictPullbackBlowupSeq_maxContact_baseChange hinv n A L hdiv T hV hP hO K f
    E' hE hV' hP'
  have hmult : ((T.baseChange K f).withBoundary E').mult = T.mult := by
    rw [MarkedIdealWithBoundary.withBoundary_mult, MarkedIdealWithBoundary.baseChange_mult]
  have hideal : ((T.baseChange K f).withBoundary E').ideal
      = T.ideal.comap (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) := by
    rw [MarkedIdealWithBoundary.withBoundary_ideal, MarkedIdealWithBoundary.baseChange_ideal]
  have hO2 : ∀ x : ↥((T.baseChange K f).withBoundary E').scheme,
      orderAt ((T.baseChange K f).withBoundary E').ideal x
        ≤ ((((T.baseChange K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmult]
    exact hO' x
  by_cases hemp : Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus ((T.baseChange K f).withBoundary E').ideal
      ((T.baseChange K f).withBoundary E').mult = ∅
  · have hlen' : (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.baseChange K f).withBoundary E')).length = 0 :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.baseChange K f).withBoundary E') hV' hP' hO2 hemp
    have hemp2 : Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus
        (T.ideal.comap (pullback.fst T.structMap (specMapOfFieldHom T.base K f))) T.mult = ∅ := by
      rw [hideal, hmult] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionFieldBaseChange.surjective_baseChange_fst T K f
    have hempT : Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus T.ideal T.mult = ∅ :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus_eq_empty_of_comap_eq_empty
        (pullback.fst T.structMap (specMapOfFieldHom T.base K f)) T.ideal T.mult hemp2
    have hlen : (MaxContactFunctoriality.maxContactPrincipalization hinv A T).length = 0 :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A T hV hP hO
        hempT
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.isPullback_of_length_eq_zero_of_length_eq_zero _ _ _ hlen' hlen
  · have hhyp' : MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
        ((T.baseChange K f).withBoundary E') :=
      ⟨hP', hO2, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := center_maxContact_ne_top hinv (fun d => d ≤ n) A
      (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
      ((T.baseChange K f).withBoundary E') hhyp'
    exact (hstrict.isPullbackSequenceOfBlowups_withoutIsoBlowups).of_isomorphic
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.withoutIsoBlowups_isomorphic_self _ hct)

private theorem nontrivialPart_idem {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart (Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart L)
      = Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart L := by
  simp [Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.nontrivialPart, List.filter_filter]

private theorem sameNontrivialBoundary_removeUnitIdeals {X : Scheme.{u}} (L : List X.IdealSheafData) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.SameNontrivialBoundary (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.removeUnitIdeals L) L := by
  rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.sameNontrivialBoundary_iff, removeUnitIdeals_eq_nontrivialPart]
  exact nontrivialPart_idem L

private theorem isAdmissible_withBoundary_of_sameNontrivialBoundary (S : Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.withBoundary E).IsAdmissible)
    (hsame : Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.SameNontrivialBoundary F E) :
    (S.withBoundary F).IsAdmissible := by
  have hEF : Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.SameNontrivialBoundary E F := hsame.symm
  have h2 : ((S.withBoundary E).withBoundary F).IsAdmissible := by
    apply Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.validOfSameNontrivialBoundary <;> assumption
  exact h2

theorem maxContact_isPullback_of_smooth_of_orderAt_le_mult
    (hinv : ComapIsoInvariance.{u}) (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u})
    (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A)
    (T : MarkedIdealWithBoundary.{u}) (hV : T.IsAdmissible) (hP : T.krullDimSucc ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structMap = q)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y q h).boundary E')
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').IsAdmissible)
    (hP' : ((T.pullbackAlong Y q h).withBoundary E').krullDimSucc ≤ n)
    (hO' : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    IsPullbackBlowupSequence h
      (MaxContactFunctoriality.maxContactPrincipalization hinv A
        ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups
      (MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hsm : AlgebraicGeometry.Smooth T.structMap := by
    cases hV
    assumption
  have hflat : AlgebraicGeometry.Flat h := inferInstance
  have hidS : ((T.pullbackAlong Y q h).withBoundary E').ideal = T.ideal.comap h :=
    (Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.withBoundary_ideal (T.pullbackAlong Y q h) E').trans
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.pullbackAlong_ideal T Y q h)
  have hmultS : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult :=
    (Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.withBoundary_mult (T.pullbackAlong Y q h) E').trans
      (Desingularization.LogResolution.CharZeroEmbeddedResolution.MarkedIdealWithBoundary.pullbackAlong_mult T Y q h)
  have hordBound : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y q h).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hmultS]
    exact hO' x
  have hvan : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.TrivialOnEmptyOrderLocus hinv (fun d => d ≤ n) A := by
    unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.TrivialOnEmptyOrderLocus
    intros
    apply Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isPullback_of_orderAtLeastLocus_comap_eq_empty hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : orderAtLeastLocus T.ideal T.mult = ∅
  · have hempS : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
        ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
      rw [hidS, hmultS]
      exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.orderAtLeastLocus_comap_eq_empty T hV h hemp
    refine Desingularization.LogResolution.CharZeroEmbeddedResolution.isPullback_of_length_eq_zero_of_length_eq_zero h _ _ ?_ ?_
    · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hordBound hempS
    · exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hne : (orderAtLeastLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
    by_cases hempS : orderAtLeastLocus (T.ideal.comap h) T.mult = ∅
    · have hempS' : orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
        rw [hidS, hmultS]
        exact hempS
      have hz : (MaxContactFunctoriality.maxContactPrincipalization hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).length = 0 :=
        Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A
          ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hordBound hempS'
      exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isPullback_of_orderAtLeastLocus_comap_eq_empty hinv
        (fun d => d ≤ n) A T hyp Y h
        (MaxContactFunctoriality.maxContactPrincipalization hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).toSequenceOfBlowups hz hempS
    · have hneS : (orderAtLeastLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult).Nonempty := by
        rw [hidS, hmultS]
        exact Set.nonempty_iff_ne_empty.mpr hempS
      have _hypS : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          ((T.pullbackAlong Y q h).withBoundary E') := ⟨hP', hordBound, hneS, hV'⟩
      have htrimv : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T).IsAdmissible := forall_isAdmissible_dropTrivialBoundary.{u} T hV
      have hpbv : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E').IsAdmissible := by
        unfold Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback
        exact isAdmissible_withBoundary_of_sameNontrivialBoundary (T.pullbackAlong Y q h) E'
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.removeUnitIdeals E') hV' (sameNontrivialBoundary_removeUnitIdeals E')
      have hyppb : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') :=
        ⟨hP', hordBound, hneS, hpbv⟩
      have hyptrim : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n)
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) := hyp.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}
      have hcoverAdm : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).IsAdmissible :=
        Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hyptrim
      have hPv : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).IsAdmissible :=
        Desingularization.LogResolution.CharZeroEmbeddedResolution.BoundarySeparationByMaxContact.isAdmissible_coverTriple maxContactCoverProperties (fun d => d ≤ n) _ hyppb
      have hnC : AlgebraicGeometry.IsNoetherian
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).scheme := hcoverAdm.isNoetherian
      have hnP : AlgebraicGeometry.IsNoetherian
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).scheme :=
        hPv.isNoetherian
      have hnPt : AlgebraicGeometry.IsNoetherian
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.chosenCoverData
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).disjointUnion :=
        hPv.isNoetherian
      have hlnPt : AlgebraicGeometry.IsLocallyNoetherian
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.chosenCoverData
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).disjointUnion :=
        inferInstance
      have hqcStruct : AlgebraicGeometry.QuasiCompact
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).structMap := by
        constructor
        intro U hU hU2
        have hns : TopologicalSpace.NoetherianSpace
            ↥(Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcf : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h) := by
        constructor
        intro U hU hU2
        have hns : TopologicalSpace.NoetherianSpace
            ↥(Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverTriple
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hqcSnd : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
                (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
        pullback_snd_of_isStableUnderBaseChange (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          hqcf
      have hetFst : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
                (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
        pullback_fst_of_isStableUnderBaseChange (P := @AlgebraicGeometry.Etale.{u}) _ _
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.etale_coverMap_of_isAdmissible (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv)
      have hdimQ := Desingularization.LogResolution.CharZeroEmbeddedResolution.krullDimSucc_le_of_etale
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
          (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv))
        hPv.topologicalKrullDim_lt_top
      have hdimTrim : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E').krullDimSucc
          = (T.pullbackAlong Y q h).krullDimSucc := rfl
      have hdimfp : Desingularization.LogResolution.CharZeroEmbeddedResolution.krullDimSucc
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap
                (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.dropTrivialBoundaryPullback T q h E') hpbv) h)
            (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T) htrimv))
          ≤ (T.pullbackAlong Y q h).krullDimSucc := by
        refine le_trans hdimQ ?_
        refine le_trans (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactOpenCover.krullDimSucc_coverTriple_scheme_le_dim _ hpbv) ?_
        exact le_of_eq hdimTrim
      exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.maxContactPrincipalization_isPullbackBlowupSequence_of_smooth
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L hdiv hshift
        maxContactCoverProperties orderReductionHypotheses (isMaxContactInvariantBalancedTuned_of_tunedSheafProperties tunedSheafProperties.{u})
        maxContactHypersurfaceSmoothPullback.{u} (separateBoundary_pullback_of_smooth hinv (fun d => d ≤ n) A) hvan
        (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv) (markingDescends hinv (fun d => d ≤ n) A)
        (coverFaithfullyFlat (fun d => d ≤ n)) forall_isAdmissible_dropTrivialBoundary.{u} forall_isMarked_of_isMarked_dropTrivialBoundary.{u}
        T hV hP hO q h hq E' hE hV' hP' htrimv hpbv
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hqcSnd hqcStruct)
        hdimfp

theorem descentProperties_of_isBoundaryDivisorReduction (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L : PrincipalizationAssignment.{u})
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A) :
    MaxContactFunctoriality.DescentHypotheses hinv (fun d => d ≤ n) A L := by
  have hMaxContact : MaxContactCoverProperties.{u} := maxContactCoverProperties
  have hCoverSeq : MaxContactFunctoriality.CoverSequenceProperties hinv (fun d => d ≤ n) A :=
    coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv
  have hmd : MaxContactFunctoriality.MarkingDescends hinv (fun d => d ≤ n) A :=
    markingDescends hinv (fun d => d ≤ n) A
  refine ⟨tunedSheafProperties.{u}.isMarked_tuned_iff, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k hfk W' W p g hg hsurj N μ Mem Z hcert
    exact @Desingularization.LogResolution.CharZeroEmbeddedResolution.orderCertificate_of_comap_of_isLocalIsomorphism (fun K inst => @Desingularization.LogResolution.CharZeroEmbeddedResolution.openImmersionStability K inst)
      orderCertificateLocalToGlobal.{u} k hfk W W' p g hg hsurj N μ Mem Z hcert
  · intro T hV hP hO K hfK hcK f E' hE hV' hP' hO'
    exact @maxContact_baseChange_isPullbackBlowupSequence hinv n A L hdiv T hV hP hO K hfK hcK f E'
      hE hV' hP' hO'
  · intro T hV hP hO K hfK hcK f E' hE hV' hP' _hO'
    exact @isStrictPullbackBlowupSeq_maxContact_baseChange hinv n A L hdiv T hV hP hO K hfK hcK f
      E' hE hV' hP'
  · intro T h db D i hi
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h db D i hi
  · intro T h db hd
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocallyNoetherian_schemeAt_coverBlowupSequence hinv A hMaxContact T h db hd
  · intro T h db hd
    have hv : T.IsAdmissible := h.valid
    have hcz : CharZero T.base := by
      cases hv
      assumption
    have hsm : AlgebraicGeometry.Smooth T.structMap := by
      cases hv
      assumption
    have hlft : AlgebraicGeometry.LocallyOfFiniteType T.structMap := hv.locallyOfFiniteType
    have hsurj : AlgebraicGeometry.Surjective (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap T hv) :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
    have hoi : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.IsLocalIsomorphism
        (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.coverMap T hv) :=
      Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactOpenCover.isLocalIsomorphism_coverMap T hv
    have hmult : 1 ≤ Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactCoverData.tunedMult T := Desingularization.LogResolution.CharZeroEmbeddedResolution.one_le_tuningExponent T.mult
    have hlev := Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocallyNoetherian_schemeAt_coverBlowupSequence hinv A hMaxContact T h db hd
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.isMarked_balancedTunedIdeal_of_isStrictPullbackBlowupSeq hinv (fun d => d ≤ n) A T h hoi hmult db hd hlev.1 hlev.2
      (fun D i hi =>
        Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isLocalIsomorphism_map_coverBlowupSequence hinv A T h db D i hi)
  · intro T hV db I m hm
    exact isMarked_of_isMarked_dropTrivialBoundary T hV db I m hm
  · intro T hV hO s i hi x
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.orderAt_sequenceOfBlowups_ideal_le_mult hMaxContact T hV hO s i hi x
  · intro T hV hP hO Y q g hsmg hq E' hE hV' hP' hO'
    exact @maxContact_isPullback_of_smooth_of_orderAt_le_mult hinv n A L hdiv hshift T hV hP hO Y q g hsmg
      hq E' hE hV' hP' hO'
  · intro T hV hP hO Y q g hsmg hsjg hq E' hE hV' hP' hO'
    have hpb := @maxContact_isPullback_of_smooth_of_orderAt_le_mult hinv n A L hdiv hshift T hV hP hO Y q g
      hsmg hq E' hE hV' hP' hO'
    refine @Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence.isStrictPullback_of_surjective _ _ _ hsjg _ _ hpb ?_
    intro i hi
    by_cases hemp : Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus T.ideal T.mult = ∅
    · exfalso
      have hlen : (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.maxContactPrincipalization hinv A T).toSequenceOfBlowups.length = 0 :=
        Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.length_eq_zero_of_orderAtLeastLocus_eq_empty hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have hne : (Desingularization.LogResolution.CharZeroEmbeddedResolution.orderAtLeastLocus T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.OrderReductionHypotheses (fun d => d ≤ n) T := ⟨hP, hO, hne, hV⟩
      obtain ⟨dd, hdd, heq⟩ :=
        Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.exists_isStrictPullback_cover_dropTrivialBoundary hCoverSeq hmd forall_isAdmissible_dropTrivialBoundary.{u}
          forall_isMarked_of_isMarked_dropTrivialBoundary.{u} T hyp
      rw [heq] at hi ⊢
      refine hdd.center_ne_top_of_forall_center_ne_top ?_ i hi
      intro l hl
      exact hCoverSeq.center_ne_top (Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactReduction.dropTrivialBoundary T)
        (hyp.of_dropTrivialBoundaryAdmissible forall_isAdmissible_dropTrivialBoundary.{u}) l hl
  · intro T h
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.coverMap_flat T h
  · intro T h
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.coverMap_surjective tunedSheafProperties.{u} T h
  · intro T hV Y q e hei hq J hJ ε hε
    exact @Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isAdmissible_and_dim_eq_withSchemeIdealBoundary_ker T hV Y q e hei hq J hJ ε hε
  · intro T hv hm
    exact Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.balancedTunedIdeal_eq_of_mult_eq_one T hv hm
  · exact forall_isAdmissible_dropTrivialBoundary.{u}
  · intro T hV _hbd Y q e hei _hq hD
    exact @isAdmissible_withBoundary_ker_of_isSmoothDivisor T hV Y e hei hD

theorem isOrderReduction_maxContact_of_isBoundaryPositionInvariant (hinv : ComapIsoInvariance.{u}) (n : ℕ)
    (A : ℕ → PrincipalizationAssignment.{u}) (L L' : PrincipalizationAssignment.{u})
    (hlow : IsMaxOrderReduction (fun d => d < n) L L')
    (hdiv : ∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L)
    (hshift : IsBoundaryPositionInvariant (fun d => d ≤ n) A) :
    IsOrderReduction (fun d => d ≤ n) (MaxContactFunctoriality.maxContactPrincipalization hinv A) L :=
  Desingularization.LogResolution.CharZeroEmbeddedResolution.MaxContactFunctoriality.isOrderReduction_maxContact_dim_le_of_descentHypotheses hinv n A L L' hlow hdiv
    (coverSequenceProperties_of_isBoundaryDivisorReduction hinv n A L hdiv)
    (descentProperties_of_isBoundaryDivisorReduction hinv n A L hdiv hshift)

theorem isOrderReduction_orderFamily_of_strictTransformIsBlowup
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}) :
    ∀ (n : ℕ) (A : ℕ → PrincipalizationAssignment.{u}) (L L' : PrincipalizationAssignment.{u}),
      IsMaxOrderReduction (fun d => d < n) L L' →
      (∀ j : ℕ, IsBoundaryDivisorReduction (fun d => d ≤ n) j (A j) L) →
      IsBoundaryPositionInvariant (fun d => d ≤ n) A →
      IsOrderReduction (fun d => d ≤ n) ((canonicalAlgorithmRules hres).orderFamily A) L := by
  intro n A L L' hlow hdiv hshift
  have h : IsOrderReduction (fun d => d ≤ n)
      (MaxContactFunctoriality.maxContactPrincipalization comapIsoInvariance.{u} A) L :=
    isOrderReduction_maxContact_of_isBoundaryPositionInvariant comapIsoInvariance.{u} n A L L' hlow hdiv hshift
  have heq : (canonicalAlgorithmRules hres).orderFamily A
      = MaxContactFunctoriality.maxContactPrincipalization comapIsoInvariance.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

end Desingularization.LogResolution.CharZeroEmbeddedResolution.OrderReductionProperties
