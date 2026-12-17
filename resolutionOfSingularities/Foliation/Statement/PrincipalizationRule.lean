import Mathlib
import ResolutionCharZero.StatementExtra
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import Foliation.Statement.EquivariantResolutionHypothesis

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace Foliation.Statement

open Hironaka Statement

structure BlowupSeqWithDivisors {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) where

  seq : BlowupSeq X

  divisors : List seq.top.IdealSheafData

abbrev PrincipalizationRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData), Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I → BlowupSeqWithDivisors p

def FiniteSubsetsInAffines {X : Scheme.{u}} (s : BlowupSeq X) : Prop :=
  ∀ (U : X.affineOpens) (T : Set s.top), T.Finite → (∀ t ∈ T, s.topMap.base t ∈ U.1) →
    ∃ V : s.top.affineOpens, T ⊆ (V.1 : Set s.top)

def ResolutionRuleFiniteSubsetsInAffines (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X], FiniteSubsetsInAffines (R k X f)

namespace BlowupSeqWithDivisors

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

structure IsPrincipalization (S : BlowupSeqWithDivisors p) (I : X.IdealSheafData) : Prop where

  center_support_nonempty : ∀ i, i < S.seq.length → ((S.seq.center i).support : Set (S.seq.obj i)).Nonempty

  divisor_ne_top : ∀ D ∈ S.divisors, D ≠ ⊤

  centersOver : S.seq.CentersOver (I.support : Set X)

  smooth : Smooth (S.seq.topMap ≫ p)

  proper : IsProper S.seq.topMap

  isIso_restrict_compl_support : IsIso (morphismRestrict S.seq.topMap I.support.compl)

  dense_preimage_compl_support : Dense (S.seq.topMap.base ⁻¹' (I.support.compl : Set X))

  isEffectiveCartier : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap S.seq.topMap)

  snc : IsSNCPosition (S.seq.topMap ≫ p) S.divisors

  finiteSubsetsInAffines : FiniteSubsetsInAffines S.seq

  preimage_support_eq_iUnion : S.seq.topMap.base ⁻¹' (I.support : Set X) = ⋃ D ∈ S.divisors, (D.support : Set S.seq.top)

def DerivationLifts (S : BlowupSeqWithDivisors p) (θ : SchemeDerivation k X p) : Prop :=
  ∃ θ' : SchemeDerivation k S.seq.top (S.seq.topMap ≫ p), θ'.IsLift S.seq.topMap θ ∧ ∀ D ∈ S.divisors, θ'.Preserves D

end BlowupSeqWithDivisors

open Classical in

def IsPullbackOutput {k : Type u} [Field k] {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {p' : X' ⟶ Spec (CommRingCat.of k)} (φ : X' ⟶ X) (S' : BlowupSeqWithDivisors p') (S : BlowupSeqWithDivisors p) : Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ S'.seq.length →
      @CategoryTheory.Iso Scheme.{u} _ (S'.seq.obj i) (pullback φ (S.seq.structMap (r i))))
    (hr : r S'.seq.length = S.seq.length),
    (∀ i, i < S'.seq.length → r i < S.seq.length) ∧
    (∀ i j, j ≤ S'.seq.length → i < j → r i < r j) ∧
    (∀ i, i < S.seq.length →
      ((∃ x, x ∈ ((S.seq.center i).comap (pullback.snd φ (S.seq.structMap i))).support) ↔
        ∃ j, j < S'.seq.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ S'.seq.length,
      (e i hi).hom ≫ pullback.fst φ (S.seq.structMap (r i)) = S'.seq.structMap i) ∧
    (∀ i, ∀ hi : i < S'.seq.length, ∀ hr' : r i ≤ r (i + 1),
      S'.seq.blowupMap i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ S.seq.pullbackMap φ hr') ∧
    (∀ i, ∀ hi : i < S'.seq.length,
      S'.seq.center i
        = (S.seq.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (S.seq.structMap (r i)))) ∧
    S'.divisors = (S.divisors.map fun D => D.comap
        ((e S'.seq.length le_rfl).hom ≫ pullback.snd φ (S.seq.structMap (r S'.seq.length)) ≫ S.seq.down hr.ge)).filter
      (fun D => decide (D ≠ ⊤))

structure IsGoodPrincipalizationRule (R : PrincipalizationRule.{u}) : Prop where

  isPrincipalization : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I), (R k X p I hI).IsPrincipalization I

  pullback_etale : ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    [Smooth p'] [LocallyOfFiniteType p'] [QuasiCompact p']
    (φ : X' ⟶ X) [Etale φ], φ ≫ p = p' →
    ∀ (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (hI' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap φ)),
      IsPullbackOutput φ (R k X' p' (I.comap φ) hI') (R k X p I hI)

  derivationLifts : ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    (I : X.IdealSheafData) (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (θ : SchemeDerivation k X p),
    θ.Preserves I → (R k X p I hI).DerivationLifts θ

def ExistsGoodPrincipalizationRule : Prop := ∃ R : PrincipalizationRule.{u}, IsGoodPrincipalizationRule R

theorem IsPullbackOutput.toIsPullbackSeq {k : Type u} [Field k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)} {φ : X' ⟶ X}
    {S' : BlowupSeqWithDivisors p'} {S : BlowupSeqWithDivisors p} (h : IsPullbackOutput φ S' S) : IsPullbackSeq φ S'.seq S.seq := by
  obtain ⟨r, e, hr, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨r, e, h1, h2, hr, h3, h4, h5, h6⟩

theorem ne_top_iff_support_nonempty {X : Scheme.{u}} (D : X.IdealSheafData) :
    D ≠ ⊤ ↔ (D.support : Set X).Nonempty := by
  rw [ne_eq, ← Scheme.IdealSheafData.support_eq_bot_iff (I := D), Set.nonempty_iff_ne_empty, ne_eq, not_iff_not]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    ext1
    exact h

open Classical in

theorem IsPullbackOutput.exists_top {k : Type u} [Field k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)} {φ : X' ⟶ X}
    {S' : BlowupSeqWithDivisors p'} {S : BlowupSeqWithDivisors p} (h : IsPullbackOutput φ S' S) :
    ∃ q : S'.seq.top ⟶ S.seq.top, q ≫ S.seq.topMap = S'.seq.topMap ≫ φ ∧
      S'.divisors = (S.divisors.map fun D => D.comap q).filter (fun D => decide (D ≠ ⊤)) := by
  obtain ⟨r, e, hr, -, -, -, h4, -, -, h7⟩ := h
  refine ⟨_, ?_, h7⟩
  have h1 := S.seq.structMap_down hr.ge
  have h2 := h4 S'.seq.length le_rfl
  unfold BlowupSeq.topMap
  rw [Category.assoc, Category.assoc, h1, ← pullback.condition, ← Category.assoc, h2]

theorem isEffectiveCartier_top (X : Scheme.{u}) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hU, hxU, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (show x ∈ (⊤ : X.Opens) from trivial)
  refine ⟨⟨U, hU⟩, 1, hxU, one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  rfl

theorem zero_preserves {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) : (SchemeDerivation.zero k X p).Preserves I :=
  fun _ _ _ => Ideal.zero_mem _

theorem strictTransform_eq_top_of_support_subset {X' X : Scheme.{u}} (f : X' ⟶ X) {Z J : X.IdealSheafData}
    (h : (J.support : Set X) ⊆ Z.support) : Desingularization.Blowup.strictTransform f Z J = ⊤ := by
  rw [Desingularization.Blowup.strictTransform_eq_ker]
  have : IsEmpty (Desingularization.Blowup.strictTransformOpens f Z J).toScheme := by
    refine ⟨fun y => ?_⟩
    have hy : ((J.comap f).subschemeι.base y.1) ∈ ((Z.comap f).support.compl : Set X') := y.2
    have hr : ((J.comap f).subschemeι.base y.1) ∈ ((J.comap f).support : Set X') := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨y.1, rfl⟩
    apply hy
    rw [Scheme.IdealSheafData.support_comap] at hr ⊢
    exact h hr
  exact (Scheme.Hom.ker_eq_top_iff_isEmpty _).mpr inferInstance

theorem strictTransform_self_eq_top {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    Desingularization.Blowup.strictTransform f Z Z = ⊤ :=
  strictTransform_eq_top_of_support_subset f subset_rfl

theorem markedSeq_boundary_succ_eq_top_of_support_subset {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : MarkedSeq p I E) (i : ℕ) (hi : i < s.toBlowupSeq.length) (n : ℕ) (hn : n < (s.boundary i).length)
    (hsub : (((s.boundary i)[n]'hn).support : Set ↥(s.toBlowupSeq.obj i)) ⊆
      ((s.toBlowupSeq.center i).support : Set ↥(s.toBlowupSeq.obj i))) :
    (s.boundary (i + 1))[n]? = some ⊤ := by
  rw [s.boundary_succ i hi, List.getElem?_append_left (by simpa using hn), List.getElem?_map,
    List.getElem?_eq_getElem hn]
  simp [strictTransform_eq_top_of_support_subset _ hsub]

theorem resolutionRule_etale_functorial (R : ResolutionRule.{u}) (hR : IsSmoothOfRelDimFunctorial R) (k : Type u) [Field k] [CharZero k]
    (X X' : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    [LocallyOfFiniteType f'] [QuasiCompact f'] [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [Etale φ] (h : φ ≫ f = f') : IsPullbackSeq φ (R k X' f') (R k X f) := by
  have : SmoothOfRelativeDimension 0 φ := by
    rw [← Etale.eq_smoothOfRelativeDimension_zero]; infer_instance
  exact hR k X X' f f' φ 0 h

theorem resolutionRule_openImmersion_functorial (R : ResolutionRule.{u}) (hR : IsSmoothOfRelDimFunctorial R) (k : Type u) [Field k]
    [CharZero k] (X X' : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    [LocallyOfFiniteType f'] [QuasiCompact f'] [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [IsOpenImmersion φ] (h : φ ≫ f = f') : IsPullbackSeq φ (R k X' f') (R k X f) :=
  resolutionRule_etale_functorial R hR k X X' f f' φ h

theorem resolutionRule_properties_of_equivariantResolutionExists (h : EquivariantResolutionExists.{u}) :
    ∃ R : ResolutionRule.{u},
      (∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
        [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        Smooth ((R k X f).topMap ≫ f) ∧ IsProper (R k X f).topMap ∧
        IsIso (morphismRestrict (R k X f).topMap f.smoothLocus)) ∧
      (∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
        (f' : X' ⟶ Spec (CommRingCat.of k))
        [LocallyOfFiniteType f] [QuasiCompact f] [AlgebraicGeometry.IsReduced X]
        [LocallyOfFiniteType f'] [QuasiCompact f'] [AlgebraicGeometry.IsReduced X']
        (φ : X' ⟶ X) [Etale φ], φ ≫ f = f' → IsPullbackSeq φ (R k X' f') (R k X f)) ∧
      IsDerivationEquivariant R := by
  obtain ⟨R, h1, h2, -, h4⟩ := h
  refine ⟨R, fun k _ _ X f _ _ _ => ⟨(h1 k X f).1, (h1 k X f).2.1, (h1 k X f).2.2.1⟩,
    fun k _ _ X X' f f' _ _ _ _ _ _ φ _ hφ => resolutionRule_etale_functorial R h2 k X X' f f' φ hφ, h4⟩

end Foliation.Statement
