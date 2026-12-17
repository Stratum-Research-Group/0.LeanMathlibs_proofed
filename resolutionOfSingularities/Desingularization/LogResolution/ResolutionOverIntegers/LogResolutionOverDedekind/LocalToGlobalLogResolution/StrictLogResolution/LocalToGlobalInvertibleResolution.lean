import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.InvertibleOnStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.LocalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.NonStrictNormalCrossingsLocus

namespace StalkIsoOfRestrictIso

theorem isIso_stalkMap_of_isIso_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [IsIso (f ∣_ U)] (x : X) (hx : x ∈ f ⁻¹ᵁ U) : IsIso (f.stalkMap x) := by
  have e := morphismRestrictStalkMap f U ⟨x, hx⟩
  have h : IsIso ((f ∣_ U).stalkMap ⟨x, hx⟩) :=
    ((isIso_iff_isIso_stalkMap (f ∣_ U)).mp inferInstance).2 _
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff e).mp h

end StalkIsoOfRestrictIso

theorem hasLogResolutionInvertibleOfLocal_of_existsBlowup (hK : ExistsBlowupRemovingPointInvertibleOff.{u}) (hS : VanishingIdealIsInvertibleAtStrictNormalCrossings.{u}) : HasLogResolutionInvertibleOnStrictNormalCrossingsOfLocal.{u} := by
  intro X _ hQE hRed B hsing hint hLoc
  haveI := hRed
  obtain ⟨X₀, π₀, hπ₀⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X (Scheme.IdealSheafData.vanishingIdeal B)
  have hsuppB : ((Scheme.IdealSheafData.vanishingIdeal B).support : Set X) = B := by simp
  have hGopen : IsOpen {x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x} :=
    StrictNormalCrossingsReduction.isOpenStrictNormalCrossingsLocusOfQuasiExcellent X X (𝟙 X) hQE B
  let Phi : Closeds X :=
    ⟨{x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x}ᶜ, hGopen.isClosed_compl⟩
  have hmemPhi : ∀ x : X, x ∉ (Phi : Set X) ↔
      AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x := by
    intro x
    exact Set.notMem_compl_iff
  have hPhiB : (Phi : Set X) ⊆ B := by
    intro x hx
    by_contra hxB
    have hreg : IsRegularLocalRing (X.presheaf.stalk x) := by
      by_contra hr
      exact hxB (hsing hr)
    exact hx (isStrictNormalCrossingsDivisorAt_vanishingIdeal_of_not_mem B x hxB hreg)
  let P : Closeds X → Prop := fun Z => (Z : Set X) ⊆ Phi ∧
    ∃ (J : X.IdealSheafData) (X' : Scheme.{u}) (π : X' ⟶ X),
      (J.support : Set X) ⊆ B ∧ Desingularization.Blowup.IsBlowupAlongIdealSheaf π J ∧
        Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((Scheme.IdealSheafData.vanishingIdeal B).comap π) ∧
          π.base '' nonStrictNormalCrossingsLocus π B ⊆ Z ∧
        ∀ y : X, y ∉ (Phi : Set X) → ElkikReduction.IsInvertibleAt J y
  have hP0 : P Phi := by
    refine ⟨subset_rfl, _, X₀, π₀, hsuppB.subset, hπ₀, hπ₀.1, ?_,
      fun y hy => hS X B y ((hmemPhi y).mp hy)⟩
    rintro _ ⟨y, hy, rfl⟩
    by_contra hyPhi
    haveI : IsNoetherian X₀ := CohenRingPBasis.HironakaCharZero.SpecIdealSheaf.isNoetherian_of_isBlowupAlongIdealSheaf hπ₀
    let V : X.Opens := ⟨{x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x}, hGopen⟩
    haveI : IsIso (π₀ ∣_ V) := ElkikReduction.isIso_restrict_of_isInvertibleAt X X₀ π₀ _ hπ₀ V (fun z hz => hS X B z hz)
    have hyV : y ∈ π₀ ⁻¹ᵁ V := (hmemPhi _).mp hyPhi
    haveI := StalkIsoOfRestrictIso.isIso_stalkMap_of_isIso_restrict π₀ V y hyV
    exact hy ((StrictNormalCrossingsReduction.strictNormalCrossingsAtIffOfIsIsoStalkMap X₀ X π₀ B y inferInstance).mpr ((hmemPhi _).mp hyPhi))
  obtain ⟨Z, hPZ, hmin⟩ :=
    WellFounded.has_min (wellFounded_lt (α := Closeds X)) {Z | P Z} ⟨_, hP0⟩
  obtain ⟨hZPhi, J, X', π, hJ, hπ, hE, hZ, hInv⟩ := hPZ
  by_cases hne : (Z : Set X).Nonempty
  · exfalso
    obtain ⟨x, hxZ, hmax⟩ := exists_mem_forall_specializes_eq (Z : Set X) Z.isClosed hne
    obtain ⟨K, X'', π'', hKs, hb, hE'', hsub, hx, hInv''⟩ :=
      hK X B hsing hint J X' π hJ hπ hE Phi Z Z.isClosed (hZPhi.trans hPhiB) hZPhi hZ hInv x hxZ hmax
        (hLoc x (hPhiB (hZPhi hxZ)))
    haveI : IsProper π'' := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
    haveI : LocallyOfFiniteType π'' := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    have hTcl : IsClosed (nonStrictNormalCrossingsLocus π'' B) :=
      (StrictNormalCrossingsReduction.isOpenStrictNormalCrossingsLocusOfQuasiExcellent X X'' π'' hQE (preimageCloseds π'' B)).isClosed_compl
    have hcl : IsClosed (π''.base '' nonStrictNormalCrossingsLocus π'' B) := π''.isClosedMap _ hTcl
    refine hmin ⟨_, hcl⟩ ⟨hsub.trans hZPhi, K, X'', π'', hKs, hb, hE'', subset_rfl, hInv''⟩ ?_
    exact SetLike.lt_iff_le_and_exists.mpr ⟨fun t ht => hsub ht, x, hxZ, hx⟩
  · have hZe : (Z : Set X) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hsnc : ∀ y : X', AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π B)) y := by
      intro y
      by_contra hy
      have := hZ ⟨y, hy, rfl⟩
      rw [hZe] at this
      exact this
    exact ⟨J, X', π, hJ, hπ, fun y => (hsnc y).1, fun y => hsnc y,
      fun x hx => hInv x ((hmemPhi x).mpr hx)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings
