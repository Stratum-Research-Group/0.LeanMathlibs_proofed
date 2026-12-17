import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.StrictTransformIrreducible
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncBoundaryPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.StrictTransformPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncBoundaryPair
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.BlowupMulCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace LevelReachability

def IsLevelReachable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) {I : X.IdealSheafData} {L : List X.IdealSheafData}
    (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I L) (i : ℕ) : Prop :=
  ∃ (Mm : ι → (s.toSequenceOfBlowups.schemeAt i).IdealSheafData) (Exm : List (s.toSequenceOfBlowups.schemeAt i).IdealSheafData),
    IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) (⟨s.toSequenceOfBlowups.schemeAt i, s.toSequenceOfBlowups.projectionToBase i, Mm, Exm⟩ : BlowupSequenceState X ι)

theorem isLevelReachable_zero {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData) {I : X.IdealSheafData} {L : List X.IdealSheafData}
    (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I L) : IsLevelReachable p Z M Ex s 0 := by
  have hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.toSequenceOfBlowups.projectionToBase 0) (⊤ : X.IdealSheafData) := by
    rw [Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase_zero]
    exact Desingularization.Blowup.isBlowupAlongIdealSheaf_iso_hom_top _
  have := PrincipalizationInvariant.isEmpty_top_subscheme X
  have hfa : List.Forall₂ (IsPrincipalTransform (s.toSequenceOfBlowups.projectionToBase 0) ⊤) Ex
      (Ex.map (fun D => D.comap (s.toSequenceOfBlowups.projectionToBase 0))) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun D _ => PrincipalizationInvariant.isPrincipalTransform_comap_of_center_top _ _
  refine ⟨fun a => (M a).comap (s.toSequenceOfBlowups.projectionToBase 0),
    Ex.map (fun D => D.comap (s.toSequenceOfBlowups.projectionToBase 0)) ++
      [(⊤ : X.IdealSheafData).comap (s.toSequenceOfBlowups.projectionToBase 0)],
    Relation.ReflTransGen.single ⟨⊤, s.toSequenceOfBlowups.projectionToBase 0, hf, Desingularization.Blowup.smooth_of_isEmpty _, ?_,
      (Category.comp_id _).symm, fun a => PrincipalizationInvariant.isPrincipalTransform_comap_of_center_top _ _, _, hfa, rfl⟩⟩
  intro x hx
  exact False.elim hx

theorem isLevelReachable_succ {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) {ι : Type} (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (hM : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (M i)) (hEx : ∀ D ∈ Ex, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D)
    {I : X.IdealSheafData} {L : List X.IdealSheafData} (s : Desingularization.LogResolution.CharZeroEmbeddedResolution.IdealBlowupSequence p I L) (i : ℕ)
    (hi : i < s.toSequenceOfBlowups.length) (K C' : (s.toSequenceOfBlowups.schemeAt i).IdealSheafData) (hc : s.toSequenceOfBlowups.center i = K * C')
    (hK : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor K) (hCs : Smooth (C'.subschemeι ≫ s.toSequenceOfBlowups.projectionToBase i ≫ p))
    (hCZ : (C'.support : Set _) ⊆ (s.toSequenceOfBlowups.projectionToBase i).base ⁻¹' Z) (h : IsLevelReachable p Z M Ex s i) :
    IsLevelReachable p Z M Ex s (i + 1) := by
  obtain ⟨Mm, Exm, hR⟩ := h
  obtain ⟨h1, h2, h3, -⟩ := admissibleSequenceSmooth k X p _ _ _ _ _ hR
  have h1' : Smooth (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h1
  have h2' : LocallyOfFiniteType (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h2
  have h3' : QuasiCompact (s.toSequenceOfBlowups.projectionToBase i ≫ p) := h3
  obtain ⟨hMc, hExc⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p _ _ _ _ _ hR hM hEx
  have hMc' : ∀ a, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Mm a) := hMc
  have hExc' : ∀ D ∈ Exm, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D := hExc
  have : IsLocallyNoetherian (s.toSequenceOfBlowups.schemeAt i) :=
    LocallyOfFiniteType.isLocallyNoetherian (s.toSequenceOfBlowups.projectionToBase i ≫ p)
  set f := s.toSequenceOfBlowups.transitionMapSucc i with hfdef
  have hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C' := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isBlowup_of_isBlowup_mul_cartier _ _ f K C' hK (hc ▸ s.toSequenceOfBlowups.isBlowup i hi)
  have hπ : s.toSequenceOfBlowups.projectionToBase (i + 1) = f ≫ s.toSequenceOfBlowups.projectionToBase i :=
    (s.toSequenceOfBlowups.transitionMap_comp_projectionToBase (Nat.le_succ i)).symm
  have key : ∀ H : (s.toSequenceOfBlowups.schemeAt i).IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H →
      ∃ H' : (s.toSequenceOfBlowups.schemeAt (i + 1)).IdealSheafData, IsPrincipalTransform f C' H H' := fun H hH =>
    (existsPrincipalTransform k _ (s.toSequenceOfBlowups.projectionToBase i ≫ p) _ f C' hf hCs H hH).imp fun _ h => h.1
  choose Mm' hMm' using fun a => key (Mm a) (hMc' a)
  obtain ⟨Ex', hEx'⟩ := exists_forall₂_of_forall_exists (R := IsPrincipalTransform f C') Exm fun D hD => key D (hExc' D hD)
  exact ⟨Mm', Ex' ++ [C'.comap f], hR.tail ⟨C', f, hf, hCs, hCZ, hπ, hMm', Ex', hEx', rfl⟩⟩

end LevelReachability

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.LevelReachability in
theorem resolutionOfPrimeDivisor_of_principalizationCenterDecomposition (hB : PrincipalizationOfPrimeDivisorCenterDecomposition.{u}) : ResolutionOfPrimeDivisor.{u} := by
  intro k _ _ X p _ _ _ P hP ι M Ex hM hEx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have hint : interior (P.support : Set X) = ∅ :=
    interior_eq_empty_iff_dense_compl.2 (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hP.1)
  have hI := PrincipalizationInvariant.nonzeroOnComponents_of_interior_support_eq_empty P hint
  have hE : Desingularization.LogResolution.CharZeroEmbeddedResolution.InStrictNormalCrossingPosition p [] := Desingularization.LogResolution.CharZeroEmbeddedResolution.inStrictNormalCrossingPosition_nil p
  have hB' := hB k X p P hP hI hE
  have hfin : (Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters.{u} k X p P hI [] hE).lastIdeal = ⊤ :=
    Desingularization.LogResolution.CharZeroEmbeddedResolution.isFunctorialPrincipalization_principalizationWithRadicalCenters.lastIdeal_eq_top k X p P hI [] hE
  generalize Desingularization.LogResolution.CharZeroEmbeddedResolution.principalizationWithRadicalCenters.{u} k X p P hI [] hE = s at hB' hfin
  have hsnc := s.inStrictNormalCrossingPosition_boundary_of_isNoetherian hE
  set Z : Set X := nonSimpleNormalCrossingsLocus (fun _ : Unit => P) [] with hZdef
  have hinv : ∀ i, i ≤ s.toSequenceOfBlowups.length →
      PrincipalizationInvariant.PrincipalizationInvariantAt p P (Equiv.refl (Fin 0)) (fun a => a.elim0) (fun j : Empty => j.elim) s i := by
    intro i
    induction i with
    | zero =>
      exact fun _ => PrincipalizationInvariant.principalizationInvariantAt_zero p P (Equiv.refl (Fin 0)) (fun a => a.elim0) (fun j : Empty => j.elim)
        (fun j => j.elim) s
    | succ i ih =>
      exact fun hi => PrincipalizationInvariant.principalizationInvariantAt_succ strictTransform_isPrincipalTransform existsPrincipalTransform admissibleSequenceSmooth p P _ _ _ s i hi
        (hsnc i (Nat.le_of_succ_le hi)) (ih (Nat.le_of_succ_le hi))
  have hinv2 : ∀ i, i ≤ s.toSequenceOfBlowups.length → IsLevelReachable p Z M Ex s i := by
    intro i
    induction i with
    | zero => exact fun _ => isLevelReachable_zero p Z M Ex s
    | succ i ih =>
      intro hi
      obtain ⟨K, C', hc, hK, -, hCs, hCZ⟩ := hB' i hi
      exact isLevelReachable_succ p Z M Ex hM hEx s i hi K C' hc hK hCs hCZ (ih (Nat.le_of_succ_le hi))
  obtain ⟨Em, Fm, Exc, -, hBd, -, -, hExS, -, hMon⟩ := hinv _ le_rfl
  obtain ⟨Mm, Exm, hR⟩ := hinv2 _ le_rfl
  have hs' : s.ideal s.toSequenceOfBlowups.length = ⊤ := hfin
  have hBd' : s.boundary s.toSequenceOfBlowups.length = Exc := by simpa using hBd
  obtain ⟨h1, h2, h3, -⟩ := admissibleSequenceSmooth k X p _ _ _ _ _ hR
  have h1' : Smooth (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h1
  have h2' : LocallyOfFiniteType (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h2
  have h3' : QuasiCompact (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) := h3
  have : IsNoetherian (s.toSequenceOfBlowups.schemeAt s.toSequenceOfBlowups.length) := s.isNoetherian_schemeAt _ le_rfl
  have hgood := snc_of_isSimpleNormalCrossingsPosition k _ (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ≫ p) _ (hsnc _ le_rfl)
  have hZ : IsClosed Z :=
    (isOpenSncBoundaryLocus k X p Unit (fun _ => P) [] (fun _ => hP.1) (fun D hD => absurd hD (by simp))).isClosed_compl
  obtain ⟨a, ha, haZ⟩ := admissibleSequenceIsBlowup k X p Z ι M Ex _ hR
  have hiso : IsIso (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length ∣_ (⟨Zᶜ, hZ.isOpen_compl⟩ : X.Opens)) := by
    refine Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isIso_restrict_of_isInvertibleAt X _ _ a ha _ fun y hy => ?_
    have hy' : stalkIdeal a y = ⊤ := by
      by_contra hne
      exact hy (haZ ((PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top a y).2 hne))
    exact ⟨1, one_mem _, by rw [hy', Ideal.span_singleton_one]⟩
  have hsupp : boundarySupport (fun j : Fin (s.boundary s.toSequenceOfBlowups.length).length =>
      (s.boundary s.toSequenceOfBlowups.length).get j) [] =
      (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length).base ⁻¹' (P.support : Set X) := by
    ext w
    constructor
    · rintro (hw | hw)
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
        exact hExS _ (hBd' ▸ List.get_mem _ j) w hj
      · obtain ⟨j, -⟩ := Set.mem_iUnion.1 hw
        exact absurd j.2 (by simp)
    · intro hw
      have hw' : w ∈ (P.comap (s.toSequenceOfBlowups.projectionToBase s.toSequenceOfBlowups.length)).support := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hw
      rw [PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top] at hw'
      obtain ⟨m, hm, h⟩ := hMon w
      rw [hs', PrincipalizationInvariant.stalkIdeal_top, Ideal.top_mul] at h
      by_contra hcon
      refine hw' (h.trans (PrincipalizationInvariant.eq_top_of_mem_stalkMonomialSubmonoid Exc w ?_ m hm))
      intro D hD
      by_contra hne
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 (hBd'.symm ▸ hD)
      exact hcon (Or.inl (Set.mem_iUnion.2 ⟨j, by
        show w ∈ ((s.boundary s.toSequenceOfBlowups.length).get j).support
        rw [hj]
        exact (PrincipalizationInvariant.mem_support_iff_stalkIdeal_ne_top D w).2 hne⟩))
  refine ⟨⟨_, _, Mm, Exm⟩, hR, fun w => isSimpleNormalCrossingsBoundaryAt_strictTransformReduced _ Z hZ hiso P hP.2.2 (fun w' => ?_) w⟩
  rw [← hsupp]
  exact isSimpleNormalCrossingsAtOfSncBoundary _ _ _ _ w' (hgood w')

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
