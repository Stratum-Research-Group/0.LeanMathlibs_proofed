import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ClosedSubsetIdealUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.SaturatedFramePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafSupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.InvertibleBoundaryReduction
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CosupportCongruence

def dvrLocalRingsOffClosed {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
    (Z : Closeds S) {m : ℕ} (D : Fin m → Closeds S) : Fin m → Set (Subalgebra k K) :=
  fun i => {O | ∃ x : S, x ∈ D i ∧ x ∉ Z ∧ LogRegularity.IsDVRSubalgebra (M.point x) ∧ O = M.point x}

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def DivisorFrameSncOfLogSncOffClosed : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (S : Scheme.{u})
    [IsIntegral S] (M : FunctionFieldModel S (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (Z : Closeds S) (m : ℕ) (D : Fin m → Closeds S),
    (∀ x, IsIntegrallyClosed (M.point x)) → genericPoint S ∉ Z → (∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) →
    (∀ i, (dvrLocalRingsOffClosed M Z D i).Finite) ∧ (∀ x : S, x ∉ Z → LogRegularity.IsSncWithDivisors (M.closedSubsetIdeal Z) (dvrLocalRingsOffClosed M Z D) (M.point x)) ∧
      ∀ i i', ∀ O ∈ dvrLocalRingsOffClosed M Z D i, O ∈ dvrLocalRingsOffClosed M Z D i' → i = i'

def LogSncOfDominatingSncModel : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (S S' : Scheme.{u})
    [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (M' : FunctionFieldModel S' (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)
    (ν : S' ⟶ S) (Z : Closeds S) (m : ℕ) (D : Fin m → Closeds S), IsFunctionFieldCompatible M M' ν → IsNormalVariety M'.pointSpace →
    (∀ w, Dominates (M'.point w) (M.point (ν.base w))) → (∀ x, IsIntegrallyClosed (M.point x)) → genericPoint S ∉ Z →
    (∀ x : S, x ∉ Z → IsStrictNormalCrossingsFamilyAt S D x) → (∀ i, (dvrLocalRingsOffClosed M Z D i).Finite) →
    (∀ i i', ∀ O ∈ dvrLocalRingsOffClosed M Z D i, O ∈ dvrLocalRingsOffClosed M Z D i' → i = i') →
    (∀ w, (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) → M'.point w ∈ M.pointSpace) →
    (∀ w, LogRegularity.IsSncWithDivisors (pullback M.pointSpace (M.closedSubsetIdeal Z)) (dvrLocalRingsOffClosed M Z D) (M'.point w)) →
    (∀ w, IsPrincipalAt (pullback M.pointSpace (M.closedSubsetIdeal Z)) (M'.point w)) →
    IsNormalCrossingsWithStrictTransforms ν (Z : Set S) D

section

theorem genericPoint_not_mem_natCastZeroLocus {X : Scheme.{u}} [IsIntegral X] (n : ℕ) (hp : (n : Γ(X, ⊤)) ≠ 0) :
    genericPoint X ∉ natCastZeroLocus X n := by
  intro h
  rw [natCastZeroLocus, Scheme.mem_zeroLocus_iff] at h
  have h1 := h _ rfl
  rw [Scheme.mem_basicOpen X (n : Γ(X, ⊤)) (genericPoint X) trivial] at h1
  apply hp
  apply germ_injective_of_isIntegral X (genericPoint X) (U := ⊤) trivial
  rw [map_zero]
  by_contra hne
  exact h1 ((isUnit_iff_ne_zero (G₀ := X.functionField)).mpr hne)

theorem ne_bot_of_support_subset_of_not_mem {X : Scheme.{u}} (I : X.IdealSheafData) (Z : Set X) (x : X) (hx : x ∉ Z)
    (h : (I.support : Set X) ⊆ Z) : I ≠ ⊥ := by
  rintro rfl
  apply hx
  apply h
  simp

end

theorem existsLogResolutionDominant_of_principalSaturated (hH : DivisorFrameSncOfLogSncOffClosed.{u} p) (hC : LogSncOfDominatingSncModel.{u} p) :
    ExistsPrincipalLogResolutionSaturated.{u} p → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.ExistsLogResolutionDominant.{u} (p : ℕ) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
  intro hT X f hInt hNorm hp hinj hQP Z hZ0 hreg m D _ hD l I hI
  have := hInt
  have hp0 : ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime (p : ℕ)).ne_zero
  have hpm : ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters]; exact Ideal.subset_span (Set.mem_insert _ _)
  have htm : ∀ i, p.parameters i ∈ IsLocalRing.maximalIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := fun i => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.maximalIdeal_eq_span_residueChar_parameters]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := (IsLocalRing.mem_maximalIdeal _).mp hpm
  have hZ : (Z : Set X) ⊆ natCastZeroLocus X (p : ℕ) := fun x hx => by
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel.mem_zeroLocus_toGlobalSections_of_mem_maximalIdeal f ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) hpm x (hZ0 x hx)
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel.toGlobalSections_natCast] at h
    exact h
  obtain ⟨hft, hqc, hsep⟩ := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.finiteTypeSeparatedOfQuasiProjective (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) X f hQP
  obtain ⟨K, _, _, _, M, hMs⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel.exists_functionFieldModel_of_injective_appTop X f hft hqc hsep hinj
  subst hMs
  have hStalkRegularIff := stalkRegularityIffImage.{u} (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hIO := IdealSheaves.isCoherentIdealOfIdealSheaf_of_isNoetherianRing.{u} (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hSI := IdealSheaves.existsIdealSheafOfCoherentIdeal.{u} (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hSZ := IdealSheaves.support_subset_of_isCosupportedIn.{u} (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hCZ := IdealSheaves.isCosupportedInOfSupportSubset.{u} (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
  have hic : ∀ x, IsIntegrallyClosed (M.point x) := fun x => (hStalkRegularIff K X M x).2.mp (hNorm x).2
  have hvar : IsNormalVariety M.pointSpace := isNormalVarietyOfIntegrallyClosed _ K X M hic
  obtain ⟨hZne, hpZ, h1Z⟩ := Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.closedSubsetIdealOfSubsetZeroLocusPrime (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (p : ℕ) hp0 K X M Z hZ
  have hπ : IsCoherentIdeal M.pointSpace (M.closedSubsetIdeal Z) := hIO K X M _ hZne hvar
  obtain ⟨F, hFX, hFπ, hFp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel.exists_equivariantBoundaryVariety_of_isNormalVariety (p : ℕ) hpu M.pointSpace (M.closedSubsetIdeal Z) hvar hπ
    (by rintro R ⟨x, rfl⟩; exact hpZ x)
    (by rintro R ⟨x, rfl⟩ h1; exact (hStalkRegularIff K X M x).1.mp (hreg x (h1Z x h1)))
  have hqp : IsQuasiProjective F.X := hFX ▸ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.isQuasiProjectivePointSpaceOfQuasiProjective (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K X M hQP hic
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F p.parameters := by
    intro R hR i
    rw [hFX] at hR
    obtain ⟨x, rfl⟩ := hR
    rw [hFπ]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.FunctionFieldModel.algebraMap_mem_closedSubsetIdeal_of_mem_maximalIdeal M Z hZ0 (p.parameters i) (htm i) x
  have hOK : IsAdmissibleFrame p true F := ⟨hFp, hqp, fun _ => hsc, fun h => by cases h⟩
  have hgenp := genericPoint_not_mem_natCastZeroLocus (X := X) (p : ℕ) hp
  have hgen : genericPoint X ∉ Z := fun h => hgenp (hZ h)
  obtain ⟨hfin, hsncU, hdist⟩ := hH K X M Z m D hic hgen hD
  have hDS : IsFiberSaturated F (dvrLocalRingsOffClosed M Z D) :=
    ⟨X, hInt, M, Scheme.IdealSheafData.vanishingIdeal Z, hNorm, hFX.symm, fun x => by rw [hFπ]; rfl⟩
  have hIne : ∀ i, I i ≠ ⊥ := fun i => ne_bot_of_support_subset_of_not_mem (I i) Z (genericPoint X) hgen (hI i)
  have hIZ : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealsCosupportedInBoundary F (fun i => M.idealOfSheaf (I i)) := fun i => by
    rw [hFX, hFπ]
    exact ⟨hIO K X M (I i) (hIne i) hvar, hCZ K X M (I i) Z (hI i)⟩
  obtain ⟨J, hJq, hW⟩ := hT K F hOK m (dvrLocalRingsOffClosed M Z D)
    (by
      refine ⟨fun i => ⟨hfin i, fun O hO => ?_⟩, fun R hR h1 => ?_⟩
      · obtain ⟨x, -, hxZ, hdvr, rfl⟩ := hO
        exact ⟨hFX ▸ ⟨x, rfl⟩, hdvr, hFπ ▸ SncBoundaryTransfer.one_mem_closedSubsetIdeal_of_not_mem M Z x hxZ⟩
      · rw [hFX] at hR
        obtain ⟨x, rfl⟩ := hR
        rw [hFπ] at h1 ⊢
        exact hsncU x (h1Z x h1))
    hDS l (fun i => M.idealOfSheaf (I i)) hIZ
  have hJq' := hJq
  obtain ⟨hJ1, -, hJc⟩ := hJq'
  rw [hFX] at hJ1 hJc hW
  rw [hFπ] at hJc hW
  obtain ⟨J', hJ'ne, hJ'⟩ := hSI K X M J hvar hJ1
  have hagree : ∀ R ∈ M.pointSpace, J R = M.idealOfSheaf J' R := by rintro R ⟨x, rfl⟩; exact (hJ' x).symm
  obtain ⟨W, hWi, M', ν, hNB, hCp, hsp, hdom⟩ :=
    NormalizedBlowupModels.exists_isNormalizedBlowup_of_integrallyClosed M (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizationFinite p) J' hJ'ne hic
  have hmem : ∀ w, M'.point w ∈ normalizedBlowup M.pointSpace J := fun w => by
    rw [normalizedBlowup_congr hagree, ← hsp]; exact ⟨w, rfl⟩
  have hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) →
      M'.point w ∈ M.pointSpace ∧ (1 : K) ∈ M.closedSubsetIdeal Z (M'.point w) ∧
        pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w) = M.closedSubsetIdeal Z (M'.point w) := by
    intro w h1
    have := SncBoundaryTransfer.mem_space_and_pullback_eq_of_one_mem_pullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p)
      (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) F hJq (M'.point w) (by rw [hFX]; exact hmem w)
      (by rw [hFX, hFπ]; exact h1)
    rw [hFX, hFπ] at this
    exact this
  have hsncW : ∀ w, LogRegularity.IsSncWithDivisors (pullback M.pointSpace (M.closedSubsetIdeal Z)) (dvrLocalRingsOffClosed M Z D) (M'.point w) := by
    intro w
    by_cases h1 : (1 : K) ∈ pullback M.pointSpace (M.closedSubsetIdeal Z) (M'.point w)
    · obtain ⟨hRX, h1π, hpe⟩ := hoff w h1
      obtain ⟨x, hx⟩ := hRX
      have := hsncU x (h1Z x (by rw [hx]; exact h1π))
      rw [hx] at this
      exact ⟨SncBoundaryTransfer.isSncAt_congr (SncBoundaryTransfer.boundaryIdealWithDivisors_congr _ hpe).symm this.1, this.2⟩
    · exact (hW _ (hmem w)).1 h1
  have hvarW : IsNormalVariety M'.pointSpace := by
    rw [hsp]; exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p).var hvar (hIO K X M J' hJ'ne hvar)).1
  exact ⟨J', W, ν, hSZ K X M J' Z (isCosupportedIn_congr hagree hJc), hNB,
    hC K X W M M' ν Z m D hCp hvarW hdom hic hgen hD hfin hdist (fun w h1 => (hoff w h1).1) hsncW
      (fun w => (hW _ (hmem w)).2.1),
    fun i => StrictNormalCrossings.isEffectiveCartierOfPrincipalPullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K X W M M' ν (I i) (hIne i) hCp hdom
      (fun w => (hW _ (hmem w)).2.2 i)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.DominatingModelGeneralization
