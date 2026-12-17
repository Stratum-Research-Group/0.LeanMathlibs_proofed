import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.Principalization
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Together.Embedded.ELeaves
import Together.Embedded.PLeaves.FirstBlowup
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.XSide.Parts
import Together.Embedded.XSide.Small

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

theorem common_isNoetherian_reducedSubscheme {M : Scheme.{u}} [IsNoetherian M] (X : Closeds M) :
    IsNoetherian (reducedSubscheme X) := by
  haveI : IsLocallyNoetherian (reducedSubscheme X) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedSubschemeι X)
  haveI : CompactSpace (reducedSubscheme X) :=
    QuasiCompact.compactSpace_of_compactSpace (reducedSubschemeι X)
  exact {}

theorem common_notMem_support_of_idealAt_eq_top {Y : Scheme.{u}} (K : Y.IdealSheafData) (y : Y)
    (h : idealAt K y = ⊤) : y ∉ (K.support : Set Y) := by
  obtain ⟨U, hU, hyU, -⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show y ∈ (⊤ : Y.Opens) from trivial)
  rw [idealAt_eq_map_germ K ⟨U, hU⟩ y hyU] at h
  have hnot : ¬ K.ideal ⟨U, hU⟩ ≤ (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)).comap
      (Y.presheaf.germ U y hyU).hom := by
    intro hle
    have := (Ideal.map_le_iff_le_comap.mpr hle)
    rw [h] at this
    exact IsLocalRing.maximalIdeal.isMaximal (Y.presheaf.stalk y) |>.ne_top (top_le_iff.mp this)
  obtain ⟨s, hs, hsm⟩ := Set.not_subset.mp hnot
  have hu : IsUnit ((Y.presheaf.germ U y hyU).hom s) := by
    by_contra hn
    exact hsm ((IsLocalRing.mem_maximalIdeal _).mpr hn)
  intro hy
  have hy' : y ∈ K.support := hy
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU, Scheme.mem_zeroLocus_iff] at hy'
  exact hy' s hs ((Y.mem_basicOpen s y hyU).mpr hu)

theorem common_notMem_support_of_isField {Y : Scheme.{u}} (K : Y.IdealSheafData) (y : Y)
    (hK : IsInvertibleAt K y) (hy : IsField (Y.presheaf.stalk y)) : y ∉ (K.support : Set Y) := by
  obtain ⟨f, hf, hKf⟩ := hK
  apply common_notMem_support_of_idealAt_eq_top
  letI := hy.toField
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  rw [hKf, Ideal.span_singleton_eq_top]
  exact isUnit_iff_ne_zero.mpr hf0

def complSupport {Y : Scheme.{u}} (𝒜 : Y.IdealSheafData) : Y.Opens :=
  ⟨(𝒜.support : Set Y)ᶜ, 𝒜.support.isClosed.isOpen_compl⟩

theorem common_isIso_restrict_complSupport {Y T : Scheme.{u}} [IsLocallyNoetherian Y] (g : T ⟶ Y)
    (𝒜 : Y.IdealSheafData) (hg : IsBlowup g 𝒜) : IsIso (g ∣_ complSupport 𝒜) :=
  blowupIsIsoOverInvertibleLocus _ _ g 𝒜 hg _ fun y hy => isInvertibleAt_of_notMem_support 𝒜 y hy

theorem common_isIso_stalkMap_of_notMem {Y T : Scheme.{u}} [IsLocallyNoetherian Y] (g : T ⟶ Y)
    (𝒜 : Y.IdealSheafData) (hg : IsBlowup g 𝒜) (w : T) (hw : g.base w ∉ (𝒜.support : Set Y)) :
    IsIso (g.stalkMap w) := by
  haveI := common_isIso_restrict_complSupport g 𝒜 hg
  exact LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isIso_stalkMap_of_restrict
    g (complSupport 𝒜) w hw

theorem common_notMem_support_of_isField_blowup {Y T : Scheme.{u}} (g : T ⟶ Y) (𝒜 : Y.IdealSheafData)
    (hg : IsBlowup g 𝒜) (w : T) (hw : IsField (T.presheaf.stalk w)) : g.base w ∉ (𝒜.support : Set Y) := by
  have h := common_notMem_support_of_isField (𝒜.comap g) w (invertibleAtOfEffectiveCartier _ _ hg.1 w) hw
  intro h'
  apply h
  rw [Scheme.IdealSheafData.support_comap]
  exact h'

theorem common_isReduced_of_isBlowup (hBC : BlowupChartsTheorem.{u}) {Y T : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsReduced Y] (g : T ⟶ Y) (𝒜 : Y.IdealSheafData) (hg : IsBlowup g 𝒜) : IsReduced T :=
  isReduced_of_hasAffineBlowupCharts (hBC _ _ g 𝒜 hg)

theorem common_blowup (hBC : BlowupChartsTheorem.{u}) (hBP : BlowupProperTheorem.{u}) {M : Scheme.{u}}
    {E X Z : Closeds M} (hS : EmbeddedSetting M E X Z) (Ψ Θ : (reducedSubscheme X).IdealSheafData)
    (hΨ : (Ψ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z)
    (hΘ : (Θ.support : Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z)
    {T : Scheme.{u}} (g : T ⟶ reducedSubscheme X)
    (hg : IsBlowup g (Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X))) :
    IsNoetherian T ∧ IsReduced T ∧ IsIso (g ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) ∧
      IsEffectiveCartier (Ψ.comap g) ∧ IsEffectiveCartier (Θ.comap g) ∧
      IsEffectiveCartier (((Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).comap g) := by
  haveI : IsNoetherian M := hS.1.1
  haveI := common_isNoetherian_reducedSubscheme X
  haveI : IsReduced (reducedSubscheme X) := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal M X
  haveI : IsProper g := hBP _ _ g _ hg
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace g
  have hsupp : ((Ψ * Θ * (Scheme.IdealSheafData.vanishingIdeal Z).comap (reducedSubschemeι X)).support :
      Set (reducedSubscheme X)) ⊆ preimageCloseds (reducedSubschemeι X) Z := by
    rw [Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_mul, Closeds.coe_sup, Closeds.coe_sup]
    refine Set.union_subset (Set.union_subset hΨ hΘ) ?_
    intro x hx
    simpa [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      preimageCloseds] using hx
  have hiso : IsIso (g ∣_ complOpens (preimageCloseds (reducedSubschemeι X) Z)) :=
    blowupIsIsoOverInvertibleLocus _ _ g _ hg _ fun y hy =>
      isInvertibleAt_of_notMem_support _ y fun h => hy (hsupp h)
  have hK := hg.1
  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul] at hK
  obtain ⟨h12, h3⟩ := effectiveCartierFactor _ _ _ hK
  obtain ⟨h1, h2⟩ := effectiveCartierFactor _ _ _ h12
  exact ⟨{}, common_isReduced_of_isBlowup hBC g _ hg, hiso, h1, h2, h3⟩

end Together.Embedded.XSide
