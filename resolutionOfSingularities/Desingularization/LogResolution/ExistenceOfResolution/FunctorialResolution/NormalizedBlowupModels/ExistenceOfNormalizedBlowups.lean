import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Existence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Normalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.NormalizationFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ReducedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.dense_preimage_inf {Y B : Scheme.{u}} (b : B ⟶ Y) (O : Y.Opens) [IsIso (b ∣_ O)]
    (hOd : Dense ((b ⁻¹ᵁ O : B.Opens) : Set B)) (U₀ : Y.Opens) (hU₀ : Dense (U₀ : Set Y)) :
    Dense ((b ⁻¹ᵁ (O ⊓ U₀) : B.Opens) : Set B) := by
  rw [dense_iff_inter_open]
  intro P hP hPne
  obtain ⟨x, hxP, hxO⟩ := hOd.inter_open_nonempty P hP hPne
  have hPO : IsOpen (P ∩ (b ⁻¹ᵁ O : Set B)) := hP.inter (b ⁻¹ᵁ O).isOpen
  have himg : IsOpen (b '' (P ∩ (b ⁻¹ᵁ O : Set B))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isOpen_image_of_isIso_restrict b O hPO Set.inter_subset_right
  obtain ⟨y, ⟨x', hx', rfl⟩, hyU⟩ := hU₀.inter_open_nonempty _ himg ⟨b x, x, ⟨hxP, hxO⟩, rfl⟩
  exact ⟨x', hx'.1, show b x' ∈ (O ⊓ U₀ : Y.Opens) from ⟨hx'.2, hyU⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.exists_normalizedBlowup (p : ℕ) [Fact p.Prime] (Y : Scheme.{u}) [IsNoetherian Y] [IsReduced Y]
    (str : Y ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) [Flat str] [LocallyOfFiniteType str]
    (U₀ : Y.Opens) (hU₀d : Dense (U₀ : Set Y)) (hU₀r : ∀ y ∈ U₀, IsRegularLocalRing (Y.presheaf.stalk y))
    (K : Y.IdealSheafData) : ∃ (W : Scheme.{u}) (ν : W ⟶ Y), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K := by
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf Y K
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b K := hb
  obtain ⟨hBred, hBd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowupReducedAndDense Y B b K hb' inferInstance
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian B := {}
  have hbi : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  let U : B.Opens := b ⁻¹ᵁ (K.support.compl ⊓ U₀)
  have hUi : ∀ x ∈ U, IsIso (b.stalkMap x) := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b K.support.compl x
      (show b x ∈ (K.support.compl ⊓ U₀ : Y.Opens) from hx).1
  have hUr : ∀ x ∈ U, IsRegularLocalRing (B.presheaf.stalk x) := fun x hx => by
    have := hUi x hx
    have : IsRegularLocalRing (Y.presheaf.stalk (b.base x)) :=
      hU₀r _ (show b x ∈ (K.support.compl ⊓ U₀ : Y.Opens) from hx).2
    exact IsRegularLocalRing.of_ringEquiv (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
  have hUd : Dense (U : Set B) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.dense_preimage_inf b K.support.compl hBd U₀ hU₀d
  have hpB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_dense_iso b p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p str) U hUd hUi
  have hNF : ∀ (c : ↥(irreducibleComponents B)) (W : Scheme.{u}) (π : W ⟶ B.irreducibleComponent c.1 c.2),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization π → IsFinite π := by
    intro c W π hN
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIntegral_irreducibleComponent B c.1 c.2
    let Z := B.irreducibleComponent c.1 c.2
    let ιc := B.irreducibleComponentι c.1 c.2
    let g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := ιc ≫ b ≫ str
    have hgen : ιc (genericPoint Z) ∈ B.irreducibleComponentOpen c.1 := by
      have hO : IsOpen (ιc.base ⁻¹' (B.irreducibleComponentOpen c.1 : Set B)) :=
        (B.irreducibleComponentOpen c.1).isOpen.preimage ιc.continuous
      refine ((genericPoint_spec Z).mem_open_set_iff hO).2 ?_
      obtain ⟨x0, hx0⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_nonempty B c.1 c.2
      obtain ⟨y0, hy0⟩ : x0 ∈ Set.range ιc :=
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.range_irreducibleComponentι B c.1 c.2).symm.subset (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.irreducibleComponentOpen_subset B c.1 c.2 hx0)
      exact ⟨y0, trivial, show ιc y0 ∈ _ by rw [hy0]; exact hx0⟩
    have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIso_stalkMap_irreducibleComponentι B c.1 c.2 _ hgen
    have hpZ : ((p : ℕ) : Z.functionField) ≠ 0 := by
      intro h0
      apply hpB (ιc (genericPoint Z))
      apply (ConcreteCategory.bijective_of_isIso (ιc.stalkMap (genericPoint Z))).1
      rw [map_natCast, map_zero]
      exact h0
    let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Z.functionField :=
      (Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom.comp
        (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom)
    have : CharZero Z.functionField := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.charZero_of_natCast_ne_zero p _ φ hpZ
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.normalizationFiniteOfFiniteType p g π inferInstance this hN
  obtain ⟨N, ν, hfin, hnorm, hiso, hdense⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_normalization_of_regular_dense_open B U hUr hUd hNF
  exact ⟨N, ν ≫ b, ⟨B, b, ν, hb', rfl, hfin, hnorm, U, hUd, hiso, hdense⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.ExistenceOfNormalizedBlowups
