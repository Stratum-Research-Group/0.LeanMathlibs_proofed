import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Normalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationFiniteness.NormalizationFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ReducedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.IrreducibleComponentSubscheme
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Existence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.charZero_of_natCast_ne_zero (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* F)
    (hp : ((p : ℕ) : F) ≠ 0) : CharZero F := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hn0
  have hpp : p.Prime := Fact.out
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hpp.ne_one
  have hmem : ((m : ℕ) : ULift.{u} ℤ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p := by
    rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
    have hunit : IsUnit ((m : ℕ) : ZMod p) :=
      (ZMod.isUnit_iff_coprime m p).2 ((hpp.coprime_iff_not_dvd).2 hm).symm
    simpa using hunit
  have hu : IsUnit (((m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := by
    have h := IsLocalization.map_units (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (⟨_, hmem⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
    simpa using h
  have hmF : ((m : ℕ) : F) ≠ 0 := by
    rw [← map_natCast φ]
    exact (hu.map φ).ne_zero
  rw [Nat.cast_mul, Nat.cast_pow] at hn
  exact (mul_ne_zero (pow_ne_zero k hp) hmF) hn

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_exists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupExistsProper.{u} p := by
  intro s X K _
  obtain ⟨-, hlft, hqc, hflat, hreg, -⟩ := X.crs
  have : Flat X.str := hflat
  have : LocallyOfFiniteType X.str := hlft
  have : QuasiCompact X.str := hqc
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  have : IsNoetherian X.V := {}
  have : ∀ x : X.V, IsDomain (X.V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : IsReduced X.V := isReduced_of_isReduced_stalk _
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf X.V K
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b K := hb
  obtain ⟨hBred, hBd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowupReducedAndDense X.V B b K hb' inferInstance
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian B := {}
  have hbi : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  let U : B.Opens := b ⁻¹ᵁ K.support.compl
  have hUi : ∀ x ∈ U, IsIso (b.stalkMap x) := fun x hx =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b K.support.compl x hx
  have hUr : ∀ x ∈ U, IsRegularLocalRing (B.presheaf.stalk x) := fun x hx => by
    have := hUi x hx
    have : IsRegularLocalRing (X.V.presheaf.stalk (b.base x)) := hreg _
    exact IsRegularLocalRing.of_ringEquiv (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
  have hUd : Dense (U : Set B) := hBd
  have hpB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_dense_iso b p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p X.str) U hUd hUi
  have hNF : ∀ (c : ↥(irreducibleComponents B)) (W : Scheme.{u}) (π : W ⟶ B.irreducibleComponent c.1 c.2),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.IsNormalization π → IsFinite π := by
    intro c W π hN
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition.isIntegral_irreducibleComponent B c.1 c.2
    let Z := B.irreducibleComponent c.1 c.2
    let ιc := B.irreducibleComponentι c.1 c.2
    let g : Z ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := ιc ≫ b ≫ X.str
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
  have hnbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (ν ≫ b) K := ⟨B, b, ν, hb', rfl, hfin, hnorm, U, hUd, hiso, hdense⟩
  exact ⟨N, ν ≫ b, hnbl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hnbl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Existence
