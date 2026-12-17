import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.BlowupReducedAndDense
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.StageConditions
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.GlobalNormalization
import Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationExistence.NormalizationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.CanonicalBlowupOfRegularLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.natCast_mem_comap_singular_ideal_of_shrunk {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (p : ℕ) [Fact p.Prime] (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (w : W.X)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.IsShrunkNeighborhood R p W w) {X : Scheme.{u}} (g : X ⟶ (R.T W).Y j) (U : X.affineOpens) :
    ((p : ℕ) : Γ(X, U.1)) ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap g).ideal U := by
  obtain ⟨hWa, -, hsp, hch⟩ := hS
  have hwz : w ∉ W.X.basicOpen ((p : ℕ) : Γ(W.X, ⊤)) := by
    rw [← Scheme.evaluation_eq_zero_iff_notMem_basicOpen (X := W.X) (U := ⊤) w trivial, map_natCast]
    exact CharP.cast_eq_zero _ p
  let J0 : W.X.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {((p : ℕ) : Γ(W.X, ⊤))})
  have hsupp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R W) ≤ J0.support := by
    intro x hx
    have hcl : IsClosed (W.X.zeroLocus (U := ⊤) ({((p : ℕ) : Γ(W.X, ⊤))} : Set Γ(W.X, ⊤))) :=
      Scheme.zeroLocus_isClosed _ _
    have hsub : R.singularImage W ⊆ W.X.zeroLocus (U := ⊤) ({((p : ℕ) : Γ(W.X, ⊤))} : Set Γ(W.X, ⊤)) := by
      intro y hy
      have hw : w ∈ W.X.zeroLocus (U := ⊤) ({((p : ℕ) : Γ(W.X, ⊤))} : Set Γ(W.X, ⊤)) := by
        rw [Scheme.zeroLocus_singleton]; exact hwz
      exact (hsp y hy).mem_closed hcl hw
    have hx' : x ∈ W.X.zeroLocus (U := ⊤) ({((p : ℕ) : Γ(W.X, ⊤))} : Set Γ(W.X, ⊤)) :=
      closure_minimal hsub hcl hx
    show x ∈ (J0.support : Set W.X)
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span]
    exact hx'
  have hle : J0 ≤ Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R W) :=
    Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hsupp
  have hle2 : J0.comap (g ≫ (R.T W).p j) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap g := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal, ← Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ hle
  apply hle2
  have := hWa
  rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J0 (g ≫ (R.T W).p j) ⟨⊤, isAffineOpen_top W.X⟩ U
    (by simp), Scheme.IdealSheafData.ofIdealTop_ideal]
  have h1 : ((p : ℕ) : Γ(W.X, ⊤)) ∈ (Ideal.span {((p : ℕ) : Γ(W.X, ⊤))}).map
      (W.X.presheaf.map (homOfLE (le_top : (⊤ : W.X.Opens) ≤ ⊤)).op).hom := by
    rw [show (homOfLE (le_top : (⊤ : W.X.Opens) ≤ ⊤)) = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id,
      CommRingCat.hom_id, Ideal.map_id]
    exact Ideal.subset_span rfl
  have h2 := Ideal.mem_map_of_mem (Scheme.Hom.appLE (g ≫ (R.T W).p j) ⊤ U.1 (by simp)).hom h1
  rwa [map_natCast] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_of_not_mem_singular_support {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (y : (R.T W).Y j)
    (hy : y ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support) : IsRegularLocalRing (((R.T W).Y j).presheaf.stalk y) := by
  by_contra h
  apply hy
  have hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support = (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R W)).support.preimage
      ((R.T W).p j).continuous := Scheme.IdealSheafData.support_comap _ _
  rw [hs]
  show (R.T W).p j y ∈ ((Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularClosure R W)).support : Set W.X)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact subset_closure ⟨y, h, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.canonical_normalized_blowup_of_regular_locus_normalization
    (hRN : ∀ (B : Scheme.{u}) [IsNoetherian B] [IsReduced B] (s : B ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}), LocallyOfFiniteType s →
      ∃ (N : Scheme.{u}) (ν : N ⟶ B) (U : B.Opens), IsFinite ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme N ∧
        (∀ x : B, x ∈ U ↔ IsRegularLocalRing (B.presheaf.stalk x)) ∧ IsIso (ν ∣_ U) ∧
        Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N))
    (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.CanonicalNormalizedBlowupExists.{u} p := by
  intro j R W w hS
  have hYred : IsReduced ((R.T W).Y j) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isReduced_tower R W
  have hpP : IsProper ((R.T W).p j) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isProper_tower_proj R W
  have := W.lft
  have := W.qc
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  let sY : (R.T W).Y j ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} := (R.T W).p j ≫ W.s
  have : IsLocallyNoetherian ((R.T W).Y j) := LocallyOfFiniteType.isLocallyNoetherian sY
  have : CompactSpace ((R.T W).Y j) := QuasiCompact.compactSpace_of_compactSpace sY
  have : IsNoetherian ((R.T W).Y j) := {}
  obtain ⟨B, b, hb⟩ := _root_.Desingularization.Blowup.exists_isBlowupAlongIdealSheaf ((R.T W).Y j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W)
  have hbP : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hb
  have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) := hb
  obtain ⟨hBred, hBd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.blowupReducedAndDense _ B b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) hb' hYred
  let sB : B ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} := b ≫ sY
  have : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian sB
  have : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  have : IsNoetherian B := {}
  obtain ⟨N, ν, U, hfin, hnor, hU, hiso, hpre⟩ := hRN B sB inferInstance
  have hbiso : IsIso (b ∣_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support.compl) :=
    _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) hb
  have hsub : ∀ x : B, b x ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support → x ∈ U := by
    intro x hx
    have h1 : IsIso (b.stalkMap x) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support.compl x hx
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_of_not_mem_singular_support R W (b x) hx
    let e := (asIso (b.stalkMap x)).commRingCatIsoToRingEquiv
    exact (hU x).2 (IsRegularLocalRing.of_ringEquiv e)
  have hUd : Dense (U : Set B) := hBd.mono fun x hx => hsub x hx
  have hnbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (ν ≫ b) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W) := ⟨B, b, ν, hb', rfl, hfin, hnor, U, hUd, hiso, hpre⟩
  refine ⟨N, ν ≫ b, hnbl, inferInstance, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_isNormalizedBlowup hnbl,
    fun V => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.natCast_mem_comap_singular_ideal_of_shrunk R p W w hS (ν ≫ b) V, fun x hx => ?_⟩
  have hx' : b (ν x) ∉ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support := by
    intro h; apply hx
    rw [Scheme.IdealSheafData.support_comap]
    exact h
  have h1 : IsIso (ν.stalkMap x) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict ν U x (hsub _ hx')
  have h2 : IsIso (b.stalkMap (ν x)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.GlobalNormalization.isIso_stalkMap_of_isIso_restrict b (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).support.compl (ν x) hx'
  have h3 : IsIso ((ν ≫ b).stalkMap x) := by
    rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' h2 h1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.regular_stalk_of_not_mem_singular_support R W ((ν ≫ b) x) (by rw [Scheme.Hom.comp_apply]; exact hx')
  let e := (asIso ((ν ≫ b).stalkMap x)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv e

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationOverInt.CanonicalBlowupOfRegularLocus
