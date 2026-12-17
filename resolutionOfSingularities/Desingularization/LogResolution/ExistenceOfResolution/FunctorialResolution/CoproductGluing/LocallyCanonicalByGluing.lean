import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupCoproductSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.NormalizedBlowupsOfCoproducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.VerticalLocusOpenAndClosed
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.FlatPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.PullbackOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.IntVarietyLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.BlowupStalkComparison
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.LocallyCanonicalByGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.idealSheafData_top_mul {X : Scheme.{u}} (J : X.IdealSheafData) : ⊤ * J = J := by
  ext1; funext U; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.idealSheafData_mul_top {X : Scheme.{u}} (J : X.IdealSheafData) : J * ⊤ = J := by
  ext1; funext U; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.locally_canonical_by_gluing (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.GlueHorizontalAndVerticalResolutions.{u} p := by
  intro j R W w _hshr XX q hcan Jf Jv Xf Xv πf πv hnf hrf hsf hndf hnv hrv hsv hndv
  obtain ⟨hnbl, hprop, hec, -, -⟩ := hcan
  have hXXn : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX := by
    obtain ⟨B, b, ν, -, -, -, hn, -⟩ := hnbl
    exact hn
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntVarietyLocalization.isNoetherian_intVariety W
  obtain ⟨Rg, -, hT⟩ := R.ok W
  obtain ⟨-, -, -, hpj, -⟩ := hT j
  have : IsLocallyNoetherian ((R.T W).Y j) := LocallyOfFiniteType.isLocallyNoetherian ((R.T W).p j)
  have := hprop
  have : IsLocallyNoetherian XX := LocallyOfFiniteType.isLocallyNoetherian q
  let V : XX.Opens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isOpen_vertical_locus XX p⟩
  let Vc : XX.Opens := ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)ᶜ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isClosed_vertical_locus XX (fun x => (hXXn x).1) p).isOpen_compl⟩
  have hcompl : IsCompl V Vc := by
    constructor
    · rw [disjoint_iff]
      ext x
      simp [V, Vc]
    · rw [codisjoint_iff]
      ext x
      simp [V, Vc]
  have hV : ∀ z : V.toScheme, V.ι z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p := fun z => by
    have : V.ι z ∈ V := by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι V]; exact ⟨z, rfl⟩
    exact this
  have hVc : ∀ z : Vc.toScheme, Vc.ι z ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p := fun z => by
    have : Vc.ι z ∈ Vc := by rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι Vc]; exact ⟨z, rfl⟩
    exact this
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion V.ι πv Jv hnv
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isNormalizedBlowup_pullback_of_flat_preimmersion Vc.ι πf Jf hnf
  have := _root_.Desingularization.Blowup.isIso_coprod_desc_opensι V Vc hcompl
  let e : (V.toScheme ⨿ Vc.toScheme : Scheme.{u}) ≅ XX := asIso (coprod.desc V.ι Vc.ι)
  let I := (Jf * Jv).comap e.hom
  have hI1 : I.comap (coprod.inl : V.toScheme ⟶ V.toScheme ⨿ Vc.toScheme) = Jv.comap V.ι := by
    simp only [I]
    rw [← Scheme.IdealSheafData.comap_comp]
    have : (coprod.inl : V.toScheme ⟶ V.toScheme ⨿ Vc.toScheme) ≫ e.hom = V.ι := coprod.inl_desc _ _
    rw [this, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
      _root_.Desingularization.Blowup.comap_eq_top_of_notMem_support V.ι Jf (fun z hz => (hsf hz).2 (hV z)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.idealSheafData_top_mul]
  have hI2 : I.comap (coprod.inr : Vc.toScheme ⟶ V.toScheme ⨿ Vc.toScheme) = Jf.comap Vc.ι := by
    simp only [I]
    rw [← Scheme.IdealSheafData.comap_comp]
    have : (coprod.inr : Vc.toScheme ⟶ V.toScheme ⨿ Vc.toScheme) ≫ e.hom = Vc.ι := coprod.inr_desc _ _
    rw [this, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
      _root_.Desingularization.Blowup.comap_eq_top_of_notMem_support Vc.ι Jv (fun z hz => hVc z (hsv hz).2), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.idealSheafData_mul_top]
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormalizedBlowup_coprod_map (I := I) (by rw [hI1]; exact h1) (by rw [hI2]; exact h2)
  have hN' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormalizedBlowup_comp_iso hN e
  have hIe : I.comap e.inv = Jf * Jv := by
    simp only [I]
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [hIe] at hN'
  have hreg : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsRegularScheme (pullback πv V.ι ⨿ pullback πf Vc.ι : Scheme.{u}) := by
    intro x
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.coprod_point_cases x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (coprod.inl : pullback πv V.ι ⟶ _) y).2 ?_
      have : Flat (pullback.fst πv V.ι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst _ _
      have : IsPreimmersion (pullback.fst πv V.ι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst _ _
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst πv V.ι) y
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (pullback.fst πv V.ι) y).1 ?_
      apply hrv
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact hV _
    · refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (coprod.inr : pullback πf Vc.ι ⟶ _) y).2 ?_
      have : Flat (pullback.fst πf Vc.ι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.flat_pullback_fst _ _
      have : IsPreimmersion (pullback.fst πf Vc.ι) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFlatLocalization.isPreimmersion_pullback_fst _ _
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isIso_stalkMap_of_flat_of_isPreimmersion (pullback.fst πf Vc.ι) y
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SingularLocusDecrease.isRegularLocalRing_stalk_iff_of_isIso (pullback.fst πf Vc.ι) y).1 ?_
      apply hrf
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
      exact hVc _
  have hsupp : ((Jf * Jv).support : Set XX) = (Jf.support : Set XX) ∪ Jv.support := by
    rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup]
  have hnd : IsNowhereDense ((Jf * Jv).support : Set XX) := by
    rw [hsupp]
    have cf := Jf.support.isClosed
    have cv := Jv.support.isClosed
    unfold IsNowhereDense at hndf hndv ⊢
    rw [cf.closure_eq] at hndf
    rw [cv.closure_eq] at hndv
    rw [(cf.union cv).closure_eq, interior_union_isClosed_of_interior_empty cf hndv, hndf]
  refine ⟨_, _, hN', hreg, ?_, hnd, ?_⟩
  · rw [hsupp]
    exact Set.union_subset (fun x hx => (hsf hx).1) (fun x hx => (hsv hx).1)
  · obtain ⟨V', hV'iso, -, hV'pre, -⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.exists_dense_open_isIso_restrict_of_isNormalizedBlowup hN' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isNowhereDense _ hnd)
    obtain ⟨-, -, -, -, -, -, hnX, -⟩ := hN'
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense _ hec (fun t => (hnX t).1)
      (hV'pre.mono fun t ht => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict _ V' t ht)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.LocallyCanonicalByGluing
