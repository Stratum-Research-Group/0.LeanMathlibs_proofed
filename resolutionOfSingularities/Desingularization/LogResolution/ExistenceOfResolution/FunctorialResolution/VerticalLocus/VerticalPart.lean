import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupCoproductSupplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.UniformExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.PrincipalChartCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusAndCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.BlowupGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.TowerIdealInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FiniteKrullDim
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VerticalPart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.exists_nat_ge_of_lt_top {d : WithBot ℕ∞} (h : d < ⊤) : ∃ n : ℕ, d ≤ (n : WithBot ℕ∞) := by
  induction d using WithBot.recBotCoe with
  | bot => exact ⟨0, bot_le⟩
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (lt_irrefl _)
    | coe m => exact ⟨m, le_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNowhereDense_of_subset_of_dense_compl {X : Type*} [TopologicalSpace X] {N D : Set X} (hN : IsClosed N) (hD : Dense Dᶜ)
    (h : N ⊆ D) : IsNowhereDense N := by
  rw [hN.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨z, hz1, hz2⟩ := hD.inter_open_nonempty _ isOpen_interior ⟨y, hy⟩
  exact hz2 (h (interior_subset hz1))

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.locally_canonical_on_vertical_part (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.VerticalResolutionExists.{u} p := by
  intro _hI0 hH j R W w _hsh XX q hcan
  obtain ⟨hnbl, hprop, hec, _hpmem, hregoff⟩ := hcan
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme XX := by
    obtain ⟨_, _, _, _, _, _, hn, _⟩ := hnbl
    exact hn
  obtain ⟨_, -, hTW⟩ := R.ok W
  have hpW : IsProper ((R.T W).p j) := (hTW j).2.2.2.1
  have := W.separated
  have := W.lft
  have := W.qc
  have : IsNoetherian XX := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNoetherian_of_finiteType_int (q ≫ (R.T W).p j ≫ W.s)
  have : IsReduced XX := by
    have : ∀ x : XX, _root_.IsReduced (XX.presheaf.stalk x) := fun x => by
      have := (hnorm x).1
      infer_instance
    exact isReduced_of_isReduced_stalk XX
  have hZc : IsClosed (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) := (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support).isClosed
  have hZd : Dense (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX)ᶜ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hec
  have hUc : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isClosed_vertical_locus XX (fun x => (hnorm x).1) p
  let U : XX.Opens := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isOpen_vertical_locus XX p⟩
  let V : XX.Opens := ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)ᶜ, hUc.isOpen_compl⟩
  have hUV : IsCompl U V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isCompl_of_compl_eq U V rfl
  have := _root_.Desingularization.Blowup.isIso_coprod_desc_opensι U V hUV
  have hU0 : ((p : ℕ) : Γ(U.toScheme, ⊤)) = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_eq_zero_of_vertical _ p (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_of_map U.ι p x x.2)
  have : QuasiCompact U.ι := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.quasiCompact_of_noetherianSpace _
  have : IsNoetherian U.toScheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNoetherian_of_finiteType_int (U.ι ≫ q ≫ (R.T W).p j ≫ W.s)
  obtain ⟨T, hT, hF⟩ := hH (ULift.{u} (ZMod p)) p
  obtain ⟨RgV, hRgV, hTV⟩ := hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.exists_nat_ge_of_lt_top (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.topologicalKrullDim_lt_top_of_finiteType
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0).s
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0).lft
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0).qc)
  have hregn := (hTV n).2.2.2.1 hn
  have hqc : ∀ i, QuasiCompact ((T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)).p i) :=
    fun i => by have := (hTV i).2.2.2.2.1; infer_instance
  have hNc : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme) := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme = (show Set U.toScheme from RgV.1)ᶜ := by
      ext x
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus, Set.mem_ofPred_eq]
      exact (not_congr (hRgV x)).symm
    rw [this]
    exact RgV.2.isClosed_compl
  have hNZ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme ⊆ U.ι ⁻¹' (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support : Set XX) := by
    intro x hx
    by_contra hxZ
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.regular_source_of_isIso_stalkMap U.ι x (hregoff _ hxZ))
  have hNd : IsNowhereDense (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNowhereDense_of_subset_of_dense_compl hNc ?_ hNZ
    rw [← Set.preimage_compl]
    exact hZd.preimage U.ι.isOpenMap
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_stable _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.kernel_of_pow_mul_stable
  obtain ⟨d, hbl, hsN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.exists_blowup_of_tower_with_centers_over_nowhere_dense hB U.toScheme
    (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)) n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme) hNc hNd hqc
    (fun i => (hTV i).2.1) (fun i => (hTV i).1)
  obtain ⟨Jv', hJv'⟩ : ∃ J : U.toScheme.IdealSheafData,
      J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)) d n := ⟨_, rfl⟩
  obtain ⟨πn, hπn⟩ : ∃ f : (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)).Y n ⟶ U.toScheme,
      f = (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)).p n := ⟨_, rfl⟩
  have hbl' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong πn Jv' := by subst hJv' hπn; exact hbl
  have hsN' : (Jv'.support : Set U.toScheme) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nonRegularLocus U.toScheme := by subst hJv'; exact hsN
  obtain ⟨Jv, hJv⟩ : ∃ Jv : XX.IdealSheafData, Jv = (Scheme.Hom.ker
      (Jv'.subschemeι ≫ (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ V.toScheme))).comap
        (inv (coprod.desc U.ι V.ι)) := ⟨_, rfl⟩
  have hJU : Jv.comap U.ι = Jv' := by
    have h2 : Jv.comap (coprod.inl ≫ coprod.desc U.ι V.ι) = Jv' := by
      rw [hJv, ← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      exact (_root_.Desingularization.Blowup.ker_comp_coprod_inl_comap_inl _).trans (Scheme.IdealSheafData.ker_subschemeι _)
    rwa [coprod.inl_desc] at h2
  have hJV : Jv.comap V.ι = ⊤ := by
    have h2 : Jv.comap (coprod.inr ≫ coprod.desc U.ι V.ι) = ⊤ := by
      rw [hJv, ← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      exact _root_.Desingularization.Blowup.ker_comp_coprod_inl_comap_inr _
    rwa [coprod.inr_desc] at h2
  have hsupp : (Jv.support : Set XX) ⊆ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.singularLocusIdeal R W).comap q).support ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p := by
    intro x hx
    by_cases hxU : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p
    · refine ⟨?_, hxU⟩
      have hx' : (⟨x, hxU⟩ : U.toScheme) ∈ ((Jv.comap U.ι).support : Set U.toScheme) := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hx
      rw [hJU] at hx'
      exact hNZ (hsN' hx')
    · exfalso
      have hx' : (⟨x, hxU⟩ : V.toScheme) ∈ ((Jv.comap V.ι).support : Set V.toScheme) := by
        rw [Scheme.IdealSheafData.support_comap]
        exact hx
      rw [hJV, Scheme.IdealSheafData.support_top] at hx'
      exact hx'
  refine ⟨Jv, (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0)).Y n ⨿ V.toScheme,
    coprod.map πn (𝟙 V.toScheme) ≫ coprod.desc U.ι V.ι, ?_, ?_, hsupp, ?_, ?_⟩
  · have hblow := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isBlowup_glue_of_trivial_on_complement (coprod.desc U.ι V.ι) Jv πn
      (by rw [coprod.inl_desc, hJU]; exact hbl') (by rw [coprod.inr_desc, hJV])
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalizedBlowup_of_isBlowup_of_normal _ _ hblow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNormal_coprod (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isNormalScheme_of_isRegularLocalRing hregn) ?_)
    intro v
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.normal_stalk_iff_of_isIso_stalkMap V.ι v).1 (hnorm _)
  · intro x hx
    rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.coprod_point_cases x with ⟨y, rfl⟩ | ⟨v, rfl⟩
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.regular_target_of_isIso_stalkMap coprod.inl y (hregn y)
    · exfalso
      have e1 : coprod.inr ≫ coprod.map πn (𝟙 V.toScheme) ≫ coprod.desc U.ι V.ι = V.ι := by
        rw [coprod.inr_map_assoc, Category.id_comp, coprod.inr_desc]
      have e2 := congrArg (fun g => g v) e1
      simp only [Scheme.Hom.comp_apply] at e2 hx
      rw [e2] at hx
      exact v.2 hx
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNowhereDense_of_subset_of_dense_compl hZc hZd subset_rfl).mono (hsupp.trans Set.inter_subset_left)
  · intro Y y _hy a b ha hb _hay _hby θ _hθ hiso
    refine ⟨⊤, trivial, fun U' _ => ?_⟩
    obtain ⟨_, -, hTY⟩ := R.ok Y
    have hpY : IsProper ((R.T Y).p j) := (hTY j).2.2.2.1
    have := Y.separated
    have := Y.lft
    have := Y.qc
    have hEa : Etale (R.map a j) :=
      MorphismProperty.of_isPullback (P := @Etale) (Classical.choose_spec (R.func W Y a) j).1.flip ha
    have hEb : Etale (R.map b j) :=
      MorphismProperty.of_isPullback (P := @Etale) (Classical.choose_spec (R.func W Y b) j).1.flip hb
    have : IsReduced (pullback q (R.map a j)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced _ _ (pullback.fst q (R.map a j))
    have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.towerIdeal_comap_vertical_open_eq p T hF U V rfl rfl (U.ι ≫ q ≫ (R.T W).p j ≫ W.s) hU0 hqc d n Jv
      (hJU.trans hJv') hJV (pullback.snd q (R.map a j) ≫ (R.T Y).p j ≫ Y.s) (pullback.fst q (R.map a j))
      (θ ≫ pullback.fst q (R.map b j))
    rw [key, Scheme.IdealSheafData.comap_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VerticalPart
