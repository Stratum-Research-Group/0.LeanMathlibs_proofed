import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.NormalizedBlowupChart
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.IntegralClosureOfPowers Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.BlowupModels Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart Desingularization.SemistableReduction.BlowupModels.NormalizedBlowupChart.PrincipalCenter
universe u

theorem exists_idealBlowup_eq_normalizedBlowup : ExistsIdealBlowupEqNormalizedBlowup.{u} := by
  intro k _ vk _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M Zn _ Mn ν Jn ϖ' N e hK hfn hfin hcomp hsp hnc hϖ hne hNn hnor he
  have := hfin
  have hfnn : ∀ y : O', Mn.baseFunction (ν ≫ pz) y = algebraMap k Ks (κ y : k) := fun y =>
    (baseFunctionEq_of_compatible k vk O' Z Zn Ks M Mn ν pz hcomp y).trans (hfn y)
  let MF : SeparatedModel Z vk Ks := ofSeparatedOver M κ pz hfn
  let MnF : SeparatedModel Zn vk Ks := ofSeparatedOver Mn κ (ν ≫ pz) hfnn
  have hC : IsCompatible MF MnF ν := hcomp
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian pz
  have : IsLocallyNoetherian Zn := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ pz)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace pz
  have hch := exists_chart_mem_affineOpen MF MnF ν e hK hC hnc κ pz hfn hϖ hnor Jn N hNn he
  obtain ⟨s, d, hd0, hu⟩ := exists_uniform_bounds_of_forall_exists_chart hch
  have hgA : ∀ (U : Zn.Opens) (hη : genericPoint Zn ∈ U), M.baseFunction pz ϖ' ∈ SectionsImage.sectionsImage MnF U hη :=
    fun U hη => by
      rw [← baseFunctionEq_of_compatible k vk O' Z Zn Ks M Mn ν pz hcomp ϖ']
      exact baseFunction_mem_sectionsImage MnF (ν ≫ pz) U hη ϖ'
  have hJb : SectionsImage.IsLocallyFinitelyGenerated MnF (principalPowMulIntegralClosurePow (M.baseFunction pz ϖ') (MnF.idealOfIdealSheaf Jn) s d) :=
    isLocallyFinitelyGenerated_principalPowMulIntegralClosurePow hK MnF hnc Jn hne hgA hNn s d
  set b := (SectionsImage.idealSheaf MnF hJb).map ν with hb_def
  have hsuppb : ∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O' := by
    intro y hy
    by_contra hne'
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    have h1 : (1 : Ks) ∈ MF.idealOfIdealSheaf b (MF.stalkSubalgebra y) := by
      rw [idealOfIdealSheaf_map_eq_chart_span hK hC hJb ch (by omega) hyc]
      exact one_mem_span_centerPowMulClosurePow_of_isUnitIn hK ch s d ((isUnitIn_baseFunction_uniformizer_iff_ne_closedPoint MF pz hϖ y).2 hne')
    exact notMemSupportOfOneMemIdeal k Ks Z MF b y h1 hy
  have hle : b ≤ e := le_of_idealOfIdealSheaf_subset MF b e fun y => by
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [idealOfIdealSheaf_map_eq_chart_span hK hC hJb ch (by omega) hyc, idealEqSpanAffineSections k Z MF e ch.U ch.hη y hyc]
    intro z hz
    refine (Submodule.span_le.2 (fun f hf => ?_) :
      Submodule.span (MF.stalkSubalgebra y) (ch.centerPowMulClosurePow s d) ≤ _) hz
    obtain ⟨a, ⟨a', rfl⟩, rfl⟩ := exists_eq_pow_exceptionalExponent_mul_of_mem hK ch hs f hf
    obtain ⟨c, hc, hcm⟩ := ch.em
    exact Submodule.subset_span ⟨c * a', Ideal.mul_mem_right a' _ hc, by rw [map_mul, hcm]⟩
  have hgen : pz (genericPoint Z) ≠ IsLocalRing.closedPoint O' := by
    rw [← isUnitIn_baseFunction_uniformizer_iff_ne_closedPoint MF pz hϖ, stalkSubalgebra_genericPoint_eq_top MF]
    exact ⟨Algebra.mem_top, hne, Algebra.mem_top⟩
  have hsupp' : (b.support : Set Z) ≠ Set.univ := fun h =>
    hgen (hsuppb _ (by rw [← SetLike.mem_coe, h]; trivial))
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj b
  have hprop : IsProper (Desingularization.Blowup.blowup.proj b) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict Z (Desingularization.Blowup.blowup b) (Desingularization.Blowup.blowup.proj b) b hf hsupp'
  have := hint
  have := hiso
  refine ⟨b, Desingularization.Blowup.blowup b, Desingularization.Blowup.blowup.proj b, hint,
    (DominatingModel.birationalModel MF (Desingularization.Blowup.blowup.proj b) U0 hU0).toValuedFunctionFieldModel,
    hle, hf, hsuppb, DominatingModel.isCompatible_birationalModel MF _ U0 hU0, fun w => ?_⟩
  obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ :=
    DominatingModel.birationalModel_stalkSpace_subset_blowup MF _ U0 hU0 (dominatingPointUnique k) (localRingMemSpecSelf k) b hf ⟨w, rfl⟩
  obtain ⟨ch, hyc, hs, hd⟩ := hu y
  exact mem_normalizedBlowup_of_mem_spec_adjoin hK hne ch (by omega) hd hd0 hyc (idealOfIdealSheaf_map_eq_chart_span hK hC hJb ch (by omega) hyc) hj hj0 hT

end Desingularization.SemistableReduction.LevelIdeals
