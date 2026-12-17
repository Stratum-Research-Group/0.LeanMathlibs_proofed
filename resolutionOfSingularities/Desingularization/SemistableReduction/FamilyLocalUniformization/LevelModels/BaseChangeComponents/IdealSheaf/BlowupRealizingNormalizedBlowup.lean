import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.PrincipalCenterChart
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups Desingularization.SingleBlowup Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter
universe u

theorem existsBlowupRealizingNormalizedBlowup : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupRealizingNormalizedBlowup.{u} := by
  intro k _ _ O' _ _ _ κ Z _ pz _ _ _ Ks _ _ M Zn _ Mn ν Jn ϖ' N e heft hkc hfin hcomp hsp hnc hϖ hne hNn hnor he
  have := hfin
  have hkcn : ∀ c : k, Mn.baseFunction (ν ≫ pz) (κ c) = algebraMap k Ks c := fun c =>
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFunctionCompatible k O' Z Zn Ks M Mn ν pz hcomp (κ c)).trans (hkc c)
  let MF : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Z k Ks := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ofSeparatedOverSpec M κ pz hkc
  let MnF : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k Ks := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ofSeparatedOverSpec Mn κ (ν ≫ pz) hkcn
  have hC : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.Compatible MF MnF ν := hcomp
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian pz
  have : IsLocallyNoetherian Zn := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ pz)
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace pz
  have hch := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_principalCenterChart_mem_affineOpen MF MnF ν e hC hnc κ pz heft hkc hϖ hnor Jn N hNn he
  obtain ⟨s, d, hd0, hu⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_uniform_bounds_principalCenterChart hch
  have hgA : ∀ (U : Zn.Opens) (hη : genericPoint Zn ∈ U), M.baseFunction pz ϖ' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra MnF U hη :=
    fun U hη => by
      rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseFunctionCompatible k O' Z Zn Ks M Mn ν pz hcomp ϖ']
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.baseFunction_mem_sectionsSubalgebra MnF (ν ≫ pz) U hη ϖ'
  have hJb : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines MnF (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.principalPowMulIntegralClosurePow (M.baseFunction pz ϖ') (MnF.toIdealSheaf Jn) s d) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isFinitelyGeneratedOnAffines_principalPowMulIntegralClosurePow MnF hnc Jn hne hgA hNn s d
  set b := (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf MnF hJb).map ν with hb_def
  have hsuppb : ∀ y ∈ b.support, pz y = IsLocalRing.closedPoint O' := by
    intro y hy
    by_contra hne'
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    have h1 : (1 : Ks) ∈ MF.toIdealSheaf b (MF.stalkSubalgebra y) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.toIdealSheaf_map_idealSheaf_eq_spanIn hC hJb ch (by omega) hyc]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.one_mem_spanIn_centerPowMulIntegralClosurePow ch s d ((Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isUnitIn_baseFunction_iff_ne_closedPoint MF pz hϖ y).2 hne')
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.notMemSupportOfOneMemIdeal k Ks Z MF b y h1 hy
  have hle : b ≤ e := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.le_of_toIdealSheaf_subset MF b e fun y => by
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.toIdealSheaf_map_idealSheaf_eq_spanIn hC hJb ch (by omega) hyc, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.idealEqSpanAffineSections k Z MF e ch.U ch.hη y hyc]
    intro z hz
    refine (Submodule.span_le.2 (fun f hf => ?_) :
      Submodule.span (MF.stalkSubalgebra y) (ch.centerPowMulIntegralClosurePow s d) ≤ _) hz
    obtain ⟨a, ⟨a', rfl⟩, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.exists_eq_pow_idealExponent_mul_of_le ch hs f hf
    obtain ⟨c, hc, hcm⟩ := ch.em
    exact Submodule.subset_span ⟨c * a', Ideal.mul_mem_right a' _ hc, by rw [map_mul, hcm]⟩
  have hgen : pz (genericPoint Z) ≠ IsLocalRing.closedPoint O' := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.isUnitIn_baseFunction_iff_ne_closedPoint MF pz hϖ, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.stalkSubalgebra_genericPoint_eq_top MF]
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
    (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.modelOfIsIsoOnDense MF (Desingularization.Blowup.blowup.proj b) U0 hU0).toModelOfFunctionField,
    hle, hf, hsuppb, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.compatible_modelOfIsIsoOnDense MF _ U0 hU0, fun w => ?_⟩
  obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.DominatingModel.toModelSpace_subset_blowup MF _ U0 hU0 (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.dominatedPointUnique k) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.localRingMemSpec k) b hf ⟨w, rfl⟩
  obtain ⟨ch, hyc, hs, hd⟩ := hu y
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.mem_normalizedBlowup_of_mem_spec_adjoin hne ch (by omega) hd hd0 hyc (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart.PrincipalCenter.toIdealSheaf_map_idealSheaf_eq_spanIn hC hJb ch (by omega) hyc) hj hj0 hT

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
