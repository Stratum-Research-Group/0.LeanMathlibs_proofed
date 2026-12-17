import Desingularization.SemistableReduction.CubeCharts.CoordinateBallAtCubeCenter
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.TaylorRescaledSubstitution
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.CoordinateBallRescaling
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.existsCoordinateBallAtCubeCenter_of_centersOnCubesAndBlowups (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hRS : RegularChartLogCoordCorrespondence k)
    (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hKN : PreservesNormalizationLocalizations k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.ExistsCoordinateBallAtCubeCenter k := by
  intro Ac B υ _ jc v N hcube Ξ₁ ζ' η₀ ζ C y hst hζ' hζ hres hCn hrad hy
  have hq : Ac.F.IsAdmissibleIdeal Ac.space Ξ₁ := hst.1
  have hfacts := hFL.cubeProperties Ac B jc υ v N hcube
  have hq' : B.F.IsAdmissibleIdeal B.space (pullAlong jc Ac.space Ξ₁) := (hfacts.2.2.2.1 Ξ₁ hst).1
  have hgoodC : Desingularization.LogRegularModels.IsLogRegular Ac.uniformizerIdeal C.R := by
    obtain ⟨L, -⟩ := hRS.toLog C (Ac.uniformizerIdeal C.R) hrad
    exact ⟨L⟩
  have hgd := (hFL.cubeGood Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' hres ⟨C.R, hCn, hgoodC⟩).1
  have hgood : Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isLogRegular_of_isGoodAtCenter hC hq' hζ hgd hy
  obtain ⟨R₁, p, -, -, hR₁, hd, hp, hpR, hpU, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.exists_generators_of_dominates_isModelCenter hL Ac.pp hq hζ' hCn hCn ⟨le_rfl, subset_rfl⟩
  have hCpt := hL.base.pt C.pt
  have hπC : Ac.uniformizerIdeal C.R = Desingularization.LogRegularModels.spanIn C.R {p} := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.pullback_eq_spanIn_singleton_of_dominates hL hR₁ hp hCpt.1 hd
  have hpC : p ∈ C.R := hd.1 hpR
  have hp0 : p ≠ 0 := hpU.2.1
  obtain ⟨hπy, hyspec⟩ := hCC.1 Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' C.R y p hres hCn hy hπC
  have hyl := hL.base.spec_iff.1 hyspec
  have hgy : ∀ g ∈ jc '' (C.R : Set Ac.K) ∪ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a), g ∈ y :=
    fun g hg => hyl.2.1 (le_normalization _ (Algebra.subset_adjoin hg))
  have hCy : ∀ g ∈ C.R, jc g ∈ y := fun g hg => hgy _ (Or.inl ⟨g, hg, rfl⟩)
  have hvy : ∀ a, v a ∈ y := fun a => hgy _ (Or.inr (Or.inl ⟨a, rfl⟩))
  have hpvy : ∀ a, jc p ^ N a / v a ∈ y := fun a => hgy _ (Or.inr (Or.inr ⟨a, rfl⟩))
  have hV : IsPureTranscendentalExtension jc v := ⟨hcube.indep, hcube.gen⟩
  have hv0 : ∀ a, v a ≠ 0 := fun a => hcube.indep.ne_zero a
  obtain ⟨⟨q₀, hb0, hk0⟩, -⟩ := hRS.ball C
  obtain ⟨q, hball, hqi, hqv⟩ := exists_isCoordinateBall_extend_of_isPureTranscendental jc hFC.hDeformationExtension v hV q₀ C.coord C.isMonomialIndex hb0
  have hmon := hRS.mon C
  have hxR : ∀ r, C.x r ∈ C.R := fun r => (hmon.1 r).1
  have hPR : (∏ r, C.x r) ∈ C.R := prod_mem fun r _ => hxR r
  have hpπ : p ∈ Ac.uniformizerIdeal C.R := by rw [hπC]; exact subset_spanIn _ _ rfl
  have hπsubC : Desingularization.LogRegularModels.spanIn C.R (Ac.uniformizerIdeal C.R) ⊆ C.R := by
    rw [hπC, spanIn_spanIn]; exact spanIn_subset_of_subset (Set.singleton_subset_iff.2 hpC)
  have hprad : p ∈ Desingularization.LogRegularModels.radical C.R {∏ r, C.x r} := by
    rw [← hrad]; exact mem_radical_of_mem_spanIn hπsubC (subset_spanIn _ _ hpπ)
  have hPrad : (∏ r, C.x r) ∈ Desingularization.LogRegularModels.radical C.R {p} := by
    have h1 : (∏ r, C.x r) ∈ Desingularization.LogRegularModels.radical C.R (Ac.uniformizerIdeal C.R) := by rw [hrad]; exact self_mem_radical hPR
    obtain ⟨h2, n, hn⟩ := h1
    refine ⟨h2, n, ?_⟩
    rw [hπC, spanIn_spanIn] at hn
    exact hn
  have hpMon : C.IsMonomial p := (hmon.2.1 p hpC).2 ⟨hpC, hp0, subset_radical_of_eq_spanIn_singleton rfl hPrad⟩
  have hps : MapsToUnitMultiple (C.R : Set Ac.K) q₀ p := hmon.2.2.2.2 q₀ hb0.1 hk0 p hpMon
  have hkB' := preservesCoeffs_adjoin_image_union jc hFC.seriesExpansion_exists hFC.keep hk0.1 hps v N hv0 q hqi hqv
  obtain ⟨A₁, hA₁, hCA₁⟩ := C.pt
  have hloc₁ := (hL.base.spec_iff.1 hCA₁).2
  have hAfg := fg_map_sup_adjoin jc hA₁.1 ((Set.finite_range v).union (Set.finite_range fun a => jc p ^ N a / v a))
  have hAfrac := spansFractionField_map_sup_adjoin jc A₁ hA₁.2.1 v hcube.gen
    (Set.range v ∪ Set.range fun a => jc p ^ N a / v a) Set.subset_union_left
  have hAloc := isLocalizationOf_map_sup_adjoin jc hloc₁ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a)
  have hky : PreservesCoeffs q (y : Set B.K) := hKN q _ _ y hball.1 hAfg hAfrac hAloc hkB' hyspec
  have hjp : jc p ∈ y := hCy p hpC
  have hjp0 : jc p ≠ 0 := (map_ne_zero jc).2 hp0
  have hsc_p : MapsToUnitMultiple (y : Set B.K) q (jc p) := mapsToUnitMultiple_map_of_eq_renameInlMap jc hFC.seriesExpansion_exists hCy hps (hqi p)
  have hypt : IsPoint y := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CoordinateBallRescaling.isPoint_of_mem_normalizedBlowup hL B.F.var hq'.1 hy.1
  have hπsub : B.uniformizerIdeal y ⊆ y := by rw [hπy]; exact spanIn_subset_of_subset (Set.singleton_subset_iff.2 hjp)
  have hscales : ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y, MapsToUnitMultiple (y : Set B.K) q m := by
    intro m hm
    refine hFC.keep.kmono q hball.1 hypt hky hπsub ⟨jc p, by rw [hπy]; exact subset_spanIn _ _ rfl, hjp0⟩ ?_
      hm.1 hm.2.1 hm.2.2
    intro g hg d
    rw [hπy] at hg ⊢
    have h1 := hFC.keep.kspan q hky (S := ({jc p} : Set B.K)) (T := ({jc p} : Set B.K))
      (by rintro _ rfl; exact hasCoeffsIn_spanIn_of_mapsToUnitMultiple hsc_p) g hg
    exact mem_radical_of_mem_spanIn (by rw [spanIn_spanIn]; exact spanIn_subset_of_subset (Set.singleton_subset_iff.2 hjp))
      (subset_spanIn _ _ (h1 d))
  have hone : (1 : B.K) ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y := one_mem_monomials hπsub
  have hmono : ∀ m, m ∈ y → m ≠ 0 → jc p ∈ Desingularization.LogRegularModels.radical y {m} → m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y :=
    fun m h1 h2 h3 => ⟨h1, h2, subset_radical_of_eq_spanIn_singleton hπy h3⟩
  refine ⟨hgood, q, hball, hky, hscales, ?_⟩
  rintro ((r | j | j) | a)
  · simp only [Sum.elim_inl, LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, if_true]
    refine ⟨jc (C.x r), hmono _ (hCy _ (hxR r)) ((map_ne_zero jc).2 (C.x_ne r)) ?_, 1, hone, (div_one _).symm⟩
    refine map_mem_radical jc hCy (mem_radical_of_mem_radical_of_mem_spanIn hprad (mem_spanIn_singleton.2 ⟨∏ j ∈ Finset.univ.erase r, C.x j,
      prod_mem fun j _ => hxR j, (Finset.prod_erase_mul _ _ (Finset.mem_univ r)).symm⟩))
  · simp only [Sum.elim_inl, Sum.elim_inr, LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, Bool.false_eq_true, if_false]
    have : C.y j ∈ Desingularization.LogRegularModels.nonUnits C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact hCy _ this.1
  · simp only [Sum.elim_inl, Sum.elim_inr, LogCoordinateSystem.isMonomialIndex, LogCoordinateSystem.coord, Bool.false_eq_true, if_false]
    have := C.res.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X] at this
    exact hCy _ this.1
  · simp only [Sum.elim_inr, if_true]
    refine ⟨v a, hmono _ (hvy a) (hv0 a) ⟨hjp, N a, mem_spanIn_singleton.2 ⟨jc p ^ N a / v a, hpvy a, ?_⟩⟩,
      1, hone, (div_one _).symm⟩
    rw [div_mul_cancel₀ _ (hv0 a)]

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
