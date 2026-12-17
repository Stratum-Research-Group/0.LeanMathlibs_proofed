import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.RadicalInMap
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TranslationBalls
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsTranslationBallAtCubeCenter_of_centersOnCubesAndBlowups (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hRS : RegularChartLogCoord k)
    (hCC : CentersOnCubesAndBlowups k) (hKN : KeepsNormalizationOfKeeps k) : ExistsTranslationBallAtCubeCenter k := by
  intro Ac B υ _ jc v N hcube Ξ₁ ζ' η₀ ζ C y hst hζ' hζ hres hCn hrad hy
  have hq : Ac.F.IsAdmissibleIdeal Ac.space Ξ₁ := hst.1
  have hfacts := hFL.cubeProperties Ac B jc υ v N hcube
  have hq' : B.F.IsAdmissibleIdeal B.space (pullbackIdeal jc Ac.space Ξ₁) := (hfacts.2.2.2.1 Ξ₁ hst).1
  have hgoodC : IsLogRegular Ac.boundaryIdeal C.R := by
    obtain ⟨L, -⟩ := hRS.toLog C (Ac.boundaryIdeal C.R) hrad
    exact ⟨L⟩
  have hgd := (hFL.cubeGood Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' hres ⟨C.R, hCn, hgoodC⟩).1
  have hgood : IsLogRegular B.boundaryIdeal y := isLogRegular_of_isLogRegularAtCenter hC hq' hζ hgd hy
  obtain ⟨R₁, p, -, -, hR₁, hd, hp, hpR, hpU, -⟩ := exists_principal_chart_of_dominates hL Ac.pp hq hζ' hCn hCn ⟨le_rfl, subset_rfl⟩
  have hCpt := hL.base.pt C.pt
  have hπC : Ac.boundaryIdeal C.R = spanIn C.R {p} := pullback_boundaryIdeal_eq_spanIn_singleton hL hR₁ hp hCpt.1 hd
  have hpC : p ∈ C.R := hd.1 hpR
  have hp0 : p ≠ 0 := hpU.2.1
  obtain ⟨hπy, hyspec⟩ := hCC.1 Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' C.R y p hres hCn hy hπC
  have hyl := hL.base.spec_iff.1 hyspec
  have hgy : ∀ g ∈ jc '' (C.R : Set Ac.K) ∪ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a), g ∈ y :=
    fun g hg => hyl.2.1 (le_normalization _ (Algebra.subset_adjoin hg))
  have hCy : ∀ g ∈ C.R, jc g ∈ y := fun g hg => hgy _ (Or.inl ⟨g, hg, rfl⟩)
  have hvy : ∀ a, v a ∈ y := fun a => hgy _ (Or.inr (Or.inl ⟨a, rfl⟩))
  have hpvy : ∀ a, jc p ^ N a / v a ∈ y := fun a => hgy _ (Or.inr (Or.inr ⟨a, rfl⟩))
  have hV : IsPureTranscendentalBy jc v := ⟨hcube.indep, hcube.gen⟩
  have hv0 : ∀ a, v a ≠ 0 := fun a => hcube.indep.ne_zero a
  obtain ⟨⟨q₀, hb0, hk0⟩, -⟩ := hRS.ball C
  obtain ⟨q, hball, hqi, hqv⟩ := exists_isTranslationBall_of_isPureTranscendentalBy jc hFC.hSeriesHomExtension v hV q₀ C.coord C.isLogCoord hb0
  have hmon := hRS.mon C
  have hxR : ∀ r, C.x r ∈ C.R := fun r => (hmon.1 r).1
  have hPR : (∏ r, C.x r) ∈ C.R := prod_mem fun r _ => hxR r
  have hpπ : p ∈ Ac.boundaryIdeal C.R := by rw [hπC]; exact subset_spanIn _ _ rfl
  have hπsubC : spanIn C.R (Ac.boundaryIdeal C.R) ⊆ C.R := by
    rw [hπC, spanIn_spanIn]; exact spanIn_subset (Set.singleton_subset_iff.2 hpC)
  have hprad : p ∈ radicalIn C.R {∏ r, C.x r} := by
    rw [← hrad]; exact mem_radicalIn_of_mem_spanIn hπsubC (subset_spanIn _ _ hpπ)
  have hPrad : (∏ r, C.x r) ∈ radicalIn C.R {p} := by
    have h1 : (∏ r, C.x r) ∈ radicalIn C.R (Ac.boundaryIdeal C.R) := by rw [hrad]; exact self_mem_radicalIn hPR
    obtain ⟨h2, n, hn⟩ := h1
    refine ⟨h2, n, ?_⟩
    rw [hπC, spanIn_spanIn] at hn
    exact hn
  have hpMon : C.IsMonomial p := (hmon.2.1 p hpC).2 ⟨hpC, hp0, subset_radicalIn_of_eq_spanIn_singleton rfl hPrad⟩
  have hps : IsUnitMultiple (C.R : Set Ac.K) q₀ p := hmon.2.2.2.2 q₀ hb0.1 hk0 p hpMon
  have hkB' := preserves_adjoin_image_union_of_preserves jc hFC.seriesExpansion_exists hFC.keep hk0.1 hps v N hv0 q hqi hqv
  obtain ⟨A₁, hA₁, hCA₁⟩ := C.pt
  have hloc₁ := (hL.base.spec_iff.1 hCA₁).2
  have hAfg := fg_map_sup_adjoin jc hA₁.1 ((Set.finite_range v).union (Set.finite_range fun a => jc p ^ N a / v a))
  have hAfrac := isFractionSubalgebra_map_sup_adjoin jc A₁ hA₁.2.1 v hcube.gen
    (Set.range v ∪ Set.range fun a => jc p ^ N a / v a) Set.subset_union_left
  have hAloc := isLocalizationOf_map_sup_adjoin jc hloc₁ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a)
  have hky : Preserves q (y : Set B.K) := hKN q _ _ y hball.1 hAfg hAfrac hAloc hkB' hyspec
  have hjp : jc p ∈ y := hCy p hpC
  have hjp0 : jc p ≠ 0 := (map_ne_zero jc).2 hp0
  have hsc_p : IsUnitMultiple (y : Set B.K) q (jc p) := isUnitMultiple_map_of_eq_renameInlMap jc hFC.seriesExpansion_exists hCy hps (hqi p)
  have hypt : IsPoint y := isPoint_of_mem_normalizedBlowup hL B.F.var hq'.1 hy.1
  have hπsub : B.boundaryIdeal y ⊆ y := by rw [hπy]; exact spanIn_subset (Set.singleton_subset_iff.2 hjp)
  have hscales : ∀ m ∈ monomials B.boundaryIdeal y, IsUnitMultiple (y : Set B.K) q m := by
    intro m hm
    refine hFC.keep.kmono q hball.1 hypt hky hπsub ⟨jc p, by rw [hπy]; exact subset_spanIn _ _ rfl, hjp0⟩ ?_
      hm.1 hm.2.1 hm.2.2
    intro g hg d
    rw [hπy] at hg ⊢
    have h1 := hFC.keep.kspan q hky (S := ({jc p} : Set B.K)) (T := ({jc p} : Set B.K))
      (by rintro _ rfl; exact hasCoeffsIn_spanIn_of_isUnitMultiple hsc_p) g hg
    exact mem_radicalIn_of_mem_spanIn (by rw [spanIn_spanIn]; exact spanIn_subset (Set.singleton_subset_iff.2 hjp))
      (subset_spanIn _ _ (h1 d))
  have hone : (1 : B.K) ∈ monomials B.boundaryIdeal y := one_mem_monomials hπsub
  have hmono : ∀ m, m ∈ y → m ≠ 0 → jc p ∈ radicalIn y {m} → m ∈ monomials B.boundaryIdeal y :=
    fun m h1 h2 h3 => ⟨h1, h2, subset_radicalIn_of_eq_spanIn_singleton hπy h3⟩
  refine ⟨hgood, q, hball, hky, hscales, ?_⟩
  rintro ((r | j | j) | a)
  · simp only [Sum.elim_inl, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, if_true]
    refine ⟨jc (C.x r), hmono _ (hCy _ (hxR r)) ((map_ne_zero jc).2 (C.x_ne r)) ?_, 1, hone, (div_one _).symm⟩
    refine map_mem_radicalIn_map jc hCy (mem_radicalIn_of_mem_spanIn_singleton hprad (mem_spanIn_singleton.2 ⟨∏ j ∈ Finset.univ.erase r, C.x j,
      prod_mem fun j _ => hxR j, (Finset.prod_erase_mul _ _ (Finset.mem_univ r)).symm⟩))
  · simp only [Sum.elim_inl, Sum.elim_inr, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, Bool.false_eq_true, if_false]
    have : C.y j ∈ nonUnitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact hCy _ this.1
  · simp only [Sum.elim_inl, Sum.elim_inr, LogRegularLocalRing.isLogCoord, LogRegularLocalRing.coord, Bool.false_eq_true, if_false]
    have := Desingularization.LogResolution.FFiniteRings.PDegree.isUnitIn_aeval_X_of_isResiduePBasisLift C.dim.1 C.res j
    rw [MvPolynomial.aeval_X] at this
    exact hCy _ this.1
  · simp only [Sum.elim_inr, if_true]
    refine ⟨v a, hmono _ (hvy a) (hv0 a) ⟨hjp, N a, mem_spanIn_singleton.2 ⟨jc p ^ N a / v a, hpvy a, ?_⟩⟩,
      1, hone, (div_one _).symm⟩
    rw [div_mul_cancel₀ _ (hv0 a)]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
