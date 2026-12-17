import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.AdjoinImageCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem ballProperty_of_logTaylorCalculus (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hRS : SemistableChartLogCoordinates vk)
    (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hKN : PreservesNormalizationLocalizations vk) : ExistsBallAtPullbackCenter vk := by
  intro Ac B υ _ jc v N hcube Ξ₁ ζ' η₀ ζ C y hst hζ' hζ hres hCn hrad hy
  obtain ⟨hs0, hrad⟩ := hrad
  have hq : Ac.F.IsAdmissibleIdeal Ac.variety Ξ₁ := hst.1
  have hfacts := hFL.cube_properties Ac B jc υ v N hcube
  have hq' : B.F.IsAdmissibleIdeal B.variety (pullbackIdeal jc Ac.variety Ξ₁) := (hfacts.2.2.2.1 Ξ₁ hst).1
  have hgoodC : HasLogCoordinates Ac.boundaryIdeal C.R := by
    obtain ⟨L, -⟩ := hRS.toLog C (Ac.boundaryIdeal C.R) hs0 hrad
    exact ⟨L⟩
  have hgd := (hFL.cubeGood Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' hres ⟨C.R, hCn, hgoodC⟩).1
  have hgood : HasLogCoordinates B.boundaryIdeal y := hasLogCoordinates_pullback_of_hasLogCoordinatesAtCenter hC hq' hζ hgd hy
  obtain ⟨R₁, p, -, -, hR₁, hd, hp, hpR, hpU, -⟩ := exists_boundaryGenerator_of_dominates hL Ac.pp hq hζ' hCn hCn ⟨le_rfl, subset_rfl⟩
  have hCpt := hL.base.pt C.pt
  have hπC : Ac.boundaryIdeal C.R = span C.R {p} := pullback_boundaryIdeal_eq_span_singleton hL hR₁ hp hCpt.1 hd
  have hpC : p ∈ C.R := hd.1 hpR
  have hp0 : p ≠ 0 := hpU.2.1
  obtain ⟨hπy, hyspec⟩ := hCC.1 Ac B jc υ v N hcube Ξ₁ hq ζ hζ ζ' C.R y p hres hCn hy hπC
  have hyl := hL.base.spec_iff.1 hyspec
  have hgy : ∀ g ∈ jc '' (C.R : Set Ac.K) ∪ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a), g ∈ y :=
    fun g hg => hyl.2.1 (le_normalize _ (Algebra.subset_adjoin hg))
  have hCy : ∀ g ∈ C.R, jc g ∈ y := fun g hg => hgy _ (Or.inl ⟨g, hg, rfl⟩)
  have hvy : ∀ a, v a ∈ y := fun a => hgy _ (Or.inr (Or.inl ⟨a, rfl⟩))
  have hpvy : ∀ a, jc p ^ N a / v a ∈ y := fun a => hgy _ (Or.inr (Or.inr ⟨a, rfl⟩))
  have hV : IsPurelyTranscendentalBy jc v := ⟨hcube.indep, hcube.gen⟩
  have hv0 : ∀ a, v a ≠ 0 := fun a => hcube.indep.ne_zero a
  obtain ⟨⟨q₀, hb0, hk0⟩, -⟩ := hRS.ball C
  obtain ⟨q, hball, hqi, hqv⟩ := exists_isTranslationBall_sum_extension jc hFC.hSeriesExtension v hV q₀ C.coord C.isMultiplicative hb0
  have hmon := hRS.mon C
  have hxR : ∀ r, C.x r ∈ C.R := fun r => (hmon.1 r).1
  have hx'R : ∀ j, C.x' j ∈ C.R := fun j => by
    have h1 : C.x' j ∈ nonunitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact h1.1
  have hPR : algebraMap k Ac.K C.ϖ * ∏ j, C.x' j ∈ C.R :=
    mul_mem (C.R.algebraMap_mem (⟨C.ϖ, C.ϖlt.le⟩ : vk.integer)) (prod_mem fun j _ => hx'R j)
  have hpπ : p ∈ Ac.boundaryIdeal C.R := by rw [hπC]; exact subset_span _ _ rfl
  have hπsubC : span C.R (Ac.boundaryIdeal C.R) ⊆ C.R := by
    rw [hπC, span_span]; exact span_subset_of_subset (Set.singleton_subset_iff.2 hpC)
  have hprad : p ∈ radical C.R {algebraMap k Ac.K C.ϖ * ∏ j, C.x' j} := by
    rw [← hrad]; exact mem_radical_of_mem_span hπsubC (subset_span _ _ hpπ)
  have hPrad : algebraMap k Ac.K C.ϖ * ∏ j, C.x' j ∈ radical C.R {p} := by
    have h1 : algebraMap k Ac.K C.ϖ * ∏ j, C.x' j ∈ radical C.R (Ac.boundaryIdeal C.R) := by rw [hrad]; exact self_mem_radical hPR
    obtain ⟨h2, n, hn⟩ := h1
    refine ⟨h2, n, ?_⟩
    rw [hπC, span_span] at hn
    exact hn
  have hpMon : C.IsMonomial p := (hmon.2.1 p hpC).2 ⟨hpC, hp0, subset_radical_of_span_singleton rfl hPrad⟩
  have hps : ScalesByUnit (C.R : Set Ac.K) q₀ p := hmon.2.2.2.2 q₀ hb0.1 hk0 p hpMon
  have hkB' := mapsCoeffsInto_adjoin_image_union jc hFC.seriesExpansion_exists hFC.keep hk0.1 hps v N hv0 q hqi hqv
  obtain ⟨A₁, hA₁, hCA₁⟩ := C.pt
  have hloc₁ := (hL.base.spec_iff.1 hCA₁).2
  have hAfg := fg_map_sup_adjoin jc hA₁.1 ((Set.finite_range v).union (Set.finite_range fun a => jc p ^ N a / v a))
  have hAfrac := isFractionSubalgebra_map_sup_adjoin jc A₁ hA₁.2.1 v hcube.gen
    (Set.range v ∪ Set.range fun a => jc p ^ N a / v a) Set.subset_union_left
  have hAloc := isLocalizationOf_map_sup_adjoin jc hloc₁ (Set.range v ∪ Set.range fun a => jc p ^ N a / v a)
  have hky : MapsCoeffsInto q (y : Set B.K) := hKN q _ _ y hball.1 hAfg hAfrac hAloc hkB' hyspec
  have hjp : jc p ∈ y := hCy p hpC
  have hjp0 : jc p ≠ 0 := (map_ne_zero jc).2 hp0
  have hsc_p : ScalesByUnit (y : Set B.K) q (jc p) := scalesByUnit_map_of_renameInlMap jc hFC.seriesExpansion_exists hCy hps (hqi p)
  have hypt : IsPoint y := isPt_of_mem_of_idealSheaf hL B.F.var hq'.1 hy.1
  have hπsub : B.boundaryIdeal y ⊆ y := by rw [hπy]; exact span_subset_of_subset (Set.singleton_subset_iff.2 hjp)
  have hql : MapsFieldOfDefinitionToPowerSeries vk ⇑q := hFC.transLev _ _ q hball.1 hball.2.2.2.1 hball.2.1 (CubeTowers.essFiniteType_of_isPoint hypt)
  have hscales : ∀ m ∈ monomials B.boundaryIdeal y, ScalesByUnit (y : Set B.K) q m := by
    intro m hm
    obtain ⟨-, n, hn⟩ := hm.2.2 (show jc p ∈ B.boundaryIdeal y by rw [hπy]; exact subset_span _ _ rfl)
    obtain ⟨c, hc, hcm⟩ := mem_span_singleton.1 hn
    have hpn : ScalesByUnit (y : Set B.K) q (jc p ^ n) := by
      have h1 := TranslationBall.scalesByUnit_zpow hFC.seriesExpansion_exists hjp0 hsc_p (n : ℤ)
      rwa [zpow_natCast] at h1
    have hne : m * c ≠ 0 := by rw [mul_comm, ← hcm]; exact pow_ne_zero n hjp0
    exact hFC.keep.kmono q hball.1 hql hypt hky hm.1 hc hne (by rw [mul_comm, ← hcm]; exact hpn)
  have hone : (1 : B.K) ∈ monomials B.boundaryIdeal y := one_mem_monomials hπsub
  have hmono : ∀ m, m ∈ y → m ≠ 0 → jc p ∈ radical y {m} → m ∈ monomials B.boundaryIdeal y :=
    fun m h1 h2 h3 => ⟨h1, h2, subset_radical_of_span_singleton hπy h3⟩
  refine ⟨hgood, q, hball, hky, hscales, ?_⟩
  rintro ((r | j | j | j) | a)
  · simp only [Sum.elim_inl, FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, if_true]
    refine ⟨jc (C.x r), hmono _ (hCy _ (hxR r)) ((map_ne_zero jc).2 (C.x_ne r)) ?_, 1, hone, (div_one _).symm⟩
    have hX0 : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i
    have hE := Finset.prod_erase_mul Finset.univ C.x (Finset.mem_univ r)
    refine map_mem_radical jc hCy (mem_radical_singleton_trans hprad (mem_span_singleton.2
      ⟨algebraMap k Ac.K C.ϖ / (∏ i, C.x i) * (∏ j ∈ Finset.univ.erase r, C.x j) * ∏ j, C.x' j,
      mul_mem (mul_mem C.x0 (prod_mem fun j _ => hxR j)) (prod_mem fun j _ => hx'R j), ?_⟩))
    rw [show algebraMap k Ac.K C.ϖ / (∏ i, C.x i) * (∏ j ∈ Finset.univ.erase r, C.x j) * (∏ j, C.x' j) * C.x r =
      algebraMap k Ac.K C.ϖ / (∏ i, C.x i) * ((∏ j ∈ Finset.univ.erase r, C.x j) * C.x r) * ∏ j, C.x' j by ring,
      hE, div_mul_cancel₀ _ hX0]
  · simp only [Sum.elim_inl, Sum.elim_inr, FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Bool.false_eq_true, if_false]
    have : C.y j ∈ nonunitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    exact hCy _ this.1
  · simp only [Sum.elim_inl, Sum.elim_inr, FramedSemistableRing.isMultiplicative, FramedSemistableRing.coord, Bool.false_eq_true, if_false]
    have hX : IsPrimitive vk (MvPolynomial.X j : MvPolynomial (Fin C.d) k) := by
      classical
      refine ⟨fun m => ?_, Finsupp.single j 1, by simp [MvPolynomial.coeff_X]⟩
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp
    have := C.res.1 (MvPolynomial.X j) hX
    rw [MvPolynomial.aeval_X] at this
    exact hCy _ this.1
  · exact absurd j.2 (by omega)
  · simp only [Sum.elim_inr, if_true]
    refine ⟨v a, hmono _ (hvy a) (hv0 a) ⟨hjp, N a, mem_span_singleton.2 ⟨jc p ^ N a / v a, hpvy a, ?_⟩⟩,
      1, hone, (div_one _).symm⟩
    rw [div_mul_cancel₀ _ (hv0 a)]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves
