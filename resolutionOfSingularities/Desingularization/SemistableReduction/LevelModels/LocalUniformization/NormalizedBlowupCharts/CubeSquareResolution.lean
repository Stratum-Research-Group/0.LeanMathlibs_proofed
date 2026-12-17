import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.VariableRescaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves in
theorem mapsFieldOfDefinitionToPowerSeries_rescaleComp {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
    {σ : Type} (q : PowerSeriesHom vk K σ) (hq : MapsFieldOfDefinitionToPowerSeries vk ⇑q) (l : σ) (α : PowerSeriesHom vk K Unit) (hα : IsDeformationMap α)
    (hco : ∀ f (a : ℕ), coeff (Finsupp.single l a) (q f) = coeff (Finsupp.single () a) (α f)) (v : K) :
    MapsFieldOfDefinitionToPowerSeries vk ⇑(rescaleComp v α) := by
  classical
  obtain ⟨K₀, hK₀, hq⟩ := hq
  obtain ⟨C₀, hC, hmem⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hK₀ {v}
  have hv := hmem v (Finset.mem_singleton_self v)
  refine mapsFieldOfDefinitionToPowerSeries_of_generators (rescaleComp v α) (isDeformationMap_rescaleComp v α hα) hC ((K₀ : Set K) ∪ algebraMap k K '' (C₀ : Set k)) le_rfl ?_
  rintro f (hf | ⟨c, hc, rfl⟩) d
  · have hd : coeff d (α f) ∈ K₀ := by
      have e : d = Finsupp.single () (d ()) := by ext u; simp
      rw [e, ← hco]; exact hq f hf _
    rw [rescaleComp_apply, rescaleBy, coeff_rescale, Finsupp.prod]
    exact mul_mem (prod_mem fun _ _ => pow_mem hv _) (Subfield.subset_closure (Or.inl hd))
  · rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
    · exact zero_mem _

open Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeSquareResolves in
theorem cubeSquareResolves_of_properties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk)
    (hCa : CubeTowers.LogTaylorCalculus vk) (hGE : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hAC : BallIsProductOfAxes vk) (hRF : RhoCharacterization vk) (hRB : LogBallRingProperty vk)
    (hOr : StableBlowupOrdersMonomials vk) (hDi : HomogeneousShiftDictionary vk) (hHA : HasseOperatorsLowerWeights vk) (hSq : GaussPointsOfCubeSquare vk) (hMC : MonomialsMapUnderCube vk) (hIM : IntegralClosureMul vk)
    (hPC : IsPrincipalAtPullbackCube vk) (hHM : ExistsMonomialIntegralClosureOfProduct vk) (hBB : ExistsBallAtPullbackCenter vk) (hTK : TorusMapsCoeffsIntoNormalizedBlowup vk) (hAD : DeformationPreservesLogBlowupOfCube vk) (hVC : RemainingVariablesFree vk)
    (hLogBlowupPullbackCube : LogBlowupPullbackCube vk) : CubeSquareResolves vk := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin X υ _ N c AU B iU u jc jU η' hc hsq hgη hθ
  classical
  obtain ⟨I, z, hIst, hzI, hgz, hJ0z, hJdz, hγ⟩ := hθ
  choose cp κ ℓ Fz hκic hκμ hℓ hFz hax using hγ
  let vv : (γ : X.Γ) → (X.C γ).CoordIndex → B.K := fun γ l =>
    jU (u (ℓ γ l)) * jc (∏ b, μ b ^ X.e γ l b) / jU (κ γ (∏ b, μ b ^ X.e γ l b))
  let S : Finset B.K := insert 1 (Finset.univ.image fun p : (Σ γ, (X.C γ).CoordIndex) => vv p.1 p.2)
  have hIidl : IsCoherentIdealSheaf AU.variety I := hIst.1.1
  have hzPt : IsPoint z := isPoint_of_mem_normalizedBlowup hL AU.F.var hIidl hzI.1
  have hzL : IsLocalSubalgebra z := (hL.base.pt hzPt).1
  have hzover := exists_dominated_of_mem_normalizedBlowup hzI.1
  have hMU := hMC A₀ AU iU υ u N hsq.cU z hzL hzover
  have hπz : AU.boundaryIdeal z ⊆ z := pullback_boundaryIdeal_subset hL AU.F z
  have hu0 : ∀ a, jU (u a) ≠ 0 := fun a => (map_ne_zero jU).2 (hMU.1 a).2.1
  have hSform : ∀ f ∈ S, ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, ∃ n : ι → ℤ,
      f = jU a / jU b * ∏ t, jc (μ t) ^ n t := by
    intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨1, one_mem_monomials hπz, 1, one_mem_monomials hπz, 0, by simp⟩
    · obtain ⟨⟨γ, l⟩, -, rfl⟩ := Finset.mem_image.1 hf
      refine ⟨u (ℓ γ l) * ∏ b, u (cp γ b) ^ (-(X.e γ l b)).toNat,
        mul_mem_monomials (hMU.1 _) (prod_mem_monomials hπz _ _ fun b _ => pow_mem_monomials hπz (hMU.1 _) _),
        ∏ b, u (cp γ b) ^ (X.e γ l b).toNat, prod_mem_monomials hπz _ _ fun b _ => pow_mem_monomials hπz (hMU.1 _) _,
        X.e γ l, ?_⟩
      show jU (u (ℓ γ l)) * jc (∏ b, μ b ^ X.e γ l b) / jU (κ γ (∏ b, μ b ^ X.e γ l b)) = _
      have h1 : jU (κ γ (∏ b, μ b ^ X.e γ l b)) = ∏ b, jU (u (cp γ b)) ^ X.e γ l b := by
        rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun b _ => ?_
        rw [map_zpow₀, map_zpow₀, (hκμ γ b).1]
      rw [h1, prod_zpow_eq_div_prod_pow _ _ _ (fun b => hu0 _), map_prod]
      simp only [map_mul, map_prod, map_pow, map_zpow₀]
      have h2 : ∏ b, jU (u (cp γ b)) ^ (X.e γ l b).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      have h3 : ∏ b, jU (u (cp γ b)) ^ (-(X.e γ l b)).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      field_simp
  obtain ⟨O, hOst, hO⟩ := hOr AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I z S hIst hzI.1 hSform
  obtain ⟨P, hPst, hPpull, hPmono⟩ := hHM A₀ Ac AU B ι υ ic μ iU u N jc jU X.Ξ₁ X.S X.J X.n z hin.cube hsq X.st
    X.J_st X.hom hzL hzover hJdz
  set W₀ := pullbackIdeal jU AU.variety I with hW₀
  set t₁ := pullbackIdeal jc Ac.variety X.Ξ₁ with ht₁
  set W := idealMul (idealMul W₀ (idealMul t₁ P)) O with hWdef
  have hW₀st : B.IsStableIdeal W₀ := (hFL.cube_properties AU B jU ι _ _ hsq.BU).2.2.2.1 I hIst
  have ht₁st : B.IsStableIdeal t₁ := (hFL.cube_properties Ac B jc υ _ _ hsq.Bc).2.2.2.1 X.Ξ₁ X.st
  have hmul : ∀ a b, B.IsStableIdeal a → B.IsStableIdeal b → B.IsStableIdeal (idealMul a b) := fun a b ha hb => ((hCa.see.st B).2.2 a b ha hb).1
  have hWst : B.IsStableIdeal W := hmul _ _ (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)) hOst
  refine ⟨W, hWst, fun r hr ζ hζ => ?_⟩
  obtain ⟨hη't, hζt, hζη', ζ', hζ't, hζ'g, hζζ'⟩ :=
    hSq A₀ Ac AU B ι υ ic μ iU u N jc jU c r η η' ζ hin.cube hsq hin.mem hc hr hgη hζ
  obtain ⟨y₀, hy₀, -⟩ := hCa.cn.ex hW₀st.1 hζt
  have hgd₀ : HasLogCoordinatesAtCenter B.F W₀ ζ :=
    (hFL.cubeGood AU B jU ι _ _ hsq.BU I hIst.1 ζ hζt η' hζη'.1 ⟨z, hzI, hgz⟩).1
  have hgy₀ : HasLogCoordinates B.boundaryIdeal y₀ := hasLogCoordinates_of_hasLogCoordinatesAtCenter hCa hW₀st.1 hζt hgd₀ hy₀
  have hy₀z : Dominates y₀ (z.map jU) := by
    obtain ⟨w, -, hres, -, -, hdom⟩ := (hFL.cube_properties AU B jU ι _ _ hsq.BU).2.2.2.2.2.2.1 ζ hζt
    rw [isRestriction_unique hres hζη'.1] at hdom
    exact hdom I hIst.1 z y₀ hzI hy₀
  obtain ⟨x, hx, -⟩ := hCa.cn.ex hWst.1 hζt
  have hprW : IsPrincipalAt (pullback B.variety W) x := (hL.normalizedBlowup_properties.var B.F.var hWst.1.1).2.2.1 x hx.1
  have hQ1 : B.F.IsAdmissibleIdeal B.variety (idealMul W₀ (idealMul t₁ P)) := (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)).1
  have hQ2 : B.F.IsAdmissibleIdeal B.variety (idealMul t₁ P) := (hmul _ _ ht₁st hPst).1
  obtain ⟨hpr1, hprO⟩ := (hCa.cn.pr_mul hWst.1 hQ1 hOst.1 hx.1).1 hprW
  obtain ⟨hprW₀, hpr2⟩ := (hCa.cn.pr_mul hWst.1 hW₀st.1 hQ2 hx.1).1 hpr1
  obtain ⟨hprt₁, hprP⟩ := (hCa.cn.pr_mul hWst.1 ht₁st.1 hPst.1 hx.1).1 hpr2
  have hxy₀ : Dominates x y₀ := (hCa.cn.dom hW₀st.1 hWst.1 hζt hy₀ hx).2 hprW₀
  have hxPt : IsPoint x := isPoint_of_mem_normalizedBlowup hL B.F.var hWst.1.1 hx.1
  have hxL : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hy₀Pt : IsPoint y₀ := isPoint_of_mem_normalizedBlowup hL B.F.var hW₀st.1.1 hy₀.1
  have hy₀L : IsLocalSubalgebra y₀ := (hL.base.pt hy₀Pt).1
  obtain ⟨Ry₀, hRy₀, hdRy₀⟩ := exists_dominated_of_mem_normalizedBlowup hy₀.1
  obtain ⟨Rx, hRx, hdRx⟩ := exists_dominated_of_mem_normalizedBlowup hx.1
  have hxz : Dominates x (z.map jU) := dominates_trans hxy₀ hy₀z
  have hTicl : ∃ T ⊆ monomials B.boundaryIdeal y₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback B.variety W y₀) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ T := by
    obtain ⟨m₀, hm₀, hm₀g, -⟩ := hCa.cn.pr_mono hW₀st.1 hW₀st.1 hy₀.1
      ((hL.normalizedBlowup_properties.var B.F.var hW₀st.1.1).2.2.1 y₀ hy₀.1)
    obtain ⟨TH, hTH, hTHicl⟩ := hPmono y₀ hy₀Pt ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z
    obtain ⟨TO, hTO, -, hTOg⟩ := (hO y₀ hy₀L ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z).1
    have hops := fun (I' J' : IdealSheaf vk B.K) => (hL.idls.pull_ops (W := B.variety) (I := I') (J := J') B.F.var hy₀L
      ⟨Ry₀, hRy₀, hdRy₀⟩).1
    have e1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ (pullback B.variety (idealMul W₀ (idealMul t₁ P)) y₀) =
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal y₀ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b} := by
      have h := hIM y₀ (pullback B.variety W₀ y₀) (pullback B.variety (idealMul t₁ P) y₀) {m₀} TH hy₀Pt (by rw [hm₀g, integralClosureIdeal_span]) hTHicl
      rw [span_pullback, span_pullback] at h
      rw [hops, idealMul, integralClosureIdeal_span]
      exact h
    refine ⟨{f | ∃ a ∈ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b}, ∃ b ∈ TO, f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ⟨a', rfl, b', hb', rfl⟩, b, hb, rfl⟩
      exact mul_mem_monomials (mul_mem_monomials hm₀ (hTH hb')) (hTO hb)
    · have h := hIM y₀ (pullback B.variety (idealMul W₀ (idealMul t₁ P)) y₀) (pullback B.variety O y₀) _ TO hy₀Pt e1 (by rw [hTOg, integralClosureIdeal_span])
      rw [span_pullback, span_pullback] at h
      rw [hWdef, hops, idealMul, integralClosureIdeal_span]
      exact h
  obtain ⟨T, hT, hTe⟩ := hTicl
  have hLB₀ : IsPointOfLogBlowup B.boundaryIdeal y₀ x := hCa.lb.mono hW₀st.1 hWst.1 hζt hy₀ hx hxy₀ hT hTe
  have hgx : HasLogCoordinates B.boundaryIdeal x := (hCa.lb.good B.pp hW₀st.1 hWst.1 hζt hy₀ hx hgy₀ hLB₀).1
  refine ⟨⟨x, hx, hgx⟩, ⟨x, hx, hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq J₀ hin.stJ z x hzL hzover hxPt
    ⟨Rx, hRx, hdRx⟩ hxz hJ0z⟩, fun hrQ => ?_⟩
  obtain ⟨γ, hcen, hbnd⟩ := X.cover r hrQ ζ' hζ'g
  obtain ⟨-, -, hCnγ, hrad, htform, heform, -⟩ := X.cell γ
  have hCnR : IsCenterOnModel Ac.F X.Ξ₁ ζ' (X.C γ).R := ⟨hCnγ.1, hcen⟩
  obtain ⟨y, hy, -⟩ := hCa.cn.ex ht₁st.1 hζt
  obtain ⟨hgy, q, hball, hqy, hsc, hs⟩ := hBB Ac B υ jc (fun a => jU (u a)) N hsq.Bc X.Ξ₁ ζ' (X.ζ γ) ζ (X.C γ) y X.st
    hζ't hζt hζζ'.1 hCnR hrad hy
  have hxy : Dominates x y := (hCa.cn.dom ht₁st.1 hWst.1 hζt hy hx).2 hprt₁
  have hVars0 : IsPurelyTranscendentalBy (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) := ⟨hsq.B0.indep, hsq.B0.gen⟩
  have hpos : ∀ a, 0 < Sum.elim r c a := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hr b).1
    · exact lt_trans (Real.exp_pos _) (hc a).1
  have hUV := (hGE.top hVars0 hζ hpos).2
  have hUμ : ∀ b, IsUnitIn ζ.R (jc (μ b)) := fun b => hUV (Sum.inl b)
  have hUu : ∀ a, IsUnitIn ζ.R (jU (u a)) := fun a => hUV (Sum.inr a)
  have hvμ : ∀ b, ζ.v (jc (μ b)) = r b := fun b => hζ.2.2.1 (Sum.inl b)
  have hvu : ∀ a, ζ.v (jU (u a)) = c a := fun a => hζ.2.2.1 (Sum.inr a)
  have hvvform : ∀ γ' l, vv γ' l = jU (u (ℓ γ' l)) * (∏ b, jc (μ b) ^ X.e γ' l b) /
      ∏ b, jU (u (cp γ' b)) ^ X.e γ' l b := by
    intro γ' l
    show jU (u (ℓ γ' l)) * jc (∏ b, μ b ^ X.e γ' l b) / jU (κ γ' (∏ b, μ b ^ X.e γ' l b)) = _
    rw [map_prod, map_prod, map_prod]
    simp only [map_zpow₀, (hκμ γ' _).1]
  have hUvv : ∀ l, IsUnitIn ζ.R (vv γ l) := by
    intro l; rw [hvvform]
    exact isUnitIn_div (isUnitIn_mul (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _))
      (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUu _) _)
  have hvvv : ∀ l, ζ.v (vv γ l) = c (ℓ γ l) * ∏ b, (r b / X.r γ b) ^ X.e γ l b := by
    intro l; rw [hvvform]
    rw [toFun_div ζ (isUnitIn_mul (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _))
      (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUu _) _),
      toFun_mul ζ (hUu _) (isUnitIn_prod _ _ fun b _ => isUnitIn_zpow (hUμ b) _),
      toFun_prod ζ _ _ fun b _ => isUnitIn_zpow (hUμ b) _, toFun_prod ζ _ _ fun b _ => isUnitIn_zpow (hUu _) _, hvu]
    simp only [toFun_zpow ζ (hUμ _), toFun_zpow ζ (hUu _), hvμ, hvu, (hκμ γ _).2, div_zpow]
    rw [Finset.prod_div_distrib, mul_div_assoc]
  obtain ⟨l₀, hFl₀, hl₀1, hl₀min⟩ := exists_minimizing_mul_le_one_of_pred (Fz γ) (fun l => c (ℓ γ l))
    (fun l => ∏ b, (r b / X.r γ b) ^ X.e γ l b) X.D X.D_ge (fun l => lt_trans (Real.exp_pos _) (hc _).1) hbnd (hFz γ)
  set v₀ := vv γ l₀ with hv₀
  have hOx := (hO x hxL ⟨Rx, hRx, hdRx⟩ hxz).2 hprO
  have hvvS : ∀ l, vv γ l ∈ S := fun l => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨γ, l⟩, Finset.mem_univ _, rfl⟩)
  have h1S : (1 : B.K) ∈ S := Finset.mem_insert_self _ _
  have hv₀x : v₀ ∈ x := by
    have h := hOx v₀ (hvvS l₀) 1 h1S
    rw [div_one, one_div] at h
    exact mem_of_toFun_le_one_of_comparable hx.2 (hUvv l₀) (by rw [hvvv]; exact hl₀1) h
  have hv₀l : ∀ l, v₀ / vv γ l ∈ x := by
    intro l
    have h := hOx v₀ (hvvS l₀) (vv γ l) (hvvS l)
    rw [← inv_div v₀ (vv γ l)] at h
    refine mem_of_toFun_le_one_of_comparable hx.2 (isUnitIn_div (hUvv l₀) (hUvv l)) ?_ h
    rw [toFun_div ζ (hUvv l₀) (hUvv l), div_le_one (toFun_pos ζ (hUvv l)), hvvv, hvvv]
    exact hl₀min l
  have hVc : IsPurelyTranscendentalBy jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  choose αc hαc _hαcK using (hRS.ball (X.C γ)).2.1
  choose αB hαBm hαBe using fun l => (hGE.extM hVc).1 (αc l) (hαc l).1
  choose θ hθm hθi hθv using fun a => exists_isDeformationMap_scaling_variable hFC.hSeriesExtension jc (fun a => jU (u a)) hsq.Bc.indep hsq.Bc.gen a
  let sco : (X.C γ).CoordIndex ⊕ υ → B.K := Sum.elim (fun l => jc ((X.C γ).coord l)) fun a => jU (u a)
  let εB : (X.C γ).CoordIndex ⊕ υ → Bool := Sum.elim (X.C γ).isMultiplicative fun _ => true
  let α : (X.C γ).CoordIndex ⊕ υ → PowerSeriesHom vk B.K Unit := Sum.elim αB θ
  have hαax : ∀ l, IsDeformationMap (α l) ∧ ∀ i, α l (sco i) = if i = l then
      (if εB i then C (sco i) * (1 + MvPowerSeries.X ()) else C (sco i) + MvPowerSeries.X ()) else C (sco i) := by
    rintro (l | a)
    · refine ⟨hαBm l, ?_⟩
      rintro (i | b)
      · show αB l (jc ((X.C γ).coord i)) = if Sum.inl i = Sum.inl l then
          (if (X.C γ).isMultiplicative i then C (jc ((X.C γ).coord i)) * (1 + MvPowerSeries.X ()) else C (jc ((X.C γ).coord i)) + MvPowerSeries.X ())
          else C (jc ((X.C γ).coord i))
        rw [isExtensionFixing_apply_eq_map (hαBe l), (hαc l).2.2 i]
        by_cases h : i = l
        · subst h
          simp only [if_true]
          split_ifs <;> simp [map_mul, map_add]
        · rw [if_neg h, if_neg (by simpa using h)]
          simp
      · show αB l (jU (u b)) = if (Sum.inr b : (X.C γ).CoordIndex ⊕ υ) = Sum.inl l then _ else C (jU (u b))
        rw [(hαBe l).2 b, if_neg (by simp)]
    · refine ⟨hθm a, ?_⟩
      rintro (i | b)
      · show θ a (jc ((X.C γ).coord i)) = if (Sum.inl i : (X.C γ).CoordIndex ⊕ υ) = Sum.inr a then _ else C (jc ((X.C γ).coord i))
        rw [hθi a, if_neg (by simp)]
      · show θ a (jU (u b)) = if (Sum.inr b : (X.C γ).CoordIndex ⊕ υ) = Sum.inr a then
          (if true then C (jU (u b)) * (1 + MvPowerSeries.X ()) else C (jU (u b)) + MvPowerSeries.X ()) else C (jU (u b))
        rw [hθv a b]
        by_cases h : b = a
        · subst h; simp
        · rw [if_neg h, if_neg (by simpa using h)]
  obtain ⟨hcoef, -, hkp⟩ := hAC q sco εB α hball hαax
  have hql : MapsFieldOfDefinitionToPowerSeries vk ⇑q := hFC.transLev sco εB q hball.1 hball.2.2.2.1 hball.2.1
    (CubeTowers.essFiniteType_of_isPoint (isPoint_of_mem_normalizedBlowup hL B.F.var hWst.1.1 hx.1))
  have hπx : B.boundaryIdeal x ⊆ x := pullback_boundaryIdeal_subset hL B.F x
  have hMBx := hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU x hxL ⟨Rx, hRx, hdRx⟩
  have hMBz := (hMBx.2 z hzL hzover hxz).1
  have hv₀M : v₀ ∈ monomials B.boundaryIdeal x := by
    obtain ⟨a, ha, b, hb, n, hn⟩ := hSform v₀ (hvvS l₀)
    have hμ0 : ∀ t, jc (μ t) ≠ 0 := fun t => (hMBx.1 t).2.1
    rw [prod_zpow_eq_div_prod_pow _ _ _ hμ0, div_mul_div_comm] at hn
    rw [hn] at hv₀x ⊢
    exact div_mem_monomials (mul_mem_monomials (hMBz a ha) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _))
      (mul_mem_monomials (hMBz b hb) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _)) hv₀x
  have hSA := hFC.seriesExpansion_exists
  let Mr : Set AU.K := {m | ∃ a ∈ monomials AU.boundaryIdeal z, ∃ b ∈ monomials AU.boundaryIdeal z, m = a / b}
  let M' : Set B.K := jU '' Mr ∪ Set.range fun b => jc (μ b)
  have hVic : IsPurelyTranscendentalBy ic μ := ⟨hin.cube.indep, hin.cube.gen⟩
  have hDict : ∀ l, MapsCoeffsInto (rescaleBy (fun _ => vv γ l) (αB l)) x ∧
      (∀ m ∈ monomials B.boundaryIdeal x, ScalesByUnit x (rescaleBy (fun _ => vv γ l) (αB l)) m) ∧
      (Fz γ l → MovesVisibly x M' (rescaleBy (fun _ => vv γ l) (αB l))) := by
    intro l
    have hVκ := hVC A₀ Ac AU ι υ ic μ iU u N (cp γ) (κ γ) hin.cube hsq.cU (hκic γ) (fun b => (hκμ γ b).1)
    obtain ⟨αU, -, hαUe⟩ := (hGE.extM hVκ).1 (αc l) (hαc l).1
    obtain ⟨hkU, hsU, hvisU⟩ := hax γ l (αc l) αU (hαc l) hαUe
    choose θU hθUm hθUi hθUv using fun b => exists_isDeformationMap_scaling_variable hFC.hSeriesExtension iU u hsq.cU.indep hsq.cU.gen (cp γ b)
    have hπzs : AU.boundaryIdeal z ⊆ z := hπz
    have hθUc : ∀ b, (∀ f, θU b (κ γ (ic f)) = C (κ γ (ic f))) ∧
        (∀ a : {a // a ∉ Set.range (cp γ)}, θU b (u a) = C (u a)) ∧
        (∀ b', θU b (κ γ (μ b')) = if b' = b then C (κ γ (μ b')) * (1 + MvPowerSeries.X ()) else C (κ γ (μ b'))) ∧
        MapsCoeffsInto (θU b) z ∧ ∀ m ∈ Mr, ScalesByUnit z (θU b) m := by
      intro b
      obtain ⟨hk, hsc'⟩ := hTK A₀ AU iU υ u N hsq.cU I z (cp γ b) (θU b) hIst hzI.1 (hθUi b) (hθUv b)
      refine ⟨fun f => by rw [hκic γ f, hθUi b], fun a => ?_, fun b' => ?_, hk, ?_⟩
      · rw [hθUv b, if_neg (fun h => a.2 ⟨b, h.symm⟩)]
      · rw [(hκμ γ b').1, hθUv b]
        by_cases h : b' = b
        · subst h; simp
        · rw [if_neg (fun h' => h ((cp γ).injective h')), if_neg h]
      · rintro m ⟨a, ha, a', ha', rfl⟩
        exact scalesByUnit_div hSA (hsc' a ha) (hsc' a' ha') ha'.2.1
    have hsUH : ∀ m ∈ monomials AU.boundaryIdeal z, ScalesByUnit (z : Set AU.K) (rescaleComp (u (ℓ γ l)) αU) m := fun m hm => by
      have := hsU m hm; simpa only [ScalesByUnit, rescaleComp_apply] using this
    have hsUr : ∀ m ∈ Mr, ScalesByUnit (z : Set AU.K) (rescaleBy (fun _ => u (ℓ γ l)) αU) m := by
      rintro m ⟨a, ha, a', ha', rfl⟩
      have := scalesByUnit_div hSA (hsUH a ha) (hsUH a' ha') ha'.2.1
      simpa only [ScalesByUnit, rescaleComp_apply] using this
    have hαBe' : IsExtensionFixing jc (Sum.elim (fun b => jU (κ γ (μ b))) fun a : {a // a ∉ Set.range (cp γ)} => jU (u a))
        (αc l) (αB l) := by
      refine ⟨(hαBe l).1, ?_⟩
      rintro (b | a)
      · show αB l (jU (κ γ (μ b))) = C (jU (κ γ (μ b)))
        rw [(hκμ γ b).1]; exact (hαBe l).2 _
      · exact (hαBe l).2 _
    have hMr1 : ∀ m ∈ monomials AU.boundaryIdeal z, m ∈ Mr := fun m hm => ⟨m, hm, 1, one_mem_monomials hπz, (div_one m).symm⟩
    obtain ⟨hkB, hsB, hsμ, hvisB⟩ := hDi ic μ (κ γ) (fun a : {a // a ∉ Set.range (cp γ)} => u a) jc jU (αc l) αU
      (αB l) θU (X.e γ l) z Mr (u (ℓ γ l)) hVic hVκ (fun f => by rw [hκic γ f]; exact hsq.comm f) (hαc l).1
      (hHA ic μ (X.C γ) l (αc l) (X.e γ l) hVic (hαc l) htform (heform l)) hαUe hαBe' hθUc hzL
      ⟨⟨ℓ γ l, hℓ γ l⟩, rfl⟩ (fun b => by rw [(hκμ γ b).1]; exact hMr1 _ (hMU.1 _))
      (by rintro m ⟨a, ha, a', ha', rfl⟩; exact div_ne_zero ha.2.1 ha'.2.1) hkU hsUr
    have hkBH : MapsCoeffsInto (rescaleComp (vv γ l) (αB l)) (z.map (jU.restrictScalars vk.integer) : Set B.K) := fun f hf d => by
      rw [rescaleComp_apply]; exact hkB f hf d
    obtain ⟨hkx', hsx'⟩ := hAD AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I W η' ζ z y₀ x Unit
      (rescaleComp (vv γ l) (αB l)) hIst hWst hη't hζt hζη'.1 hzI hy₀ hx hLB₀ (isDeformationMap_rescaleComp _ _ (hαBm l))
      (mapsFieldOfDefinitionToPowerSeries_rescaleComp q hql (Sum.inl l) (αB l) (hαBm l) (fun f a => hcoef (Sum.inl l) f a) (vv γ l)) hkBH
      (fun m hm => by have := hsB m (hMr1 m hm); simpa only [ScalesByUnit, rescaleComp_apply] using this)
      (fun b => by have := hsμ b; simpa only [ScalesByUnit, rescaleComp_apply] using this)
    refine ⟨fun f hf d => by rw [← rescaleComp_apply]; exact hkx' f hf d,
      fun m hm => by have := hsx' m hm; simpa only [ScalesByUnit, rescaleComp_apply] using this, fun hF => ?_⟩
    exact movesVisibly_mono hxz.1 (hvisB (hvisU hF))
  let vl : (X.C γ).CoordIndex ⊕ υ → B.K := Sum.elim (vv γ) fun _ => 1
  have hvl : ∀ l, vl l ≠ 0 ∧ v₀ / vl l ∈ x := by
    rintro (l | a)
    · exact ⟨(hUvv l).2.1, hv₀l l⟩
    · exact ⟨one_ne_zero, by show v₀ / 1 ∈ x; rw [div_one]; exact hv₀x⟩
  have hkeepl : ∀ l, MapsCoeffsInto (rescaleBy (fun _ => vl l) (α l)) x ∧
      ∀ m ∈ monomials B.boundaryIdeal x, ScalesByUnit x (rescaleBy (fun _ => vl l) (α l)) m := by
    rintro (l | a)
    · exact ⟨(hDict l).1, (hDict l).2.1⟩
    · show MapsCoeffsInto (rescaleBy (fun _ => (1 : B.K)) (θ a)) x ∧ ∀ m ∈ monomials B.boundaryIdeal x, ScalesByUnit x (rescaleBy (fun _ => (1 : B.K)) (θ a)) m
      rw [rescaleBy_one]
      exact hTK Ac B jc υ (fun a => jU (u a)) N hsq.Bc W x a (θ a) hWst hx.1 (hθi a) (hθv a)
  obtain ⟨hkq, -⟩ := hkp x (monomials B.boundaryIdeal x) v₀ vl hv₀M hv₀M.2.1 hvl hkeepl
  have hvisq : MovesVisibly x M' (rescaleBy (fun _ => v₀) q) :=
    movesVisibly_rescaleBy_of_axis (Sum.inl l₀) (fun f a => hcoef (Sum.inl l₀) f a) ((hDict l₀).2.2 hFl₀)
  have hM' : ∀ m ∈ M', ∃ a ∈ monomials B.boundaryIdeal x, ∃ b ∈ monomials B.boundaryIdeal x, m = a / b := by
    rintro m (⟨m', ⟨a, ha, b, hb, rfl⟩, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨jU a, hMBz a ha, jU b, hMBz b hb, map_div₀ jU a b⟩
    · exact ⟨jc (μ b), hMBx.1 b, 1, one_mem_monomials hπx, (div_one _).symm⟩
  have hRho : B.BallRadiusIsMonomialRoot t₁ W ζ := hRB B t₁ W ζ x y ((X.C γ).CoordIndex ⊕ υ) q sco εB v₀ 1 ht₁st.1 hWst.1 hζt hx hy hgx hgy
    hxy hball hqy hs hsc hv₀M (one_mem_monomials hπx) (by rw [div_one]; exact hv₀x) (by rw [div_one]; exact hkq)
    ⟨M', hM', by rw [div_one]; exact hvisq⟩
  have htst : B.IsStableIdeal (pullbackIdeal jc Ac.variety Ξ) := (hFL.cube_properties Ac B jc υ _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  obtain ⟨yΞ, hyΞ, -⟩ := hCa.cn.ex htst.1 hζt
  have hgdΞ : HasLogCoordinatesAtCenter Ac.F Ξ ζ' := hin.good r hrQ ζ' hζ'g
  have hgdB := (hFL.cubeGood Ac B jc υ _ N hsq.Bc Ξ hin.stΞ.1 ζ hζt ζ' hζζ'.1 hgdΞ).1
  have hgyΞ : HasLogCoordinates B.boundaryIdeal yΞ := hasLogCoordinates_of_hasLogCoordinatesAtCenter hCa htst.1 hζt hgdB hyΞ
  obtain ⟨RΞ, hRΞ, -⟩ := hCa.cn.ex hin.stΞ.1 hζ't
  have hgRΞ : HasLogCoordinates Ac.boundaryIdeal RΞ := hasLogCoordinates_of_hasLogCoordinatesAtCenter hCa hin.stΞ.1 hζ't hgdΞ hRΞ
  have hLBac : IsPointOfLogBlowup Ac.boundaryIdeal RΞ (X.C γ).R := (X.ref ζ' hζ't RΞ (X.C γ).R hRΞ hCnR).2 hgRΞ
  have hLBB : IsPointOfLogBlowup B.boundaryIdeal yΞ y := hLogBlowupPullbackCube Ac B jc υ _ N hsq.Bc Ξ X.Ξ₁ ζ' ζ RΞ (X.C γ).R yΞ y hin.stΞ X.st hζ't hζt hζζ'.1
    hRΞ hCnR hgRΞ hLBac hyΞ hy
  exact hRF.ref B (pullbackIdeal jc Ac.variety Ξ) t₁ W ζ yΞ y htst.1 ht₁st.1 hWst.1 hζt hyΞ hy hgyΞ hLBB hRho

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
