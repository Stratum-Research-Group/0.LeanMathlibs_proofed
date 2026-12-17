import Desingularization.SemistableReduction.CubeCharts.GoodModelOnProductCube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.MonomialsAndModelCenter
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

open Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsGoodModelOnProductCube_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k)
    (hCa : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hGE : GaussExtensionProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hAC : BallIsProductOfAxes k) (hRF : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k) (hRB : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ModelCriterionOfLogBall k)
    (hOr : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.MonomialsOrderedByStableBlowup k) (hDi : ScaledDirectionDictionary k) (hHA : DirectionHomogeneousWeights k) (hSq : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.GaussPointsOfSquare k) (hMC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.MonomialsMapUnderCube k) (hIM : IntegralClosureMul k)
    (hPC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IsPrincipalAtPullbackCube k) (hHM : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IntegralClosureMonomialOfHomogeneousIdeal k) (hBB : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.ExistsCoordinateBallAtCubeCenter k) (hTK : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.TorusPreservesCoeffsStableModel k) (hAD : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.PreservesCoeffsLogBlowupOfCube k) (hVC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.VarsOfComplementInCube k)
    (hLogBlowupPullback : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.LogBlowupPullbackCube k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin X υ _ N c AU B iU u jc jU η' hc hsq hgη hθ
  classical
  obtain ⟨I, z, hIst, hzI, hgz, hJ0z, hJdz, hγ⟩ := hθ
  choose cp κ ℓ Fz hκic hκμ hℓ hFz hax using hγ
  let vv : (γ : X.Γ) → (X.C γ).CoordinateIndex → B.K := fun γ l =>
    jU (u (ℓ γ l)) * jc (∏ b, μ b ^ X.e γ l b) / jU (κ γ (∏ b, μ b ^ X.e γ l b))
  let S : Finset B.K := insert 1 (Finset.univ.image fun p : (Σ γ, (X.C γ).CoordinateIndex) => vv p.1 p.2)
  have hIidl : Desingularization.LogRegularModels.IsCoherentIdeal AU.space I := hIst.1.1
  have hzPt : IsPoint z := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isPoint_of_mem_normalizedBlowup hL AU.F.var hIidl hzI.1
  have hzL : IsLocalSubalgebra z := (hL.base.pt hzPt).1
  have hzover := exists_dominated_of_mem_normalizedBlowup hzI.1
  have hMU := hMC A₀ AU iU υ u N hsq.cU z hzL hzover
  have hπz : AU.uniformizerIdeal z ⊆ z := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.pullback_boundaryIdeal_subset hL AU.F z
  have hu0 : ∀ a, jU (u a) ≠ 0 := fun a => (map_ne_zero jU).2 (hMU.1 a).2.1
  have hSform : ∀ f ∈ S, ∃ a ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, ∃ b ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, ∃ n : ι → ℤ,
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
      rw [h1, prod_zpow_eq_div _ _ _ (fun b => hu0 _), map_prod]
      simp only [map_mul, map_prod, map_pow, map_zpow₀]
      have h2 : ∏ b, jU (u (cp γ b)) ^ (X.e γ l b).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      have h3 : ∏ b, jU (u (cp γ b)) ^ (-(X.e γ l b)).toNat ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hu0 _)
      field_simp
  obtain ⟨O, hOst, hO⟩ := hOr AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I z S hIst hzI.1 hSform
  obtain ⟨P, hPst, hPpull, hPmono⟩ := hHM A₀ Ac AU B ι υ ic μ iU u N jc jU X.Ξ₁ X.S X.J X.n z hin.cube hsq X.st
    X.J_st X.hom hzL hzover hJdz
  set W₀ := pullAlong jU AU.space I with hW₀
  set t₁ := pullAlong jc Ac.space X.Ξ₁ with ht₁
  set W := mulIdeal (mulIdeal W₀ (mulIdeal t₁ P)) O with hWdef
  have hW₀st : B.IsStable W₀ := (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.1 I hIst
  have ht₁st : B.IsStable t₁ := (hFL.cubeProperties Ac B jc υ _ _ hsq.Bc).2.2.2.1 X.Ξ₁ X.st
  have hmul : ∀ a b, B.IsStable a → B.IsStable b → B.IsStable (mulIdeal a b) := fun a b ha hb => ((hCa.see.st B).2.2 a b ha hb).1
  have hWst : B.IsStable W := hmul _ _ (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)) hOst
  refine ⟨W, hWst, fun r hr ζ hζ => ?_⟩
  obtain ⟨hη't, hζt, hζη', ζ', hζ't, hζ'g, hζζ'⟩ :=
    hSq A₀ Ac AU B ι υ ic μ iU u N jc jU c r η η' ζ hin.cube hsq hin.mem hc hr hgη hζ
  obtain ⟨y₀, hy₀, -⟩ := hCa.cn.ex hW₀st.1 hζt
  have hgd₀ : IsLogRegularAtCenterOnBlowup B.F W₀ ζ :=
    (hFL.cubeGood AU B jU ι _ _ hsq.BU I hIst.1 ζ hζt η' hζη'.1 ⟨z, hzI, hgz⟩).1
  have hgy₀ : Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y₀ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isLogRegular_pullback_of_isGoodAtCenter hCa hW₀st.1 hζt hgd₀ hy₀
  have hy₀z : Desingularization.LogRegularModels.Dominates y₀ (z.map jU) := by
    obtain ⟨w, -, hres, -, -, hdom⟩ := (hFL.cubeProperties AU B jU ι _ _ hsq.BU).2.2.2.2.2.2.1 ζ hζt
    rw [isRestriction_unique hres hζη'.1] at hdom
    exact hdom I hIst.1 z y₀ hzI hy₀
  obtain ⟨x, hx, -⟩ := hCa.cn.ex hWst.1 hζt
  have hprW : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space W) x := (hL.normalizedBlowupChartDescription.var B.F.var hWst.1.1).2.2.1 x hx.1
  have hQ1 : B.F.IsAdmissibleIdeal B.space (mulIdeal W₀ (mulIdeal t₁ P)) := (hmul _ _ hW₀st (hmul _ _ ht₁st hPst)).1
  have hQ2 : B.F.IsAdmissibleIdeal B.space (mulIdeal t₁ P) := (hmul _ _ ht₁st hPst).1
  obtain ⟨hpr1, hprO⟩ := (hCa.cn.pr_mul hWst.1 hQ1 hOst.1 hx.1).1 hprW
  obtain ⟨hprW₀, hpr2⟩ := (hCa.cn.pr_mul hWst.1 hW₀st.1 hQ2 hx.1).1 hpr1
  obtain ⟨hprt₁, hprP⟩ := (hCa.cn.pr_mul hWst.1 ht₁st.1 hPst.1 hx.1).1 hpr2
  have hxy₀ : Desingularization.LogRegularModels.Dominates x y₀ := (hCa.cn.dom hW₀st.1 hWst.1 hζt hy₀ hx).2 hprW₀
  have hxPt : IsPoint x := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isPoint_of_mem_normalizedBlowup hL B.F.var hWst.1.1 hx.1
  have hxL : IsLocalSubalgebra x := (hL.base.pt hxPt).1
  have hy₀Pt : IsPoint y₀ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isPoint_of_mem_normalizedBlowup hL B.F.var hW₀st.1.1 hy₀.1
  have hy₀L : IsLocalSubalgebra y₀ := (hL.base.pt hy₀Pt).1
  obtain ⟨Ry₀, hRy₀, hdRy₀⟩ := exists_dominated_of_mem_normalizedBlowup hy₀.1
  obtain ⟨Rx, hRx, hdRx⟩ := exists_dominated_of_mem_normalizedBlowup hx.1
  have hxz : Desingularization.LogRegularModels.Dominates x (z.map jU) := dominates_trans hxy₀ hy₀z
  have hTicl : ∃ T ⊆ Desingularization.LogRegularModels.monomials B.uniformizerIdeal y₀, Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback B.space W y₀) = Desingularization.LogRegularModels.integralClosureIdeal y₀ T := by
    obtain ⟨m₀, hm₀, hm₀g, -⟩ := hCa.cn.pr_mono hW₀st.1 hW₀st.1 hy₀.1
      ((hL.normalizedBlowupChartDescription.var B.F.var hW₀st.1.1).2.2.1 y₀ hy₀.1)
    obtain ⟨TH, hTH, hTHicl⟩ := hPmono y₀ hy₀Pt ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z
    obtain ⟨TO, hTO, -, hTOg⟩ := (hO y₀ hy₀L ⟨Ry₀, hRy₀, hdRy₀⟩ hy₀z).1
    have hops := fun (I' J' : Desingularization.LogRegularModels.IdealSheaf k B.K) => (hL.idls.pull_ops (W := B.space) (I := I') (J := J') B.F.var hy₀L
      ⟨Ry₀, hRy₀, hdRy₀⟩).1
    have e1 : Desingularization.LogRegularModels.integralClosureIdeal y₀ (Desingularization.LogRegularModels.pullback B.space (mulIdeal W₀ (mulIdeal t₁ P)) y₀) =
        Desingularization.LogRegularModels.integralClosureIdeal y₀ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b} := by
      have h := hIM y₀ (Desingularization.LogRegularModels.pullback B.space W₀ y₀) (Desingularization.LogRegularModels.pullback B.space (mulIdeal t₁ P) y₀) {m₀} TH hy₀Pt (by rw [hm₀g, integralClosureIdeal_spanIn]) hTHicl
      rw [spanIn_pullback, spanIn_pullback] at h
      rw [hops, mulIdeal, integralClosureIdeal_spanIn]
      exact h
    refine ⟨{f | ∃ a ∈ {f | ∃ a ∈ ({m₀} : Set B.K), ∃ b ∈ TH, f = a * b}, ∃ b ∈ TO, f = a * b}, ?_, ?_⟩
    · rintro f ⟨a, ⟨a', rfl, b', hb', rfl⟩, b, hb, rfl⟩
      exact mul_mem_monomials (mul_mem_monomials hm₀ (hTH hb')) (hTO hb)
    · have h := hIM y₀ (Desingularization.LogRegularModels.pullback B.space (mulIdeal W₀ (mulIdeal t₁ P)) y₀) (Desingularization.LogRegularModels.pullback B.space O y₀) _ TO hy₀Pt e1 (by rw [hTOg, integralClosureIdeal_spanIn])
      rw [spanIn_pullback, spanIn_pullback] at h
      rw [hWdef, hops, mulIdeal, integralClosureIdeal_spanIn]
      exact h
  obtain ⟨T, hT, hTe⟩ := hTicl
  have hLB₀ : IsLogBlowupPoint B.uniformizerIdeal y₀ x := hCa.lb.mono hW₀st.1 hWst.1 hζt hy₀ hx hxy₀ hT hTe
  have hgx : Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal x := (hCa.lb.good B.pp hW₀st.1 hWst.1 hζt hy₀ hx hgy₀ hLB₀).1
  refine ⟨⟨x, hx, hgx⟩, ⟨x, hx, hPC A₀ Ac AU B ι υ ic μ iU u N jc jU hsq J₀ hin.stJ z x hzL hzover hxPt
    ⟨Rx, hRx, hdRx⟩ hxz hJ0z⟩, fun hrQ => ?_⟩
  obtain ⟨γ, hcen, hbnd⟩ := X.cover r hrQ ζ' hζ'g
  obtain ⟨-, -, hCnγ, hrad, htform, heform, -⟩ := X.cell γ
  have hCnR : IsCenterOnNormalizedBlowup Ac.F X.Ξ₁ ζ' (X.C γ).R := ⟨hCnγ.1, hcen⟩
  obtain ⟨y, hy, -⟩ := hCa.cn.ex ht₁st.1 hζt
  obtain ⟨hgy, q, hball, hqy, hsc, hs⟩ := hBB Ac B υ jc (fun a => jU (u a)) N hsq.Bc X.Ξ₁ ζ' (X.ζ γ) ζ (X.C γ) y X.st
    hζ't hζt hζζ'.1 hCnR hrad hy
  have hxy : Desingularization.LogRegularModels.Dominates x y := (hCa.cn.dom ht₁st.1 hWst.1 hζt hy hx).2 hprt₁
  have hVars0 : IsPureTranscendentalExtension (jc.comp ic) (Sum.elim (fun b => jc (μ b)) fun a => jU (u a)) := ⟨hsq.B0.indep, hsq.B0.gen⟩
  have hpos : ∀ a, 0 < Sum.elim r c a := by
    rintro (b | a)
    · exact lt_trans (Real.exp_pos _) (hr b).1
    · exact lt_trans (Real.exp_pos _) (hc a).1
  have hUV := (hGE.top hVars0 hζ hpos).2
  have hUμ : ∀ b, Desingularization.LogRegularModels.IsUnitIn ζ.R (jc (μ b)) := fun b => hUV (Sum.inl b)
  have hUu : ∀ a, Desingularization.LogRegularModels.IsUnitIn ζ.R (jU (u a)) := fun a => hUV (Sum.inr a)
  have hvμ : ∀ b, ζ.v (jc (μ b)) = r b := fun b => hζ.2.2.1 (Sum.inl b)
  have hvu : ∀ a, ζ.v (jU (u a)) = c a := fun a => hζ.2.2.1 (Sum.inr a)
  have hvvform : ∀ γ' l, vv γ' l = jU (u (ℓ γ' l)) * (∏ b, jc (μ b) ^ X.e γ' l b) /
      ∏ b, jU (u (cp γ' b)) ^ X.e γ' l b := by
    intro γ' l
    show jU (u (ℓ γ' l)) * jc (∏ b, μ b ^ X.e γ' l b) / jU (κ γ' (∏ b, μ b ^ X.e γ' l b)) = _
    rw [map_prod, map_prod, map_prod]
    simp only [map_zpow₀, (hκμ γ' _).1]
  have hUvv : ∀ l, Desingularization.LogRegularModels.IsUnitIn ζ.R (vv γ l) := by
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
  obtain ⟨l₀, hFl₀, hl₀1, hl₀min⟩ := exists_mul_le_one_and_minimal_of_pred (Fz γ) (fun l => c (ℓ γ l))
    (fun l => ∏ b, (r b / X.r γ b) ^ X.e γ l b) X.D X.D_ge (fun l => lt_trans (Real.exp_pos _) (hc _).1) hbnd (hFz γ)
  set v₀ := vv γ l₀ with hv₀
  have hOx := (hO x hxL ⟨Rx, hRx, hdRx⟩ hxz).2 hprO
  have hvvS : ∀ l, vv γ l ∈ S := fun l => Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨γ, l⟩, Finset.mem_univ _, rfl⟩)
  have h1S : (1 : B.K) ∈ S := Finset.mem_insert_self _ _
  have hv₀x : v₀ ∈ x := by
    have h := hOx v₀ (hvvS l₀) 1 h1S
    rw [div_one, one_div] at h
    exact mem_of_hasCenter_of_toFun_le_one hx.2 (hUvv l₀) (by rw [hvvv]; exact hl₀1) h
  have hv₀l : ∀ l, v₀ / vv γ l ∈ x := by
    intro l
    have h := hOx v₀ (hvvS l₀) (vv γ l) (hvvS l)
    rw [← inv_div v₀ (vv γ l)] at h
    refine mem_of_hasCenter_of_toFun_le_one hx.2 (isUnitIn_div (hUvv l₀) (hUvv l)) ?_ h
    rw [toFun_div ζ (hUvv l₀) (hUvv l), div_le_one (toFun_pos ζ (hUvv l)), hvvv, hvvv]
    exact hl₀min l
  have hVc : IsPureTranscendentalExtension jc (fun a => jU (u a)) := ⟨hsq.Bc.indep, hsq.Bc.gen⟩
  choose αc hαc _hαcK using (hRS.ball (X.C γ)).2.1
  choose αB hαBm hαBe using fun l => (hGE.extM hVc).1 (αc l) (hαc l).1
  choose θ hθm hθi hθv using fun a => exists_isDeformation_mul_one_add_X hFC.hDeformationExtension jc (fun a => jU (u a)) hsq.Bc.indep hsq.Bc.gen a
  let sco : (X.C γ).CoordinateIndex ⊕ υ → B.K := Sum.elim (fun l => jc ((X.C γ).coord l)) fun a => jU (u a)
  let εB : (X.C γ).CoordinateIndex ⊕ υ → Bool := Sum.elim (X.C γ).isMonomialIndex fun _ => true
  let α : (X.C γ).CoordinateIndex ⊕ υ → SeriesAlgHom k B.K Unit := Sum.elim αB θ
  have hαax : ∀ l, IsDeformation (α l) ∧ ∀ i, α l (sco i) = if i = l then
      (if εB i then C (sco i) * (1 + MvPowerSeries.X ()) else C (sco i) + MvPowerSeries.X ()) else C (sco i) := by
    rintro (l | a)
    · refine ⟨hαBm l, ?_⟩
      rintro (i | b)
      · show αB l (jc ((X.C γ).coord i)) = if Sum.inl i = Sum.inl l then
          (if (X.C γ).isMonomialIndex i then C (jc ((X.C γ).coord i)) * (1 + MvPowerSeries.X ()) else C (jc ((X.C γ).coord i)) + MvPowerSeries.X ())
          else C (jc ((X.C γ).coord i))
        rw [extendsFixing_apply_eq_map (hαBe l), (hαc l).2 i]
        by_cases h : i = l
        · subst h
          simp only [if_true]
          split_ifs <;> simp [map_mul, map_add]
        · rw [if_neg h, if_neg (by simpa using h)]
          simp
      · show αB l (jU (u b)) = if (Sum.inr b : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inl l then _ else C (jU (u b))
        rw [(hαBe l).2 b, if_neg (by simp)]
    · refine ⟨hθm a, ?_⟩
      rintro (i | b)
      · show θ a (jc ((X.C γ).coord i)) = if (Sum.inl i : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inr a then _ else C (jc ((X.C γ).coord i))
        rw [hθi a, if_neg (by simp)]
      · show θ a (jU (u b)) = if (Sum.inr b : (X.C γ).CoordinateIndex ⊕ υ) = Sum.inr a then
          (if true then C (jU (u b)) * (1 + MvPowerSeries.X ()) else C (jU (u b)) + MvPowerSeries.X ()) else C (jU (u b))
        rw [hθv a b]
        by_cases h : b = a
        · subst h; simp
        · rw [if_neg h, if_neg (by simpa using h)]
  obtain ⟨hcoef, -, hkp⟩ := hAC q sco εB α hball hαax
  have hπx : B.uniformizerIdeal x ⊆ x := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.pullback_boundaryIdeal_subset hL B.F x
  have hMBx := hMC AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU x hxL ⟨Rx, hRx, hdRx⟩
  have hMBz := (hMBx.2 z hzL hzover hxz).1
  have hv₀M : v₀ ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x := by
    obtain ⟨a, ha, b, hb, n, hn⟩ := hSform v₀ (hvvS l₀)
    have hμ0 : ∀ t, jc (μ t) ≠ 0 := fun t => (hMBx.1 t).2.1
    rw [prod_zpow_eq_div _ _ _ hμ0, div_mul_div_comm] at hn
    rw [hn] at hv₀x ⊢
    exact div_mem_monomials (mul_mem_monomials (hMBz a ha) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _))
      (mul_mem_monomials (hMBz b hb) (prod_mem_monomials hπx _ _ fun t _ => pow_mem_monomials hπx (hMBx.1 t) _)) hv₀x
  have hSA := hFC.seriesExpansion_exists
  let Mr : Set AU.K := {m | ∃ a ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, ∃ b ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, m = a / b}
  let M' : Set B.K := jU '' Mr ∪ Set.range fun b => jc (μ b)
  have hVic : IsPureTranscendentalExtension ic μ := ⟨hin.cube.indep, hin.cube.gen⟩
  have hDict : ∀ l, PreservesCoeffs (rescaleSeries (fun _ => vv γ l) (αB l)) x ∧
      (∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, MapsToUnitMultiple x (rescaleSeries (fun _ => vv γ l) (αB l)) m) ∧
      (Fz γ l → MovesVisibly x M' (rescaleSeries (fun _ => vv γ l) (αB l))) := by
    intro l
    have hVκ := hVC A₀ Ac AU ι υ ic μ iU u N (cp γ) (κ γ) hin.cube hsq.cU (hκic γ) (fun b => (hκμ γ b).1)
    obtain ⟨αU, -, hαUe⟩ := (hGE.extM hVκ).1 (αc l) (hαc l).1
    obtain ⟨hkU, hsU, hvisU⟩ := hax γ l (αc l) αU (hαc l) hαUe
    choose θU hθUm hθUi hθUv using fun b => exists_isDeformation_mul_one_add_X hFC.hDeformationExtension iU u hsq.cU.indep hsq.cU.gen (cp γ b)
    have hπzs : AU.uniformizerIdeal z ⊆ z := hπz
    have hθUc : ∀ b, (∀ f, θU b (κ γ (ic f)) = C (κ γ (ic f))) ∧
        (∀ a : {a // a ∉ Set.range (cp γ)}, θU b (u a) = C (u a)) ∧
        (∀ b', θU b (κ γ (μ b')) = if b' = b then C (κ γ (μ b')) * (1 + MvPowerSeries.X ()) else C (κ γ (μ b'))) ∧
        PreservesCoeffs (θU b) z ∧ ∀ m ∈ Mr, MapsToUnitMultiple z (θU b) m := by
      intro b
      obtain ⟨hk, hsc'⟩ := hTK A₀ AU iU υ u N hsq.cU I z (cp γ b) (θU b) hIst hzI.1 (hθUi b) (hθUv b)
      refine ⟨fun f => by rw [hκic γ f, hθUi b], fun a => ?_, fun b' => ?_, hk, ?_⟩
      · rw [hθUv b, if_neg (fun h => a.2 ⟨b, h.symm⟩)]
      · rw [(hκμ γ b').1, hθUv b]
        by_cases h : b' = b
        · subst h; simp
        · rw [if_neg (fun h' => h ((cp γ).injective h')), if_neg h]
      · rintro m ⟨a, ha, a', ha', rfl⟩
        exact mapsToUnitMultiple_div hSA (hsc' a ha) (hsc' a' ha') ha'.2.1
    have hsUH : ∀ m ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, MapsToUnitMultiple (z : Set AU.K) (rescaleComp (u (ℓ γ l)) αU) m := fun m hm => by
      have := hsU m hm; simpa only [MapsToUnitMultiple, rescaleComp_apply] using this
    have hsUr : ∀ m ∈ Mr, MapsToUnitMultiple (z : Set AU.K) (rescaleSeries (fun _ => u (ℓ γ l)) αU) m := by
      rintro m ⟨a, ha, a', ha', rfl⟩
      have := mapsToUnitMultiple_div hSA (hsUH a ha) (hsUH a' ha') ha'.2.1
      simpa only [MapsToUnitMultiple, rescaleComp_apply] using this
    have hαBe' : ExtendsFixing jc (Sum.elim (fun b => jU (κ γ (μ b))) fun a : {a // a ∉ Set.range (cp γ)} => jU (u a))
        (αc l) (αB l) := by
      refine ⟨(hαBe l).1, ?_⟩
      rintro (b | a)
      · show αB l (jU (κ γ (μ b))) = C (jU (κ γ (μ b)))
        rw [(hκμ γ b).1]; exact (hαBe l).2 _
      · exact (hαBe l).2 _
    have hMr1 : ∀ m ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal z, m ∈ Mr := fun m hm => ⟨m, hm, 1, one_mem_monomials hπz, (div_one m).symm⟩
    obtain ⟨hkB, hsB, hsμ, hvisB⟩ := hDi ic μ (κ γ) (fun a : {a // a ∉ Set.range (cp γ)} => u a) jc jU (αc l) αU
      (αB l) θU (X.e γ l) z Mr (u (ℓ γ l)) hVic hVκ (fun f => by rw [hκic γ f]; exact hsq.comm f) (hαc l).1
      (hHA ic μ (X.C γ) l (αc l) (X.e γ l) hVic (hαc l) htform (heform l)) hαUe hαBe' hθUc hzL
      ⟨⟨ℓ γ l, hℓ γ l⟩, rfl⟩ (fun b => by rw [(hκμ γ b).1]; exact hMr1 _ (hMU.1 _))
      (by rintro m ⟨a, ha, a', ha', rfl⟩; exact div_ne_zero ha.2.1 ha'.2.1) hkU hsUr
    have hkBH : PreservesCoeffs (rescaleComp (vv γ l) (αB l)) (z.map jU : Set B.K) := fun f hf d => by
      rw [rescaleComp_apply]; exact hkB f hf d
    obtain ⟨hkx', hsx'⟩ := hAD AU B jU ι (fun b => jc (μ b)) (fun _ => 1) hsq.BU I W η' ζ z y₀ x Unit
      (rescaleComp (vv γ l) (αB l)) hIst hWst hη't hζt hζη'.1 hzI hy₀ hx hLB₀ (isDeformation_rescaleComp _ _ (hαBm l)) hkBH
      (fun m hm => by have := hsB m (hMr1 m hm); simpa only [MapsToUnitMultiple, rescaleComp_apply] using this)
      (fun b => by have := hsμ b; simpa only [MapsToUnitMultiple, rescaleComp_apply] using this)
    refine ⟨fun f hf d => by rw [← rescaleComp_apply]; exact hkx' f hf d,
      fun m hm => by have := hsx' m hm; simpa only [MapsToUnitMultiple, rescaleComp_apply] using this, fun hF => ?_⟩
    exact movesVisibly_of_le hxz.1 (hvisB (hvisU hF))
  let vl : (X.C γ).CoordinateIndex ⊕ υ → B.K := Sum.elim (vv γ) fun _ => 1
  have hvl : ∀ l, vl l ≠ 0 ∧ v₀ / vl l ∈ x := by
    rintro (l | a)
    · exact ⟨(hUvv l).2.1, hv₀l l⟩
    · exact ⟨one_ne_zero, by show v₀ / 1 ∈ x; rw [div_one]; exact hv₀x⟩
  have hkeepl : ∀ l, PreservesCoeffs (rescaleSeries (fun _ => vl l) (α l)) x ∧
      ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, MapsToUnitMultiple x (rescaleSeries (fun _ => vl l) (α l)) m := by
    rintro (l | a)
    · exact ⟨(hDict l).1, (hDict l).2.1⟩
    · show PreservesCoeffs (rescaleSeries (fun _ => (1 : B.K)) (θ a)) x ∧ ∀ m ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, MapsToUnitMultiple x (rescaleSeries (fun _ => (1 : B.K)) (θ a)) m
      rw [rescaleSeries_one]
      exact hTK Ac B jc υ (fun a => jU (u a)) N hsq.Bc W x a (θ a) hWst hx.1 (hθi a) (hθv a)
  obtain ⟨hkq, -⟩ := hkp x (Desingularization.LogRegularModels.monomials B.uniformizerIdeal x) v₀ vl hv₀M hv₀M.2.1 hvl hkeepl
  have hvisq : MovesVisibly x M' (rescaleSeries (fun _ => v₀) q) :=
    movesVisibly_rescaleSeries_of_axis (Sum.inl l₀) (fun f a => hcoef (Sum.inl l₀) f a) ((hDict l₀).2.2 hFl₀)
  have hM' : ∀ m ∈ M', ∃ a ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, ∃ b ∈ Desingularization.LogRegularModels.monomials B.uniformizerIdeal x, m = a / b := by
    rintro m (⟨m', ⟨a, ha, b, hb, rfl⟩, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨jU a, hMBz a ha, jU b, hMBz b hb, map_div₀ jU a b⟩
    · exact ⟨jc (μ b), hMBx.1 b, 1, one_mem_monomials hπx, (div_one _).symm⟩
  have hRho : B.HasTaylorRadiusFormula t₁ W ζ := hRB B t₁ W ζ x y ((X.C γ).CoordinateIndex ⊕ υ) q sco εB v₀ 1 ht₁st.1 hWst.1 hζt hx hy hgx hgy
    hxy hball hqy hs hsc hv₀M (one_mem_monomials hπx) (by rw [div_one]; exact hv₀x) (by rw [div_one]; exact hkq)
    ⟨M', hM', by rw [div_one]; exact hvisq⟩
  have htst : B.IsStable (pullAlong jc Ac.space Ξ) := (hFL.cubeProperties Ac B jc υ _ _ hsq.Bc).2.2.2.1 Ξ hin.stΞ
  obtain ⟨yΞ, hyΞ, -⟩ := hCa.cn.ex htst.1 hζt
  have hgdΞ : IsLogRegularAtCenterOnBlowup Ac.F Ξ ζ' := hin.good r hrQ ζ' hζ'g
  have hgdB := (hFL.cubeGood Ac B jc υ _ N hsq.Bc Ξ hin.stΞ.1 ζ hζt ζ' hζζ'.1 hgdΞ).1
  have hgyΞ : Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal yΞ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isLogRegular_pullback_of_isGoodAtCenter hCa htst.1 hζt hgdB hyΞ
  obtain ⟨RΞ, hRΞ, -⟩ := hCa.cn.ex hin.stΞ.1 hζ't
  have hgRΞ : Desingularization.LogRegularModels.IsLogRegular Ac.uniformizerIdeal RΞ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isLogRegular_pullback_of_isGoodAtCenter hCa hin.stΞ.1 hζ't hgdΞ hRΞ
  have hLBac : IsLogBlowupPoint Ac.uniformizerIdeal RΞ (X.C γ).R := (X.ref ζ' hζ't RΞ (X.C γ).R hRΞ hCnR).2 hgRΞ
  have hLBB : IsLogBlowupPoint B.uniformizerIdeal yΞ y := hLogBlowupPullback Ac B jc υ _ N hsq.Bc Ξ X.Ξ₁ ζ' ζ RΞ (X.C γ).R yΞ y hin.stΞ X.st hζ't hζt hζζ'.1
    hRΞ hCnR hgRΞ hLBac hyΞ hy
  exact hRF.ref B (pullAlong jc Ac.space Ξ) t₁ W ζ yΞ y htst.1 ht₁st.1 hWst.1 hζt hyΞ hy hgyΞ hLBB hRho

end Desingularization.SemistableReduction.CubeTranslations
