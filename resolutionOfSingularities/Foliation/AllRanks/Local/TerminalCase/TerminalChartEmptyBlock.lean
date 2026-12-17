import Foliation.AllRanks.Local.TerminalCase.TerminalChartNonemptyBlock

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Foliation.Statement GoodLocus Statement Curves.LocalToGlobal StrictHenselianSetting RuleLists GradedData TowerCharts Splitting
open TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem cast_chart_gam_a_rho_eq {K : IntermediateField k Ω} {F : MonomialFrame K} {T1 T2 : BlockTower Ω} (h : T1 = T2) (c c' : TowerChart F T1)
    (hg : c'.exponent = c.exponent) (ha : c'.center = c.center) (hr : c'.radius = c.radius) :
    (h ▸ c' : TowerChart F T2).exponent = (h ▸ c : TowerChart F T2).exponent ∧ (h ▸ c' : TowerChart F T2).center = (h ▸ c : TowerChart F T2).center ∧
      (h ▸ c' : TowerChart F T2).radius = (h ▸ c : TowerChart F T2).radius := by
  subst h; exact ⟨hg, ha, hr⟩

theorem terminalChartExists_of_empty_block (hD8b : SaturatingElementExists (k := k) (Ω := Ω) (E := E)) (hD8c : FrameDerivExpansion (k := k) (Ω := Ω) (E := E))
    (hL5 : FrameBracketIntegral (k := k) (Ω := Ω) (E := E)) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E))
    (hList : ExistsScaledList (k := k) (Ω := Ω) (E := E)) (hIntel : TerminalIntegralElementsMemIntegers (k := k) (Ω := Ω) (E := E))
    (hThick0 : ExistsThickDataWithRulesEmptyBlock (k := k) (Ω := Ω) (E := E))
    (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ) (hTS : TS.IsTerminalSettingData)
    (D : RationalCharts.UniformizationData k Ω E) (hComp : SameTowerData S D) (hConv : D.StandingConventions)
    (hMon : ∀ a ∈ D.monomials, a ∉ D.supportPrime) (hPos : ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) (hDiv : ∀ a ∈ D.divisorEquations, a ∈ D.supportPrime)
    (hz0 : S.denseBlockLength = 0) :
    ∃ CS : TerminalChartData TS, CS.IsTerminalChart ∧ ListsMatch S D CS.ruleList := by
  classical
  have hSG := hTS.isStdG
  have hS := hSG.toIsStandardRings
  have hstd : IsStandardFramedSetup S.residueField S.frame := hS.frame_standard
  have hF : S.frame.IsMonomialFrame := hstd.2
  have hfree0 : IsStandardDenseData TS.denseBlockDataNoDeriv := hTS.denseBlock_derivationFree
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hstd
  set T1 : BlockTower Ω := rescaledTower S.frame TS.tower TS.towerShift with hT1
  have hTw : S.extendedTower = T1 := by rw [hT1, ← hTS.tower_eq_rescaled]; exact hS.extendedTower_spec.2.2.2.1 hz0
  have hKa : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  obtain ⟨g, hg⟩ := hD8b S Ξ TS hTS
  choose fpc aij Bco eli elll hexp using fun j => hD8c S Ξ TS hTS j
  obtain ⟨cst, hcst⟩ := hL5 S Ξ TS hTS
  obtain ⟨C0, -, hC0⟩ := exists_nu_lower_bound (Finset.univ.biUnion fun j => (TS.denseBlockData j).scaledCoeffDerivativeSet 0)
  have hC0FF : ∀ j, ∀ h ∈ (TS.denseBlockData j).coeffDerivativeSet, ((-C0 : ℝ) : EReal) ≤ addVal h := by
    intro j h hh
    have := hC0 (S.frame.valuePow 0 * h) (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, (TS.denseBlockData j).xpow_mul_mem_scaledCoeffDerivativeSet hh⟩)
    rwa [Curves.Local.Derivations.xpow_zero hF, one_mul] at this
  obtain ⟨L, hL, hDnLC, hLink, hgM, hC0L, hfpc, haij, heli, helll, hcstL⟩ := hList S Ξ TS hTS D hComp hConv
    hMon hPos hDiv g hg fpc aij Bco eli elll (fun j => (hexp j).1) cst (fun i j => (hcst i j).1)
    (fun i j l => (hcst i j).2.1 l) C0
  set C := L.scaleConstant with hCdef
  have hCG : C ∈ divisibleValueGroup S.residueField := hL.scaleConstant_spec.1
  have hC0' : 0 ≤ C := hL.scaleConstant_spec.2.1
  have hle0 : ((-C : ℝ) : EReal) ≤ ((-C0 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)
  have hCB : ∀ j, (TS.denseBlockData j).IsCoeffBound C := fun j => ⟨hCG, hC0', fun h hh => hle0.trans (hC0FF j h hh)⟩
  have hzC : ∀ i, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock i) := fun i => absurd i.isLt (by omega)
  set Cq := conjugatePoleSum S with hCqdef
  have hCq : S.IsCentreBoundAdmissible Cq := isCentreBoundAdmissible_conjugatePoleSum hS
  obtain ⟨Qup, hQup, hQ0f⟩ := exists_rules_forcing_meetsTowerChartRules S hSG L hL Cq hCq
  have hint := fun j => hIntel S Ξ TS hTS (fun j => (hDjT S Ξ TS hTS j).1) j
  set intelS : Finset Ω := Finset.univ.biUnion fun j : Fin TS.ρ =>
    (Finset.univ.image fun l => TS.toCoordData.boundaryLogCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) l) ∪
    (Finset.univ.image fun q => TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q) ∪
    (Finset.univ.image fun i => TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) ∪
    (Finset.univ.image fun p : Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) => TS.adaptedConnMatrix₂ j p.1 p.2) with hintelS
  have hintelO : (↑intelS : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) := by
    intro x hx
    simp only [Finset.mem_coe, hintelS, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    obtain ⟨j, ((⟨l, rfl⟩ | ⟨q, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨l, l'⟩, rfl⟩⟩ := hx
    · exact (hint j).1 l
    · exact (hint j).2.1 q
    · exact (hint j).2.2.1 i
    · exact (hint j).2.2.2 l l'

  let zd : BlockData Ω S.denseBlockLength := ⟨fun i => absurd i.isLt (by omega), fun i => absurd i.isLt (by omega)⟩
  set lam := TS.adaptedExponent₁ with hlamdef
  obtain ⟨M, hM, hM1, -⟩ := CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg TS.denseBlockDataNoDeriv hfree0
    (max (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2))
  have hmx1 := le_max_left (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2)
  have hmx2 := le_max_right (TS.τ₀ + 1 + exponentMax lam + C + 1) (exponentMax lam + exponentSpread lam + 2 * C + 2)
  have hm2 : TS.τ₀ + 1 ≤ M - exponentMax lam - C - 1 := by linarith
  have hm3 : 0 < M - (exponentMax lam + exponentSpread lam + 2 * C + 1) := by linarith
  obtain ⟨Cev, hCevG, hCev1, -⟩ := CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg TS.denseBlockDataNoDeriv hfree0 (2 * C + 1)

  have hl2 := lam2abs_nonneg TS
  have hCT0 : ∀ d, 0 ≤ S.centreBound Cq d := fun d => le_max_left _ _
  choose Mp hMpG hMpb hMp0 using fun d : S.extendedTower.Index → Ω × ℝ => CodimOne.CurvesInputs.exists_mem_divisibleValueGroup_ge_nonneg TS.denseBlockDataNoDeriv hfree0
    (max (L.minScale + TS.adaptedExponent₂AbsMax) (max (2 * (3 * TS.adaptedExponent₂AbsMax + C + S.centreBound Cq d) + 1) (C + realValuation S L.positiveMonomial + TS.adaptedExponent₂AbsMax)))
  have hMpb1 : ∀ d, L.minScale + TS.adaptedExponent₂AbsMax ≤ Mp d := fun d => (le_max_left _ _).trans (hMpb d)
  have hMpb2 : ∀ d, 2 * (3 * TS.adaptedExponent₂AbsMax + C + S.centreBound Cq d) + 1 ≤ Mp d := fun d =>
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hMpb d)
  have hMpb3 : ∀ d, C + realValuation S L.positiveMonomial + TS.adaptedExponent₂AbsMax ≤ Mp d := fun d =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hMpb d)
  let Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ := fun d => TS.chartExponents (Mp d)
  have hMf : ∀ d i, Mf d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ Mf d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ Mf d i := fun d i =>
    ⟨(Mv_bounds TS hTS (hMpG d) (hMpb1 d) (hMp0 d) i).1, (Mv_bounds TS hTS (hMpG d) (hMpb1 d) (hMp0 d) i).2,
      (Mv_bounds TS hTS (hMpG d) (hMpb3 d) (hMp0 d) i).2⟩
  obtain ⟨Q0, hQ0, -, hQ0m⟩ := hQ0f Mf hMf

  let E0y : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun _ => {C, M, Cev} ∪ (Finset.univ.image TS.frame.frameExponent) ∪
    (Finset.univ.image TS.adaptedExponent₂)
  let Qy : RequirementRules S.extendedTower := rulesOfLists S.frame S.extendedTower S.extendedTower.numBlocks (S.extendedTower.numBlocks + 1) intelS ∅ E0y (fun _ => {C}) ∅
  let CTf : (S.extendedTower.Index → Ω × ℝ) → ℝ := fun d => S.centreBound Cq d
  let Pn : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun d => {C} ∪
    (Finset.univ.image fun i => TS.chartExponents (Mp d) i - Mp d / 2) ∪
    (Finset.univ.image fun i => TS.chartExponents (Mp d) i - Mp d / 2 + CTf d) ∪
    (Finset.univ.image fun l => Mp d / 2 + TS.adaptedExponent₂ l + CTf d) ∪
    (Finset.univ.image fun x : Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) × Fin (S.dim - S.numRoots) =>
      Mp d / 2 - TS.adaptedExponent₂ x.2.1 - TS.adaptedExponent₂ x.2.2 + TS.adaptedExponent₂ x.1 + CTf d) ∪ {Mp d / 2 - (C + CTf d)}
  let E0n : (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun d => Pn d ∪ {Mp d, Mp d / 2, CTf d}
  let Qn : RequirementRules S.extendedTower := rulesOfLists S.frame S.extendedTower (S.extendedTower.numBlocks + 1) (S.extendedTower.numBlocks + 2) ∅ ∅ E0n Pn ∅
  let Qall : RequirementRules S.extendedTower := ((Qup.union Q0).union Qn).union Qy
  have hQall : Qall.IsAdmissible S.frame := RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible
    (RequirementRules.union_isAdmissible hQup hQ0) (rulesOfLists_isAdmissible _ _ _ _ _ _ _ _ _)) (rulesOfLists_isAdmissible _ _ _ _ _ _ _ _ _)
  obtain ⟨hm1, c, Ry, Dsh, hc, hQc, hcy, hT0, hDsh⟩ := hThick0 S Ξ TS hTS hTw hz0 zd C hCB hCG hC0' Qall hQall
  have hQ123 := RequirementRules.meets_union_left hQc
  have hMR : MeetsTowerChartRules S L Cq c (Mf c.dataPairs) := hQ0m c hc
    (RequirementRules.meets_union_left (RequirementRules.meets_union_left hQ123)) (RequirementRules.meets_union_right (RequirementRules.meets_union_left hQ123))
  obtain ⟨c', hgam, ha, hrho', hkap, hc', hMR', hpres, -, mp, hmp, ζ, hζ, hprim⟩ :=
    towerChartResidueFieldEnlargementExists S hSG L hL Cq hCq c (Mf c.dataPairs) (fun i => (hMf c.dataPairs i).1) hMR
  have hQc' : Qall.Meets c' := hpres Qall hQc
  have hdat : c'.dataPairs = c.dataPairs := by funext p; simp only [TowerChart.dataPairs, ha, hrho']
  obtain ⟨hyTop, -, hyE, hyEp, -⟩ := rulesOfLists_meets_spec (RequirementRules.meets_union_right hQc')
  obtain ⟨-, -, hnE, hnEp, -⟩ := rulesOfLists_meets_spec (RequirementRules.meets_union_right (RequirementRules.meets_union_left hQc'))
  have hEpn : ∀ e, e ∈ Pn c'.dataPairs → e ∈ divisibleValueGroup S.residueField → 0 ≤ e → IsChartExponent S c' e := by
    intro e he hG h0
    exact isChartExponent_of_mem_lat hF c' h0 (hnE e (Finset.mem_union_left _ he) hG) (fun hp => hnEp e he hG hp)
  have hcykc : chartOfTowerEq hTw c = (hTw ▸ c : TowerChart S.frame T1) := rfl
  obtain ⟨hgz, haz, hrz⟩ := cast_chart_gam_a_rho_eq hTw c c' hgam ha hrho'
  have hRykap : c.residueField = Ry.residueField := by
    have : (chartOfTowerEq hTw c).residueField = c.residueField := (cast_kap_lat_R_zero_eq hTw c).1
    rw [← this, hcy]; rfl
  refine ⟨⟨M, zd, c', Mp c'.dataPairs, L, Cq, g, fpc, aij, Bco, eli, elll, cst, Cev⟩, ?_, hLink⟩
  have hMpG' := hMpG c'.dataPairs
  have hMp2 := hMpb2 c'.dataPairs
  have hCTG : S.centreBound Cq c'.dataPairs ∈ divisibleValueGroup S.residueField := CT_mem_divisibleValueGroup hCq hc'
  have hCT0' := hCT0 c'.dataPairs
  have hhalf : TS.adaptedExponent₂AbsMax ≤ Mp c'.dataPairs / 2 := by linarith
  refine
    { denseExponent_mem_divisibleValueGroup := hM
      denseRadius_eq := fun i => absurd i.isLt (by omega)
      denseCentres_spec := ⟨fun i => (Fin.cast (hz0 : TS.denseBlockDataNoDeriv.trdeg = 0) i).elim0, fun i => absurd i.isLt (by omega)⟩
      denseExponent_clears_denominators := hm1
      denseExponent_ge_tower := hm2
      denseExponent_large := hm3
      evalConst_spec := ⟨hCevG, hyE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))) hCevG, hCev1⟩
      saturatingElement_spec := ⟨hg, hgM⟩
      frameDeriv_expansion := fun j => ⟨(hexp j).1, (hexp j).2.1, hfpc j, haij j, heli j, helll j⟩
      frameCoeff_integral := fun j => ?_
      structConst_spec := ⟨fun i j => (hcst i j).1, hcstL⟩
      ruleList_spec := ⟨hL, hCB, hzC⟩
      tower_shape := Or.inr ⟨hz0, hTw, ?_⟩
      meetsRules := ⟨by rw [hdat]; exact hMR', dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible S L c' hDnLC (centre_isAlgebraic hS hc'), hCq⟩
      completionExponent_mem_divisibleValueGroup := hMpG'
      completionExponent_ge_listBound := by linarith [hMpb1 c'.dataPairs]
      completionExponent_large := by show 3 * TS.adaptedExponent₂AbsMax + (C + S.centreBound Cq c'.dataPairs) < Mp c'.dataPairs / 2; linarith
      completionExponent_ge_weight := by linarith [hMpb3 c'.dataPairs]
      exponents_mem_lattice := ⟨fun j => hyE _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))) (hTS.isTerminalFrame.frameExponent_mem_divisibleValueGroup j),
        fun i => absurd i.isLt (by omega),
        fun l => hyE _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)) (hTS.adaptedExponent₂_mem_divisibleValueGroup l),
        hyE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) hM,
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hMpG',
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (half_mem_divisibleValueGroup hMpG'),
        hyE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) hCG,
        hnE _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hCTG⟩
      powers_mem_maxIdeal := ?_
      exists_primitiveRoot := ⟨mp, hmp, ζ, hζ, hprim⟩ }
  · have htopI : ∀ x ∈ intelS, x ∈ c'.stageRing S.extendedTower.numBlocks := fun x hx =>
      hyTop le_rfl x hx (hKa ▸ hintelO (Finset.mem_coe.2 hx))
    exact ⟨fun l => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩)))⟩),
      fun q => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩)))⟩),
      fun i => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))⟩),
      fun l l' => htopI _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, l'), Finset.mem_univ _, rfl⟩)⟩)⟩
  ·
    have hgz' : (chartOfTowerEq hTw c').exponent = (chartOfTowerEq hTw c).exponent := hgz
    have haz' : (chartOfTowerEq hTw c').center = (chartOfTowerEq hTw c).center := haz
    have hrz' : (chartOfTowerEq hTw c').radius = (chartOfTowerEq hTw c).radius := hrz
    refine ⟨Ry, Dsh, ?_, hRykap ▸ hkap, fun p => ?_, hDsh, hT0⟩
    · rw [hgz', hcy]; rfl
    · rw [haz', hrz', hcy]; exact ⟨rfl, rfl⟩
  · refine ⟨isChartExponent_of_mem_lat hF c' hC0' (hyE _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) hCG) (fun hp => hyEp _ (Finset.mem_singleton_self _) hCG hp),
      fun q => absurd q.isLt (by omega), fun i => absurd i.isLt (by omega), fun j i => absurd i.isLt (by omega),
      fun j i => absurd i.isLt (by omega),
      fun i => hEpn _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))))) (sub_mem (Mv_bounds TS hTS hMpG' (hMpb1 _) (hMp0 _) i).1 (half_mem_divisibleValueGroup hMpG'))
        (half_le_Mv TS (hMp0 _) hhalf i),
      fun i => hEpn (TS.chartExponents (Mp c'.dataPairs) i - Mp c'.dataPairs / 2 + S.centreBound Cq c'.dataPairs) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))))
        (add_mem (sub_mem (Mv_bounds TS hTS hMpG' (hMpb1 _) (hMp0 _) i).1 (half_mem_divisibleValueGroup hMpG')) hCTG)
        (by linarith [half_le_Mv TS (hMp0 _) hhalf i]),
      fun l => hEpn (Mp c'.dataPairs / 2 + TS.adaptedExponent₂ l + S.centreBound Cq c'.dataPairs) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))))
        (add_mem (add_mem (half_mem_divisibleValueGroup hMpG') (hTS.adaptedExponent₂_mem_divisibleValueGroup l)) hCTG)
        (by linarith [neg_abs_le (TS.adaptedExponent₂ l), abs_le_lam2abs TS l]),
      fun l l' l'' => hEpn (Mp c'.dataPairs / 2 - TS.adaptedExponent₂ l' - TS.adaptedExponent₂ l'' + TS.adaptedExponent₂ l + S.centreBound Cq c'.dataPairs)
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(l, l', l''), Finset.mem_univ _, rfl⟩)))
        (add_mem (add_mem (sub_mem (sub_mem (half_mem_divisibleValueGroup hMpG') (hTS.adaptedExponent₂_mem_divisibleValueGroup l')) (hTS.adaptedExponent₂_mem_divisibleValueGroup l''))
          (hTS.adaptedExponent₂_mem_divisibleValueGroup l)) hCTG)
        (by linarith [le_abs_self (TS.adaptedExponent₂ l'), abs_le_lam2abs TS l', le_abs_self (TS.adaptedExponent₂ l''),
          abs_le_lam2abs TS l'', neg_abs_le (TS.adaptedExponent₂ l), abs_le_lam2abs TS l]),
      hEpn _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)) (sub_mem (half_mem_divisibleValueGroup hMpG') (add_mem hCG hCTG))
        (by show 0 ≤ Mp c'.dataPairs / 2 - (C + S.centreBound Cq c'.dataPairs); linarith)⟩

theorem terminalChartExists_of_inputs (hD8b : SaturatingElementExists (k := k) (Ω := Ω) (E := E)) (hD8c : FrameDerivExpansion (k := k) (Ω := Ω) (E := E))
    (hL5 : FrameBracketIntegral (k := k) (Ω := Ω) (E := E)) (hDjT : FrameDerivPreservesResidueField (k := k) (Ω := Ω) (E := E))
    (hList : ExistsScaledList (k := k) (Ω := Ω) (E := E)) (hIntel : TerminalIntegralElementsMemIntegers (k := k) (Ω := Ω) (E := E))
    (hThick0 : ExistsThickDataWithRulesEmptyBlock (k := k) (Ω := Ω) (E := E)) : TerminalChartExists (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hTS D hComp hConv hMon hPos hDiv
  rcases Nat.eq_zero_or_pos S.denseBlockLength with h0 | hc2
  · exact terminalChartExists_of_empty_block hD8b hD8c hL5 hDjT hList hIntel hThick0 S Ξ TS hTS D hComp hConv hMon hPos hDiv h0
  · exact terminalChartExists_of_nonempty_block hD8b hD8c hL5 hDjT hList hIntel S Ξ TS hTS D hComp hConv hMon hPos hDiv hc2

end Foliation.AllRanks.Local.TerminalCase
