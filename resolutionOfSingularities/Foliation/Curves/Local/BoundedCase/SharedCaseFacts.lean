import Foliation.Curves.Local.BoundedCase.PerturbationGoodness
import Foliation.Curves.Local.NormalModule.UnboundedCaseLemmas
import Foliation.Curves.Local.NormalModule.DenseBlockBase

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Dzeta
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem basisDerivation_lastIdx_eq_zero_of_mem_base (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
    {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart) (l : Fin n) {s : Ω} (hs : s ∈ T.stageField F T.numBlocks) :
    derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z l)))) s = 0 :=
  ((basisFieldsCompatibleWithTruncation h h10) T z hT' c hc).2 l s hs

theorem basisDerivation_lastIdx_apply_u_lastIdx (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
    {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart) (l q : Fin n) :
    derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z l)))) (c.normalizedCoord (T.lastIdx z q)) = if l = q then 1 else 0 := by
  have hm : c.normalizedCoord (T.lastIdx z q) ∈ (T.snoc z).stageField F (T.snoc z).numBlocks :=
    Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z q)))
  have := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (.inr (.inr (T.lastIdx z l))) (.inr (.inr (T.lastIdx z q)))
    ⟨c.normalizedCoord (T.lastIdx z q), hm⟩ rfl
  rw [derivationToFun_apply_of_mem _ hm, this]
  by_cases hlq : l = q
  · subst hlq; simp
  · rw [if_neg, if_neg hlq]
    intro heq; simp only [Sum.inr.injEq] at heq; exact hlq (T.lastIdx_injective z heq)

end Dzeta

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {U : BoundedCaseChoices K F D}

theorem denseData_dhat_eq_continuousExtension (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) : U.denseData.extendedDerivation = continuousExtension D := by
  classical
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hLK : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks ≤ algClosureInCompletion K := (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT U.adaptedTower.tower.numBlocks U.adaptedTower.tower.numBlocks le_rfl).2
  obtain ⟨hDD, hagree, -⟩ := I.continuousExtensionOfBounded I.standing D hU.isStdDer hU.bddKa
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : U.denseData.towerTopField, θ a = U.denseData.derivationFn a := by
    refine ⟨continuousExtension D, hDD, fun a => ?_⟩
    have := hagree ⟨a, hLK a.2⟩
    rw [this]
    show _ = derivationToFun D (a : Ω)
    rw [derivationToFun_apply_of_mem D (hLK a.2)]
  have huniq := (I.c1L15.2.2.1 U.adaptedTower.tower hU.isC4Tower.1).1 (restrictDerivation hLK D)
  have h1 : U.denseData.extendedDerivation ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, U.denseData.extendedDerivation a = restrictDerivation hLK D a := by
    unfold DenseBlockData.extendedDerivation
    rw [dif_pos hex]
    refine ⟨hex.choose_spec.1, fun a => ?_⟩
    rw [hex.choose_spec.2 a, restrictDerivation_apply]; rfl
  have h2 : continuousExtension D ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, continuousExtension D a = restrictDerivation hLK D a := by
    refine ⟨hDD, fun a => ?_⟩
    rw [restrictDerivation_apply, hagree ⟨a, hLK a.2⟩, derivationToFun_apply_of_mem D (hLK a.2)]
  exact huniq.unique h1 h2

theorem flatChart_eta_eq_coe (hU : U.IsGoodSetup) : U.flatChart.totalGap = ((U.flatEtaReal : ℝ) : EReal) := by
  have htop : U.flatChart.totalGap ≠ ⊤ := eta_ne_top_of_thick hU.isC4Tower.1.2.1 U.flatChart
  have hbot : U.flatChart.totalGap ≠ ⊥ := by
    unfold TowerChart.totalGap
    refine Finset.sum_induction _ (fun x => x ≠ ⊥) (fun a b ha hb => ?_) EReal.zero_ne_bot (fun p _ => ?_)
    · rw [Ne, EReal.add_eq_bot_iff]; tauto
    · have hb : U.adaptedTower.tower.breadthAt F p ≠ ⊥ := by
        intro hb
        have hle : addVal (U.adaptedTower.tower.elemAt p - 0) ≤ U.adaptedTower.tower.breadthAt F p := by
          unfold BlockTower.breadthAt breadth
          exact le_iSup (fun a : U.adaptedTower.tower.stageField F p.1 => addVal (U.adaptedTower.tower.elemAt p - (a : Ω))) 0
        rw [hb, le_bot_iff, sub_zero] at hle
        unfold addVal at hle
        split_ifs at hle <;> simp at hle
      rw [sub_eq_add_neg, Ne, EReal.add_eq_bot_iff]
      push Not
      exact ⟨hb, by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _⟩
  unfold flatEtaReal
  rw [EReal.coe_toReal htop hbot]

theorem exists_sharpDerivation_of_pattern (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) {M : ℝ} (hMg : M ∈ divisibleValueGroup K) (hM : U.thickThreshold < M)
    {zd : BlockData Ω U.denseCard} (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd) (hpat : zd.radius = U.rhoPattern M) :
    ∃ Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
      (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (Dsh h : Ω) = U.denseData.sharpDerivationFn zd U.coeffValBound h) ∧
      ((U.adaptedTower.φ + U.adaptedTower.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn U.adaptedTower.topField (fun h => continuousExtension D h - (Dsh h : Ω)) := by
  classical
  have hn := hU.denseCard_pos
  have hρ := U.rhoPattern_lower_le_rhoMin hn hpat
  have hM' : U.thickThreshold < M := hM
  unfold thickThreshold at hM'
  have hM1 : U.ρ7 + U.denseCard * |U.patternStep| < M := lt_of_le_of_lt (le_max_left _ _) hM'
  have hM2 : U.adaptedTower.φ + U.adaptedTower.τ + 1 + U.coeffValBound + U.flatEtaReal + U.denseCard * |U.patternStep| < M := lt_of_le_of_lt (le_max_right _ _) hM'
  obtain ⟨c, hadm⟩ := hU.hρ7 zd hzd (by linarith)
  have hmem : ∀ e, U.denseData.denseEval zd U.coeffValBound (U.denseData.coeff e) ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks :=
    I.c3D8mem U.denseData hU.isStandard hn U.coeffValBound U.coeffValBound zd c hU.isCBound (Or.inr rfl) hadm
  let Dsh : Derivation k U.denseData.towerTopField U.denseData.towerTopField :=
    ∑ e, (⟨U.denseData.denseEval zd U.coeffValBound (U.denseData.coeff e), hmem e⟩ : U.denseData.towerTopField) • U.denseData.basisDerivation e
  have hval : ∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (Dsh h : Ω) = U.denseData.sharpDerivationFn zd U.coeffValBound h := by
    intro h
    rw [← derivationToFun_apply_of_mem Dsh h.2]
    simp only [Dsh, derivationToFun_sum, derivationToFun_smul]
    rfl
  refine ⟨Dsh, hval, ?_⟩
  have h6 := ((I.c3L6 U.denseData hU.isStandard hn U.coeffValBound zd) hU.isCBound).2.1 ⟨U.coeffValBound, c, Or.inr rfl, hadm⟩
  have heq : (fun h : U.adaptedTower.topField => continuousExtension D h - (Dsh h : Ω)) =
      (fun a : U.denseData.towerTopField => U.denseData.extendedDerivation a - U.denseData.sharpDerivationFn zd U.coeffValBound a) := by
    funext h; rw [hval, denseData_dhat_eq_continuousExtension I hU]
  rw [heq]
  refine le_trans ?_ h6
  have he : U.denseData.flatChart.totalGap = ((U.flatEtaReal : ℝ) : EReal) := flatChart_eta_eq_coe hU
  rw [he, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

theorem phi_le_derivationOrderOn_sharpDerivation (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) (Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks))
    (hphi : ((U.adaptedTower.φ + U.adaptedTower.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn U.adaptedTower.topField (fun h => continuousExtension D h - (Dsh h : Ω))) :
    (U.adaptedTower.φ : EReal) ≤ derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => (Dsh h : Ω)) := by
  have e1 : (fun h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks => (Dsh h : Ω)) =
      fun h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks => derivationToFun Dsh (h : Ω) := by
    funext h; rw [derivationToFun_apply_of_mem Dsh h.2]
  have e2 : (fun h : U.adaptedTower.topField => continuousExtension D h - (Dsh h : Ω)) =
      fun h : U.adaptedTower.topField => (fun a => continuousExtension D a - derivationToFun Dsh a) (h : Ω) := by
    funext h; show _ = continuousExtension D h - derivationToFun Dsh h; rw [derivationToFun_apply_of_mem Dsh h.2]
  rw [e1]
  rw [e2] at hphi
  have h0 : derivationToFun Dsh 0 = 0 := by
    rw [derivationToFun_apply_of_mem Dsh (zero_mem _)]
    have : (⟨0, zero_mem _⟩ : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) = 0 := rfl
    rw [this, map_zero]; rfl
  have h0' : continuousExtension D 0 - derivationToFun Dsh 0 = 0 := by rw [h0, map_zero, sub_zero]
  have hB1 := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := U.adaptedTower.topField) (θ := fun a => continuousExtension D a - derivationToFun Dsh a) h0').1 hphi
  have hB0 : DerivationOrderGeOn (continuousExtension D) Set.univ U.adaptedTower.φ := coe_le_phi_iff_derivationOrderGeOn.1 (le_of_eq U.adaptedTower.hφ.symm)
  refine (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (θ := fun a => derivationToFun Dsh a) h0).2 fun h hh => ?_
  have a1 := hB0 h (Set.mem_univ _)
  have a2 : ‖continuousExtension D h - derivationToFun Dsh h‖ ≤ Real.exp (-(U.adaptedTower.φ + U.adaptedTower.τ + 1)) * ‖h‖ := hB1 h hh
  show ‖derivationToFun Dsh h‖ ≤ _
  have hτ := U.adaptedTower.hτ
  have hexp : Real.exp (-(U.adaptedTower.φ + U.adaptedTower.τ + 1)) ≤ Real.exp (-U.adaptedTower.φ) :=
    Real.exp_le_exp.2 (by linarith)
  have hsplit : derivationToFun Dsh h = continuousExtension D h + -(continuousExtension D h - derivationToFun Dsh h) := by ring
  rw [hsplit]
  calc ‖continuousExtension D h + -(continuousExtension D h - derivationToFun Dsh h)‖
      ≤ max ‖continuousExtension D h‖ ‖-(continuousExtension D h - derivationToFun Dsh h)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ Real.exp (-U.adaptedTower.φ) * ‖h‖ := by
      rw [norm_neg]
      refine max_le a1 (le_trans a2 ?_)
      exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

theorem isChart_snocWith_of_meets_caseRules (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) (cs : ExponentCase) (gamOf : ℝ → ℝ) {M : ℝ} (hMg : M ∈ divisibleValueGroup K)
    {zd : BlockData Ω U.denseCard} (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd) (hpat : zd.radius = U.rhoPattern M)
    {c0 : TowerChart F U.adaptedTower.tower} (hc0 : c0.IsTowerChart) (γ : ℝ) (hown : (U.caseRules cs gamOf zd γ).Meets c0) :
    (TowerChart.snocWith (z := U.denseBlock) c0 zd).IsTowerChart := by
  have hF := I.standing.2
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd (gamOf γ)) (U.positiveExponentRequirements cs zd γ (gamOf γ))).Meets
      c0 := hown
  rw [TowerChart.isChart_snoc_iff, TowerChart.restrict_snocWith, TowerChart.lastBlockData_snocWith]
  refine ⟨hc0, hzd, fun l => rulesOfLists_meets_mem_lattice hown' (U.rho_mem_latticeRequirements zd _ _ l) (hzd l).2.1, fun l => ?_⟩

  by_cases ha : zd.center l = 0
  · rw [ha]; exact ⟨0, by simp⟩
  have hvg : addValReal (zd.center l) ∈ divisibleValueGroup K := I.c1D1.1 _ ha
  have hClg : U.integralityExponent zd l ∈ divisibleValueGroup K := by
    unfold integralityExponent
    rcases le_total 0 (-addValReal (zd.center l)) with h | h
    · rw [max_eq_right h]; exact neg_mem hvg
    · rw [max_eq_left h]; exact zero_mem _
  have hCl0 : 0 ≤ U.integralityExponent zd l := le_max_left _ _
  have hLJ0 : F.valuePow (U.integralityExponent zd l) ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks :=
    (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT 0 U.adaptedTower.tower.numBlocks (Nat.zero_le _)).1 (I.c1Basic.1 _ hClg)
  have hO : F.valuePow (U.integralityExponent zd l) * zd.center l ∈ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) := by
    refine ⟨mul_mem hLJ0 (hzd l).1, ?_⟩
    rw [norm_mul, norm_xpow_eq_exp hF hClg, norm_eq_exp_neg_addValReal ha, ← Real.exp_add, Real.exp_le_one_iff]
    have : -addValReal (zd.center l) ≤ U.integralityExponent zd l := le_max_right _ _
    linarith
  have hmem := rulesOfLists_meets_mem_ring hown' (U.xpow_Cl_mul_mem_ringRequirements zd l) hO
  have hx0 : F.valuePow (U.integralityExponent zd l) ∈ c0.stageRing 0 :=
    xpow_mem_R_zero_of_nonneg hF hCl0 (fun hp => rulesOfLists_meets_xpow_mem_maxIdeal hown' (U.cl_mem_positiveExponentRequirements zd _ _ cs γ l) hClg hp)
  have hmon := (I.c1D5mon c0.toBaseChart hc0.isBaseChart (U.integralityExponent zd l) hClg).1
  rw [TowerChart.R_zero] at hx0
  have hlat : U.integralityExponent zd l ∈ c0.lattice := chart_mem_lat_of_mem_closure c0 (hmon.1 hx0)
  exact chart_mem_Rx_of_xpow_mul_mem c0 hF hc0.isBaseChart hlat hmem

theorem nu_xpow_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : addVal (F.valuePow γ) = ((γ : ℝ) : EReal) := by
  rw [ThickTowers.nu_eq_neg_log_norm (hF.valuePow_ne_zero γ hγ), norm_xpow_eq_exp hF hγ, Real.log_exp, neg_neg]

theorem le_nu_of_norm_xpow_neg_mul_le_one (hF : F.IsMonomialFrame) {N : ℝ} (hN : N ∈ divisibleValueGroup K) {h : Ω} (H : ‖F.valuePow (-N) * h‖ ≤ 1) :
    ((N : ℝ) : EReal) ≤ addVal h := by
  rw [coe_le_nu_iff_norm_le]
  rw [norm_mul, norm_xpow_eq_exp hF (neg_mem hN), neg_neg] at H
  have hp := Real.exp_pos N
  calc ‖h‖ = Real.exp (-N) * (Real.exp N * ‖h‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-N) * 1 := mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
    _ = Real.exp (-N) := mul_one _

theorem nu_eq_top_iff_eq_zero {a : Ω} : addVal a = ⊤ ↔ a = 0 := by
  constructor
  · intro h; by_contra ha; rw [ThickTowers.nu_eq_neg_log_norm ha] at h; exact EReal.coe_ne_top _ h
  · rintro rfl; exact ThickTowers.nu_zero_eq_top

theorem addValReal_pos_of_norm_lt_one {a : Ω} (ha : a ≠ 0) (h1 : ‖a‖ < 1) : 0 < addValReal a := by
  unfold addValReal
  have := Real.log_neg (norm_pos_iff.mpr ha) h1
  linarith

noncomputable def zDataMargin (zd : BlockData Ω U.denseCard) (q : Fin U.denseCard) : ℝ := (addVal (zd.normalizedCoord F U.denseBlock q)).toReal

structure LocalChartFacts (cs : ExponentCase) (gamOf : ℝ → ℝ) (M : ℝ) (zd : BlockData Ω U.denseCard) (γ : ℝ)
    (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) : Prop where
  caseChartProperties : U.CaseChartProperties cs gamOf M zd γ c
  zeta_eq_newCoord : ∀ q, U.denseData.denseCoordinate zd q = c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)
  norm_newCoord_lt_one : ∀ q, ‖c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)‖ < 1
  margin_pos : ∀ q, 0 < U.zDataMargin zd q
  nu_newCoord_eq_margin : ∀ q, addVal (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) = ((U.zDataMargin zd q : ℝ) : EReal)
  scaledGCoeff_mem_base : ∀ i, U.scaledGCoeff zd i ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks
  scaledHCoeff_mem_base : ∀ i q, U.scaledHCoeff zd i q ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks
  derivation_newCoord_congr : ∀ i, F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) *
    (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
      ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) ∈
      c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  scaledHCoeff_mem_chartRing : ∀ i q, U.scaledHCoeff zd i q ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  residueHMatrix_mem_residueFields : ∀ i q, U.residueHMatrix zd i q ∈ c.residueField ∧ U.residueHMatrix zd i q ∈ residueCoordAlgClosure F
  scaledHCoeff_sub_residue_monomialUnit : ∀ i q, U.scaledHCoeff zd i q - U.residueHMatrix zd i q = 0 ∨
                                       (0 < addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) ∧
                                         c.restrict.IsMonomialTimesUnit U.adaptedTower.tower.numBlocks (addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) (U.scaledHCoeff zd i q - U.residueHMatrix zd i q))
  residueHMatrix_eq_companion : U.residueHMatrix zd = NormalModule.companion (residueNormalizedCoeffs F U.α U.patternStep)
  not_isNilpotent_residueHMatrix_iff : ¬ IsNilpotent (U.residueHMatrix zd) ↔ newtonSlopeOfCoeffs U.α = (U.patternStep : EReal)
  le_nu_scaledGCoeff : ∀ (hU1 : 1 ≤ U.denseCard) i, ((min (min U.adaptedTower.φ U.patternStep + finMin U.denseCard hU1 (U.zDataMargin zd)) (M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal) : ℝ) : EReal) ≤
    addVal (U.scaledGCoeff zd i)
  scaledGCoeff_monomialUnit : ∀ i, U.scaledGCoeff zd i ≠ 0 → c.restrict.IsMonomialTimesUnit U.adaptedTower.tower.numBlocks (addValReal (U.scaledGCoeff zd i)) (U.scaledGCoeff zd i)
  monomialLogDer_mem_chartRing_of_phiBaseField_eq_zero : phiBaseField F D = 0 → ∀ i, U.denseData.logDerivativeOfMonomial zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  monomialLogDer_eq_zero_of_phiBaseField_eq_top : phiBaseField F D = ⊤ → ∀ i, U.denseData.logDerivativeOfMonomial zd i = 0
  le_nStarOfChart : M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal ≤ U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)

theorem localChartFacts_of_meets (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) (cs : ExponentCase) (gamOf : ℝ → ℝ) {M : ℝ} (hMg : M ∈ divisibleValueGroup K)
    (hM : U.caseThreshold < M) {zd : BlockData Ω U.denseCard} (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd)
    (hpat : zd.radius = U.rhoPattern M) {c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)} (hc : c.IsTowerChart) (hcl : c.lastBlockData = zd)
    (γ : ℝ) (hown : (U.caseRules cs gamOf zd γ).Meets c.restrict)
    (htop : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) : U.LocalChartFacts cs gamOf M zd γ c := by
  classical
  have hF := I.standing.2
  have hn := hU.denseCard_pos
  have hU1 : 1 ≤ U.denseCard := hn
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have cf := caseChartProperties I hU cs gamOf hMg hM hzd hpat hc hcl γ hown htop
  have hadm := cf.admissible
  have ft := topLevelRegularity_of_isChart I.c1L7 hT' c hc
  have hR0 : ∀ x ∈ c.stageRing 0, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx => monotone_R c (Nat.zero_le _) hx
  have hRJ : ∀ x ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := restr_R_subset_snoc_R I.standing I.c1L10 hT' hc
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hU.isStandard.flatChart_isChart.isBlockData p.1 p.2).2.1
  have hCg := hU.isCBound.1
  have hC0 := hU.isCBound.2.1
  have hetaF0 : 0 ≤ U.flatEtaReal := le_trans cf.σ0 cf.σle
  have hCev0 : 0 ≤ U.evalBound := by have := hU.two_mul_coeffValBound_add_flatEtaReal_le_evalBound; linarith
  have h2Cσ : 2 * U.coeffValBound + U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := add_mem (by simpa using NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2) hσg

  have hzeta : ∀ q, U.denseData.denseCoordinate zd q = c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) := fun q => by
    rw [c.u_lastIdx q, hcl]; rfl
  have hζsmall : ∀ q, ‖c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)‖ < 1 := fun q => TowerChart.norm_u_lt_one c hF hc _
  have hζne : ∀ q, c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) ≠ 0 := by
    intro q h0
    rw [← hzeta q] at h0
    have hza : U.denseBlock q = zd.center q := by
      have h1 : (U.denseBlock q - zd.center q) / F.valuePow (zd.radius q) = 0 := h0
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact sub_eq_zero.mp h1
      · exact absurd h1 (hF.valuePow_ne_zero _ (hzd q).2.1)
    have htr := (DenseBlockData.algebraicIndependent_z_towerTopField U.denseData hU.isStandard).transcendental q
    apply htr
    show IsAlgebraic (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.denseBlock q)
    rw [hza]
    exact isAlgebraic_algebraMap (⟨zd.center q, (hzd q).1⟩ : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks)
  have hpat' : ∀ i : Fin U.denseData.trdeg, zd.radius i = M + ((i : ℕ) : ℝ) * U.patternStep := fun i => by rw [hpat]; rfl
  obtain ⟨hNb, hgX, hBaX, hrest⟩ := I.c3P5 U.denseData hU.isStandard hn U.coeffValBound M U.patternStep zd c hU.isCBound hMg hU.patternStep_mem_divisibleValueGroup hpat' U.coeffValBound
    (Or.inr rfl) hadm cf.xpow_abs_patternStep_mem_R cf.thresholdExponent_mem_Lat
  have hxC : ∀ h : Ω, F.valuePow (-(-(2 * U.coeffValBound + U.denseData.thickExponentDefect c))) * h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks →
      F.valuePow U.evalBound * h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro h hh
    rw [neg_neg] at hh
    have hsplit : F.valuePow U.evalBound = F.valuePow (U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c) * F.valuePow (2 * U.coeffValBound + U.denseData.thickExponentDefect c) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF (sub_mem (sub_mem hU.evalBound_mem_divisibleValueGroup (by simpa using NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2)) hσg) h2Cσ]
      congr 1; ring
    rw [hsplit, mul_assoc]
    exact mul_mem (hR0 _ cf.xpow_evalBound_sub_mem_R) hh
  have hxg : ∀ i, F.valuePow U.evalBound * U.denseData.derivationOfDenseDifference zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i => hxC _ (hgX i)
  have hxBa : ∀ i q, F.valuePow U.evalBound * U.denseData.approxConnectionEntry zd i q ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i q => hxC _ (hBaX i q)
  obtain ⟨hmemGH, hstar⟩ := hrest U.evalBound cf.evalBound_mem_lat hCev0 hxg hxBa
  have hGmem : ∀ i, U.scaledGCoeff zd i ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := fun i => (hmemGH i).1
  have hHmem : ∀ i q, U.scaledHCoeff zd i q ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := fun i q => (hmemGH i).2 q

  have hguard : ∀ i q, F.valuePow U.evalBound * U.denseData.approxConnectionEntry zd i q ∈ U.denseData.denseHenselAlgebra zd := by
    intro i q
    have hle := (I.c1L7 U.denseData.towerSnocDense hT' c hc).1 U.denseData.denseLevel
    rw [DenseBlockData.Ad_last_eq_Az (S := U.denseData) c, hcl] at hle
    exact hle (hxBa i q)
  obtain ⟨-, hL13b, -, hL13d⟩ := I.c3L13 U.denseData hU.isStandard hn U.coeffValBound U.coeffValBound zd c hU.isCBound (Or.inr rfl) hadm
  have heta : U.denseData.flatChart.totalGap = ((U.flatEtaReal : ℝ) : EReal) := flatChart_eta_eq_coe hU
  have hL13b' : ∀ i q, ((U.denseData.minDenseExponent zd - U.flatEtaReal - U.coeffValBound : ℝ) : EReal) ≤ addVal (U.denseData.approxConnectionEntry zd i q - U.denseData.connectionEntry i q) := by
    intro i q
    have := hL13b i q
    rwa [heta, ← EReal.coe_sub, ← EReal.coe_sub] at this
  have hρmin : U.denseData.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
    rw [hl]; exact (hzd l).2.1
  have hL13d' : ∀ i q, ((U.denseData.minDenseExponent zd - 2 * U.coeffValBound - U.denseData.thickExponentDefect c : ℝ) : EReal) ≤
      addVal (U.denseData.denseEval zd U.evalBound (U.denseData.approxConnectionEntry zd i q) - U.denseData.approxConnectionEntry zd i q) := by
    intro i q
    have hX := hL13d U.evalBound cf.evalBound_mem_lat hCev0 hxBa i q
    have hN : U.denseData.minDenseExponent zd - 2 * U.coeffValBound - U.denseData.thickExponentDefect c ∈ divisibleValueGroup K :=
      sub_mem (sub_mem hρmin (by simpa using NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2)) hσg
    have := le_nu_of_norm_xpow_neg_mul_le_one hF hN (ft.subset_normLeOneIn hX).2
    rw [← nu_neg] at this
    simpa using this
  have hthr : U.caseThreshold < M := hM
  unfold caseThreshold at hthr
  have habs1 := abs_nonneg U.evalBound
  have habs2 := abs_nonneg U.coeffValBound
  have habs3 := abs_nonneg U.flatEtaReal
  have habs4 := abs_nonneg U.patternStep
  have habs5 := abs_nonneg U.adaptedTower.φ
  have hnn : (0 : ℝ) ≤ U.denseCard := Nat.cast_nonneg _
  have hM14 : (U.denseData.trdeg : ℝ) * |U.patternStep| < M - lossBound U.denseData.trdeg U.patternStep U.coeffValBound U.flatEtaReal := by
    have hC := le_abs_self U.coeffValBound
    have he := le_abs_self U.flatEtaReal
    show (U.denseCard : ℝ) * |U.patternStep| < M - (3 * U.coeffValBound + U.flatEtaReal + 2 * U.denseCard * |U.patternStep|)
    nlinarith
  have hpatR : ∀ i : Fin U.denseData.trdeg, zd.radius i = M + (i : ℝ) * U.patternStep := fun i => by rw [hpat]; rfl
  obtain ⟨hHnn, hHbar, hcomp, hnil⟩ := I.c3L14v U.denseData hU.isStandard U.α zd U.coeffValBound U.evalBound U.patternStep M (U.denseData.thickExponentDefect c) U.flatEtaReal
    hU1 hU.patternStep_mem_divisibleValueGroup hU.patternStep_le_newtonSlopeOfCoeffs hpatR hC0 cf.σle hU.evalBound_mem_divisibleValueGroup hCev0 hguard hU.hΛ hL13b' hL13d' hM14

  have hkapR : ∀ x ∈ c.residueField, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx => ft.kap_subset hx
  have hHd : ∀ i q, U.scaledHCoeff zd i q - U.residueHMatrix zd i q = 0 ∨
      (0 < addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) ∧
        c.restrict.IsMonomialTimesUnit U.adaptedTower.tower.numBlocks (addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) := by
    intro i q
    by_cases h0 : U.scaledHCoeff zd i q - U.residueHMatrix zd i q = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < addVal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) := (hHbar i q).2
      rw [ThickTowers.nu_eq_neg_log_norm h0] at hpos
      refine ⟨EReal.coe_pos.mp hpos, cf.scaledHCoeff_sub_residueHMatrix_monoUnit i q ?_ h0⟩
      exact sub_mem (hHmem i q) ((I.c1Basic.2.2.2.1 U.adaptedTower.tower hT 0 U.adaptedTower.tower.numBlocks (Nat.zero_le _)).1
        (I.c1Basic.2.1 (residueInKappa_mem_residueCoordAlgClosure _)))
  have hHR : ∀ i q, U.scaledHCoeff zd i q ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro i q
    have hsplit : U.scaledHCoeff zd i q = U.residueHMatrix zd i q + (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) := by ring
    rw [hsplit]
    refine add_mem (hkapR _ (cf.residueHMatrix_mem_kap i q)) ?_
    rcases hHd i q with h0 | ⟨hv, hm⟩
    · rw [h0]; exact zero_mem _
    · have hvg : addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) ∈ divisibleValueGroup K := I.c1D1.1 _ hm.1
      obtain ⟨-, -, hu, -, hx⟩ := hm
      rw [abs_of_pos hv] at hx
      have e : U.scaledHCoeff zd i q - U.residueHMatrix zd i q = F.valuePow (addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) *
          (F.valuePow (-addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) * (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) := by
        rw [← mul_assoc, NormalModule.xpow_mul_xpow_neg hF hvg, one_mul]
      rw [e]
      exact mul_mem (hR0 _ hx) (hRJ _ hu)

  have hmgR : ∀ q, U.zDataMargin zd q = addValReal (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) := by
    intro q
    unfold zDataMargin
    have : zd.normalizedCoord F U.denseBlock q = c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) := hzeta q
    rw [this, ThickTowers.nu_eq_neg_log_norm (hζne q)]; rfl
  have hnuζ : ∀ q, addVal (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) = ((U.zDataMargin zd q : ℝ) : EReal) := by
    intro q; rw [hmgR, ThickTowers.nu_eq_neg_log_norm (hζne q)]; rfl
  have hmgpos : ∀ q, 0 < U.zDataMargin zd q := fun q => by rw [hmgR]; exact addValReal_pos_of_norm_lt_one (hζne q) (hζsmall q)

  have hell : ∀ l, ∃ cq : Fin F.valueRank → ℚ, U.denseData.logDerivativeOfMonomial zd l = ∑ i, (cq i : Ω) * U.denseData.frameLogDerivative i := by
    intro l
    have hsp := hF.valueCoord_span _ (hzd l).2.1
    obtain ⟨cq, hcq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hsp
    refine ⟨cq, (I.c3L4 U.denseData hU.isStandard hn U.coeffValBound zd hU.isCBound hzd).2.2.1 l cq ?_⟩
    rw [← hcq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
  have hell0 : phiBaseField F D = 0 → ∀ i, U.denseData.logDerivativeOfMonomial zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro _ l
    obtain ⟨cq, hcq⟩ := hell l
    rw [hcq]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (cf.ax_mem_R i)
    have : ((cq i : ℚ) : Ω) = algebraMap k Ω ((cq i : ℚ) : k) := (map_ratCast (algebraMap k Ω) (cq i)).symm
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  have hellT : phiBaseField F D = ⊤ → ∀ i, U.denseData.logDerivativeOfMonomial zd i = 0 := by
    intro htop l
    obtain ⟨cq, hcq⟩ := hell l
    have hax : ∀ i, U.denseData.frameLogDerivative i = 0 := by
      intro i
      have h1 : addVal (frameCoeffs F D (.inl i)) = ⊤ := by
        unfold phiBaseField at htop
        exact (iInf_eq_top.1 htop) (.inl i)
      exact nu_eq_top_iff_eq_zero.1 h1
    rw [hcq]; simp [hax]

  have hNg : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ divisibleValueGroup K := by
    unfold DenseBlockData.thresholdExponent
    refine sub_mem (sub_mem (sub_mem hMg ?_) ?_) hσg
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup (NormalModule.abs_mem_divisibleValueGroup hU.patternStep_mem_divisibleValueGroup) (2 * U.denseData.trdeg)
      simpa [mul_assoc] using this
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2; simpa using this
  have hstar' : ∀ i, F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) *
      (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
        ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) ∈
        c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro i
    have := hstar i
    simp only [DenseBlockData.InXPowMulChart, hzeta] at this
    exact this
  have hNs : M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal ≤ U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) := by
    unfold DenseBlockData.thresholdExponent lossBound
    have := cf.σle
    show M - (3 * U.coeffValBound + U.flatEtaReal + 2 * U.denseCard * |U.patternStep|) ≤ M - 2 * U.denseCard * |U.patternStep| - 2 * U.coeffValBound - U.denseData.thickExponentDefect c
    linarith
  obtain ⟨hDD, hagree, -⟩ := I.continuousExtensionOfBounded I.standing D hU.isStdDer hU.bddKa
  have hLz : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hU.isC4Tower.2.2.2.2.2.2
  have hphiD : ∀ a : Ω, a ∈ algClosureInCompletion K → a ≠ 0 → (U.adaptedTower.φ : EReal) + addVal a ≤ addVal (derivationToFun D a) := by
    intro a ha ha0
    have h1 : derivationOrder (continuousExtension D) ≤ addVal (continuousExtension D a) - addVal a := iInf₂_le a ha0
    rw [U.adaptedTower.hφ, ThickTowers.nu_eq_neg_log_norm ha0] at h1
    rw [ThickTowers.nu_eq_neg_log_norm ha0, derivationToFun_apply_of_mem D ha, ← hagree ⟨a, ha⟩]
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 h1
  have hζK : ∀ q, c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) ∈ algClosureInCompletion K := fun q => by
    rw [← hLz]; exact Derivations.coord_mem_L_top I.standing hT' hc (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock q)))
  have hphiL0 : (U.adaptedTower.φ : EReal) ≤ U.denseData.baseDerivationOrder := by
    unfold DenseBlockData.baseDerivationOrder
    refine le_inf (le_iInf fun i => ?_) (le_iInf fun j => ?_)
    · have hx : F.valueCoord i ∈ algClosureInCompletion K := intermediateField_le_ka K (hF.valueCoord_mem i)
      have hx0 := hF.valueCoord_ne_zero i
      show (U.adaptedTower.φ : EReal) ≤ addVal (derivationToFun D (F.valueCoord i) / F.valueCoord i)
      by_cases hd : derivationToFun D (F.valueCoord i) = 0
      · rw [hd, zero_div, ThickTowers.nu_zero_eq_top]; exact le_top
      · have h1 := hphiD _ hx hx0
        rw [ThickTowers.nu_eq_neg_log_norm hx0, ThickTowers.nu_eq_neg_log_norm hd] at h1
        rw [ThickTowers.nu_eq_neg_log_norm (div_ne_zero hd hx0), norm_div,
          Real.log_div (norm_ne_zero_iff.2 hd) (norm_ne_zero_iff.2 hx0)]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        exact EReal.coe_le_coe_iff.2 (by linarith)
    · have ht : F.residueCoord j ∈ algClosureInCompletion K := intermediateField_le_ka K (hF.residueCoord_mem j)
      have ht1 : ‖F.residueCoord j‖ = 1 := by
        have := hF.residueCoord_algIndep (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
        simpa using this
      have ht0 : F.residueCoord j ≠ 0 := by intro h; rw [h, norm_zero] at ht1; exact zero_ne_one ht1
      have h1 := hphiD _ ht ht0
      rw [ThickTowers.nu_eq_neg_log_norm ht0, ht1, Real.log_one, neg_zero, EReal.coe_zero, add_zero] at h1
      exact h1
  have hGbd : ∀ (hU1 : 1 ≤ U.denseCard) i, ((min (min U.adaptedTower.φ U.patternStep + finMin U.denseCard hU1 (U.zDataMargin zd))
      (M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal) : ℝ) : EReal) ≤ addVal (U.scaledGCoeff zd i) := by
    intro hU1' i
    refine le_nu_of_solved_system_finMin U.denseCard hU1' (U.scaledGCoeff zd) (fun i => derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) (U.denseData.logDerivativeOfMonomial zd)
      (fun i => derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
        ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)))
      (fun q => c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) (U.scaledHCoeff zd) (F.valuePow U.patternStep) U.adaptedTower.φ U.patternStep M (lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal)
      (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.denseData.baseDerivationOrder (U.zDataMargin zd) (fun i => by ring)
      (nu_xpow_of_mem_divisibleValueGroup hF hU.patternStep_mem_divisibleValueGroup) (fun i => ?_) (fun i q => hHnn i q) hnuζ
      (fun l => (I.c3L4 U.denseData hU.isStandard hn U.coeffValBound zd hU.isCBound hzd).2.2.2.2.1 l) hphiL0
      (fun i => le_nu_of_norm_xpow_neg_mul_le_one hF hNg (ft.subset_normLeOneIn (hstar' i)).2) hNs i
    have := hphiD _ (hζK i) (hζne i)
    rw [hnuζ i, ← EReal.coe_add] at this
    exact this
  exact ⟨cf, hzeta, hζsmall, hmgpos, hnuζ, hGmem, hHmem, hstar', hHR,
    fun i q => ⟨cf.residueHMatrix_mem_kap i q, residueInKappa_mem_residueCoordAlgClosure _⟩, hHd, hcomp, hnil, hGbd, fun i hG0 => cf.scaledGCoeff_monoUnit i (hGmem i) hG0,
    hell0, hellT, hNs⟩

theorem exists_errorDerivation (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) {zd : BlockData Ω U.denseCard} {c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)}
    (hadm : U.denseData.IsAdmissibleChart U.coeffValBound U.coeffValBound zd c) :
    ∃ θerr ∈ c.logDerivations, (∀ s ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks,
        F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) * derivationToFun θerr s = derivationToFun D s - U.denseData.sharpDerivationFn zd U.coeffValBound s) ∧
      ∀ q, derivationToFun θerr (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) = 0 := by
  classical
  have hF := I.standing.2
  have hn := hU.denseCard_pos
  have hle := topField_le_snoc_topField (F := F) U.adaptedTower.tower U.denseBlock
  obtain ⟨θ, hθ, hθv⟩ := ((I.c3L6 U.denseData hU.isStandard hn U.coeffValBound zd) hU.isCBound).2.2 U.coeffValBound c (Or.inr rfl) hadm
  obtain ⟨-, h2, h3⟩ := I.c3L3 U.denseData hU.isStandard hn U.coeffValBound U.coeffValBound zd c hU.isCBound (Or.inr rfl) hadm
  have hzdv : U.denseData.IsValidDenseData zd := by
    have := ((TowerChart.isChart_snoc_iff c).1 hadm.isChart).2.1
    rwa [hadm.lastBlockData_eq] at this
  have h4 := (I.c3L4 U.denseData hU.isStandard hn U.coeffValBound zd hU.isCBound hzdv).1
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hadm.isChart).1
  have hρmin : U.denseData.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
    rw [hl]; exact (hzdv l).2.1
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hU.isStandard.flatChart_isChart.isBlockData p.1 p.2).2.1
  have hag : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := sub_mem (sub_mem hρmin hU.isCBound.1) hσg
  refine ⟨θ, hθ, fun s hs => ?_, fun q => ?_⟩
  · have hsK : s ∈ algClosureInCompletion K := (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT U.adaptedTower.tower.numBlocks U.adaptedTower.tower.numBlocks le_rfl).2 hs
    have hsLz := hle hs
    have hv := hθv ⟨s, hsLz⟩
    have hZ : ∀ e, derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) s = derivationToFun (U.denseData.basisDerivation e) s := fun e => by
      rw [(h2 e).1 ⟨s, hs⟩, derivationToFun_apply_of_mem _ hs]
    have hD4 := h4 ⟨s, hsK⟩
    have hdz : ∀ l, U.denseData.partialDenseFn l s = 0 := fun l => (h3 l).1 ⟨s, hs⟩
    have e1 : ∑ e : U.denseData.FlatCoordIndex, U.denseData.coeff e * derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) s = derivationToFun D s := by
      have : U.denseData.derivationFn s = ∑ e : U.denseData.FlatCoordIndex, U.denseData.coeff e * derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) s +
          ∑ l : Fin U.denseData.trdeg, U.denseData.derivationFn (U.denseData.denseCoordinate zd l) * (F.valuePow (zd.radius l) * U.denseData.partialDenseFn l s) := hD4
      simp only [hdz, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have e2 : U.denseData.sharpDerivationDenseFn zd U.coeffValBound s = U.denseData.sharpDerivationFn zd U.coeffValBound s := by
      unfold DenseBlockData.sharpDerivationDenseFn DenseBlockData.sharpDerivationFn
      simp only [hZ]
    rw [derivationToFun_apply_of_mem _ hsLz]
    rw [show ((θ ⟨s, hsLz⟩ : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) : Ω) =
      F.valuePow (-(U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c)) *
        (∑ e : U.denseData.FlatCoordIndex, U.denseData.coeff e * derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) s - U.denseData.sharpDerivationDenseFn zd U.coeffValBound s) from hv]
    rw [e1, e2, ← mul_assoc, NormalModule.xpow_mul_xpow_neg hF hag, one_mul]
  · have hz : U.denseData.denseCoordinate zd q = c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) := by
      rw [c.u_lastIdx q, hadm.lastBlockData_eq]; rfl
    have hm : c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
      Derivations.coord_mem_L_top I.standing hU.isC4Tower.2.2.2.2.2.1 hadm.isChart (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock q)))
    have hv := hθv ⟨_, hm⟩
    have hZ : ∀ e, derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) = 0 := fun e => by
      rw [← hz]; exact (h2 e).2.1 q
    rw [derivationToFun_apply_of_mem _ hm]
    rw [show ((θ ⟨_, hm⟩ : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) : Ω) =
      F.valuePow (-(U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c)) *
        (∑ e : U.denseData.FlatCoordIndex, U.denseData.coeff e * derivationToFun (U.denseData.basisDerivationKillingDenseCoords zd e) (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) -
          U.denseData.sharpDerivationDenseFn zd U.coeffValBound (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q))) from hv]
    unfold DenseBlockData.sharpDerivationDenseFn
    simp only [hZ, mul_zero, Finset.sum_const_zero, sub_zero]

end BoundedCaseChoices

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {U : BoundedCaseChoices K F D}

theorem topLevelRequirements_subset_integers (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) : (↑U.topLevelRequirements : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
  classical
  have hF := I.standing.2
  have hKK : ∀ a ∈ K, a ∈ algClosureInCompletion K := fun a ha => intermediateField_le_ka K ha
  have hDf : ∀ a, U.denseData.derivationFn a ∈ algClosureInCompletion K := fun a => derivationToFun_mem D a
  have hdz : ∀ q a, U.denseData.partialDenseFn q a ∈ algClosureInCompletion K := fun q a => derivationToFun_mem _ a
  have hfA : ∀ x, U.denseData.allCoeffs x ∈ algClosureInCompletion K := by
    rintro (e | l)
    · rcases e with i | j | p
      · exact div_mem (hDf _) (hF.valuePow_mem _ (hU.isStandard.flatChart_isChart.isBaseChart.exponent_mem i))
      · exact hDf _
      · exact hDf _
    · exact hDf _
  have hFF : ∀ h ∈ U.denseData.coeffDerivativeSet, h ∈ algClosureInCompletion K := by
    rintro h ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    · exact hfA x
    · exact hdz _ _
    · exact hdz _ _
  intro y hy
  simp only [topLevelRequirements, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, Finset.coe_univ, Set.mem_univ, true_and] at hy
  rcases hy with ⟨h, hh, rfl⟩ | ⟨i, rfl⟩
  · have hh' := (U.mem_coeffDerivativeSet_finset_iff).1 hh
    have hCg := hU.isCBound.1
    refine ⟨mul_mem (hF.valuePow_mem _ hCg) (hFF h hh'), ?_⟩
    have hnu := hU.isCBound.2.2 h hh'
    have hn := coe_le_nu_iff_norm_le.1 hnu
    rw [norm_mul, norm_xpow_eq_exp hF hCg]
    calc Real.exp (-U.coeffValBound) * ‖h‖ ≤ Real.exp (-U.coeffValBound) * Real.exp (-(-U.coeffValBound)) :=
          mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  · have hx : F.valueCoord i ∈ algClosureInCompletion K := hKK _ (hF.valueCoord_mem i)
    refine ⟨div_mem (hDf _) hx, ?_⟩
    have e : U.denseData.frameLogDerivative i = frameCoeffs F D (.inl i) := rfl
    rw [e]
    rcases hU.isNormalised with hk | ⟨hle, -⟩
    · rw [hk]; simp
    · exact hle _

noncomputable def denseCaseOfParts (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (cs : ExponentCase) (gamOf : ℝ → ℝ)
    (TC : BlockData Ω U.denseCard → TowerChart F U.adaptedTower.tower → ℝ → Prop) (gam : ℝ → BlockData Ω U.denseCard → ℝ → ℝ)
    (thick : ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ TC zd c0 γT)
    (gam_mem : ∀ M zd c0 γT, TC zd c0 γT → gam M zd γT ∈ divisibleValueGroup K)
    (caseLemma : ∀ M ∈ divisibleValueGroup K, U.caseThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) (γT : ℝ), c.IsTowerChart → c.lastBlockData = zd →
      (U.caseRules cs gamOf zd γT).Meets c.restrict → TC zd c.restrict γT →
      (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks →
      gam M zd γT ∈ c.lattice ∧
        ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
            ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks),
          (∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
            (θ h : Ω) = F.valuePow (-(gam M zd γT)) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ) :
    DenseCase K F D U.adaptedTower.tower U.denseBlock where
  rhoPattern := U.rhoPattern
  patternShift := U.denseCard * |U.patternStep|
  thickThreshold := U.thickThreshold
  caseThreshold := U.caseThreshold
  topRequirements := U.topLevelRequirements
  requirements := U.caseRules cs gamOf
  thickConclusion := TC
  finalGamma := gam
  rhoPattern_mem_divisibleValueGroup := fun M hM i => U.rhoPattern_mem_divisibleValueGroup hM hU.patternStep_mem_divisibleValueGroup i
  sub_patternShift_le_rhoPattern := fun M i => U.rhoPattern_ge M i
  topRequirements_subset_ol := topLevelRequirements_subset_integers I hU
  requirements_isAdmissible := fun zd γ => U.caseRules_isAdmissible cs gamOf zd γ
  requirements_gammaOnlyAtLevelZero := fun zd => U.gammaOnlyAtLevelZero_caseRules cs gamOf zd
  exists_chart_thickConclusion := thick
  finalGamma_mem_divisibleValueGroup := gam_mem
  isChart_snocWith := fun M hM zd hzd hpat c0 γT hc0 hown => isChart_snocWith_of_meets_caseRules I hU cs gamOf hM hzd hpat hc0 γT hown
  finalGamma_mem_lat_and_good := caseLemma

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
