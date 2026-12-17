import Foliation.AllRanks.Local.LieAlgebroid.UnitChartsForNormalizedDerivation
import Foliation.AllRanks.Local.LieAlgebroid.CentredUnitCharts
import Foliation.AllRanks.Local.LieAlgebroid.NormalModules
import Foliation.AllRanks.Local.Splitting.UnconditionalSplittingStatements
import Foliation.AllRanks.Local.Splitting.StarConditionCriterion
import Foliation.AllRanks.Local.Splitting.AdjointBracketMatrix
import Foliation.AllRanks.Local.Splitting.ScaledCompanionBasis
import Foliation.AllRanks.Local.TerminalCase.AnchorPreservesResidueField
import Foliation.CodimOne.CurvesInputs.CyclicVectorChoices
import Foliation.Curves.Local.BoundedCase.GoodChartOfNormalisation
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting Statement.RationalCharts
open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem cyclicSlope_eq_newtonSlopeOfCoeffs {n : ℕ} (α : Fin n → Ω) : cyclicSlope α = newtonSlopeOfCoeffs α := by
  unfold cyclicSlope newtonSlopeOfCoeffs newtonSlope
  refine iInf_congr fun j => ?_
  have hpos : (0 : ℝ) < (n : ℝ) - (j : ℕ) := sub_pos.2 (by exact_mod_cast j.2)
  split_ifs with h
  · beta_reduce
    rw [h, Curves.Local.ThickTowers.nu_zero_eq_top, EReal.top_div_of_pos_ne_top (by exact_mod_cast hpos) (EReal.coe_ne_top _)]
  · beta_reduce
    rw [Curves.Local.ThickTowers.nu_eq_neg_log_norm h, ← EReal.coe_div]; rfl

theorem nu_eq_addValReal_of_ne_zero {a : Ω} (ha : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := Curves.Local.ThickTowers.nu_eq_neg_log_norm ha

theorem cyclicSlopesExceedPhi_smul [CharZero k] (hStd : IsStandardFramedSetup K F) (A : AlgebroidData k Ω) (hA : A.IsLieRinehart) (N : AlgebroidModule A) (g : Fin A.ρ → Ω)
    {φ c1 : ℝ} (hφ : A.anchorOrder g = φ) (h1 : φ < c1) (h2 : (c1 : EReal) ≤ A.horizontalOrder F g) (hne : A.anchor g ≠ 0)
    (hab : CyclicSlopesExceedPhi A N g) (hq : 0 < N.rank) {c : Ω} (hc : c ≠ 0) (v α : Fin N.rank → Ω)
    (hcyc : IsCyclicVectorData (A.anchor (c • g)) (N.connMatrixAt (c • g)) v α) : ((addValReal c + φ : ℝ) : EReal) < cyclicSlope α := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hI := denseCaseInputs_holds K F hStd
  have hone : ∀ X : Fin A.ρ → Ω, Statement.entrywiseDeriv (A.anchor X) (1 : Matrix (Fin N.rank) (Fin N.rank) Ω) + 1 * N.connMatrixAt X = N.connMatrixAt X * 1 := by
    intro X
    ext i j
    simp only [Matrix.add_apply, Statement.entrywiseDeriv, Matrix.one_mul, Matrix.mul_one, Matrix.one_apply]
    split_ifs <;> simp
  have hli : LinearIndependent Ω (1 : Matrix (Fin N.rank) (Fin N.rank) Ω) := Matrix.linearIndependent_rows_of_isUnit isUnit_one
  have hφ' : A.anchorOrder (c • g) = ((addValReal c + φ : ℝ) : EReal) := by
    unfold AlgebroidData.anchorOrder at hφ ⊢
    rw [Splitting.hat_smul, derivationOrder_smul _ hc, hφ, nu_eq_addValReal_of_ne_zero hc, EReal.coe_add]
  obtain ⟨v0, α0, h0⟩ := exists_cyclicVectorData (A.anchor g) hne (N.connMatrixAt g)
  have hs := hab N.rank 1 (N.connMatrixAt g) hq hli (hone g) v0 α0 h0
  rw [hφ] at hs
  obtain ⟨c2, hc2, hc3⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  obtain ⟨s0, hs0, hs1, hs2⟩ := exists_divisibleValueGroup_btwn hStd.2 hI.c1D1.2.2.1 (lt_min h1 (EReal.coe_lt_coe_iff.1 hc2))
  obtain ⟨hP, -, -, -, hM⟩ := scaledCompanionBasisIsBasis_properties K F hStd _ _ _ v0 α0 s0 h0 hs0
  have hM' := hM ((EReal.coe_le_coe_iff.2 (hs2.le.trans (min_le_right _ _))).trans hc3.le)
    ((EReal.coe_le_coe_iff.2 (hs2.le.trans (min_le_left _ _))).trans (h2.trans (min_le_left _ _)))
  have hstar : HasConnMatrixAboveAnchorOrder N (c • g) := by
    refine ⟨_, hP, fun i j => ?_⟩
    have e : Statement.gaugeTransform (A.anchor (c • g)) (N.connMatrixAt (c • g)) (scaledCompanionBasis F (A.anchor g) (N.connMatrixAt g) v0 s0) =
        c • Statement.gaugeTransform (A.anchor g) (N.connMatrixAt g) (scaledCompanionBasis F (A.anchor g) (N.connMatrixAt g) v0 s0) := by
      rw [Splitting.hat_smul, connMatrixAt_smul]
      unfold Statement.gaugeTransform
      rw [← Matrix.smul_mul, smul_add, Matrix.mul_smul]; rfl
    rw [e, hφ', Matrix.smul_apply, smul_eq_mul, Curves.Local.ThickTowers.nu_mul', nu_eq_addValReal_of_ne_zero hc, EReal.coe_add]
    exact EReal.add_lt_add_left_coe (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hs1) (hM' i j)) _
  have hhor : A.anchorOrder (c • g) < A.horizontalOrder F (c • g) := by
    rw [hφ']
    refine lt_of_lt_of_le (b := ((addValReal c + c1 : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 (by linarith)) (le_min ?_ ?_)
    · refine le_derivationOrderOn_of_norm_le_exp_neg_mul (by simp) fun a => ?_
      have := norm_le_exp_neg_mul_of_le_derivationOrderOn (f := fun a : frameFieldAlgClosure F => A.anchor g a) (by simp) (h2.trans (min_le_left _ _)) a
      rw [Splitting.hat_smul, Derivation.smul_apply, smul_eq_mul, norm_mul, Curves.Local.ThickTowers.norm_eq_exp_addValReal hc, neg_add, Real.exp_add,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    · refine le_iInf fun i => ?_
      have e : A.boundaryCoeffApply (c • g) i = c * A.boundaryCoeffApply g i := by
        simp only [AlgebroidData.boundaryCoeffApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [e, Curves.Local.ThickTowers.nu_mul', nu_eq_addValReal_of_ne_zero hc, EReal.coe_add]
      exact add_le_add le_rfl ((h2.trans (min_le_right _ _)).trans (iInf_le _ i))
  rw [← hφ']
  exact anchorOrder_lt_cyclicSlope_of_stable K F hStd A hA N (c • g) hhor hstar N.rank 1 _ hq hli (hone _) v α hcyc

theorem exists_cycData_of_cyclic_covector (S : DenseBlockData F) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations)
    (hbij : Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)))
    (om : Fin S.trdeg → DerivationDual k (algClosureInCompletion K) Ω) (hom : ∀ a, om a ∈ normalSubmodule K) (hli : LinearIndependent Ω om)
    (hsp : ∀ ω ∈ normalSubmodule K, ω ∈ Submodule.span Ω (Set.range om)) (B : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω)
    (hB : ∀ l, lieDeriv hext (om l) = ∑ p, B l p • om p) (hdz : LinearIndependent Ω S.relativeDifferentialDense) (ω : Module.Dual Ω S.relativeDerivations)
    (T : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) (α : Fin S.trdeg → Ω) (hT : IsUnit T.det)
    (h1 : ∀ i : Fin S.trdeg, (S.normalConnection hext)^[i] ω = ∑ l, T i l • S.relativeDifferentialDense l)
    (h2 : (S.normalConnection hext)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (S.normalConnection hext)^[q] ω) :
    ∃ v, IsCyclicVectorData S.extendedDerivation B v α := by
  classical
  let Ψ : (Fin S.trdeg → Ω) →ₗ[Ω] Module.Dual Ω S.relativeDerivations :=
    (LinearMap.lcomp Ω Ω S.relativeDerivations.subtype).comp (Fintype.linearCombination Ω om)
  have hΨ : ∀ x, Ψ x = S.restrictToRelative (∑ p, x p • om p) := fun x => by
    simp only [Ψ, LinearMap.comp_apply, Fintype.linearCombination_apply]; rfl
  have hmem : ∀ x : Fin S.trdeg → Ω, ∑ p, x p • om p ∈ normalSubmodule K := fun x =>
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hom p)
  have hinj : Function.Injective Ψ := by
    intro x y hxy
    rw [hΨ, hΨ] at hxy
    have := congrArg Subtype.val (hbij.1 (a₁ := ⟨_, hmem x⟩) (a₂ := ⟨_, hmem y⟩) hxy)
    exact (linearIndependent_iff_injective_fintypeLinearCombination.1 hli) (by simpa [Fintype.linearCombination_apply] using this)
  obtain ⟨w, hw⟩ := hbij.2 ω
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hsp w w.2)
  have hv' : Ψ v = ω := by rw [hΨ, hv]; exact hw
  have hstep : ∀ x, S.normalConnection hext (Ψ x) = Ψ (nablaVec S.extendedDerivation B x) := by
    intro x
    rw [hΨ, hΨ]
    unfold DenseBlockData.normalConnection
    rw [liftToNormal_restrictToRelative S hc _ (hmem x), lieDeriv_coordinates om hext B hB]
    rfl
  have hit : ∀ i : ℕ, Ψ ((nablaVec S.extendedDerivation B)^[i] v) = (S.normalConnection hext)^[i] ω := by
    intro i
    induction i with
    | zero => exact hv'
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hstep]
  refine ⟨v, LinearIndependent.of_comp Ψ ?_, hinj ?_⟩
  · have e : (Ψ ∘ fun i : Fin S.trdeg => (nablaVec S.extendedDerivation B)^[(i : ℕ)] v) =
        (Fintype.linearCombination Ω S.relativeDifferentialDense) ∘ fun i => T i := funext fun i => by
      simp only [Function.comp_apply, hit, h1, Fintype.linearCombination_apply]
    rw [e]
    exact (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det T).2 hT)).map' _
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hdz))
  · rw [hit, h2, map_neg, map_sum]
    simp only [map_smul, hit]

theorem hasUnitCharts_of_scaled_derivation (hStd : IsStandardFramedSetup K F) {D1 : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {δ : Derivation k Ω Ω} {a : Ω} (ha : a ∈ K)
    (ha0 : a ≠ 0) (hδ : ∀ h ∈ algClosureInCompletion K, δ h = a * derivationToFun D1 h) {φ e : ℝ} {s : EReal} (hs : ((φ + e : ℝ) : EReal) ≤ s)
    {T : BlockTower Ω} (hT : T.IsBlockTower F) (htop : T.stageField F T.numBlocks = algClosureInCompletion K) (h : HasUnitChartsInSlopeWindow F D1 (φ - addValReal a) e T) :
    HasUnitCharts K F T δ φ s := by
  classical
  intro Q hQ hg
  have hI := denseCaseInputs_holds K F hStd
  have hF := hStd.2
  have haK : a ∈ algClosureInCompletion K := intermediateField_le_ka K ha
  have hγa : addValReal a ∈ divisibleValueGroup K := hI.c1D1.1 _ ha0
  let Q' : ℝ → RequirementRules T := fun γ => (Q (γ + addValReal a)).union (monomialUnitRule (F := F) T a)
  have hQ' : ∀ γ, (Q' γ).IsAdmissible F := fun γ => RequirementRules.union_isAdmissible (hQ _) (monomialUnitRule_isAdmissible hF htop haK ha0 hγa)
  have hg' : GammaOnlyAtLevelZero Q' := by
    intro γ γ' j hj
    have hq := hg (γ + addValReal a) (γ' + addValReal a) j hj
    simp only [Q', RequirementRules.union, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, true_and]
  obtain ⟨c, hc, γ, hγ, hγL, h1, h2, hmeet, θ, hθL, hθ, p, s', hs', hn⟩ := h Q' hQ' hg'
  obtain ⟨-, haL, hu, -, -⟩ := monomialUnitRule_meets hF ha0 (RequirementRules.meets_union_right hmeet)
  obtain ⟨hOL, ⟨hdom, -⟩, -⟩ := (hI.c1L7 T hT c hc).2 T.numBlocks le_rfl
  let u : T.stageField F T.numBlocks := ⟨F.valuePow (-addValReal a) * a, (hOL hu).1⟩
  have hun : ‖(u : Ω)‖ = 1 := by
    show ‖F.valuePow (-addValReal a) * a‖ = 1
    rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF (neg_mem hγa), Curves.Local.ThickTowers.norm_eq_exp_addValReal ha0, ← Real.exp_add]; simp
  have hval : ∀ h : T.stageField F T.numBlocks, ((u • θ) h : Ω) = F.valuePow (-(γ + addValReal a)) * δ h := by
    intro h
    rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hθ, hδ h (htop ▸ h.2), neg_add,
      hF.valuePow_add _ (neg_mem hγ) _ (neg_mem hγa)]
    show F.valuePow (-addValReal a) * a * _ = _
    ring
  have hL : u • θ ∈ c.logDerivations := sum_smul_mem_Lam c {()} (fun _ => u) (fun _ => θ) (fun _ _ => hu) (fun _ _ => hθL) |> fun h => by simpa using h
  have hw : F.valuePow (-(γ + addValReal a)) * δ (c.normalizedCoord p) = ((u • θ) s' : Ω) := by rw [hval, hs']
  have hwn : ‖((u • θ) s' : Ω)‖ = 1 := by
    rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, norm_mul, hun, hn, one_mul]
  have hwR : ((u • θ) s' : Ω) ∈ c.stageRing T.numBlocks := hL.1 s' (hs' ▸ TowerChart.u_mem_R_length c p)
  refine ⟨c, hc, γ + addValReal a, add_mem hγ hγa, add_mem hγL haL, RequirementRules.meets_union_left hmeet,
    EReal.coe_lt_coe_iff.2 (by linarith), lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by linarith)) hs, u • θ, hval, hL, p,
    hw ▸ hwR, ?_, hw ▸ hdom.2 _ hwR hwn⟩
  rw [hw]
  intro h0
  rw [h0, norm_zero] at hwn
  exact zero_ne_one hwn

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Splitting Statement.RationalCharts LieAlgebroid
open Curves.Local.NormalModule

set_option maxHeartbeats 1000000 in

theorem existsThickTowerWithUnitCharts : ExistsThickTowerWithUnitCharts.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok _ bd hbd hA _ _ g X hgK _ _ htt _ hanc hhor hab s hs1 _
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hStd := hok.isStandardFrame
  have hF := hStd.2
  have I := denseCaseInputs_holds D.residueField ch.frameOfResidueField hStd
  have J := localConstructionInputs_holds D.residueField ch.frameOfResidueField hStd
  set δ := bd.toAlgebroid.anchor g with hδdef
  have hDD : δ ∈ Curves.Local.Derivations.boundedDerivations k Ω := hanc.1
  have hdense : Dense ((algClosureInCompletion D.residueField : IntermediateField k Ω) : Set Ω) := hStd.1.2.2.dense_relAlgClosure
  have huniq : ∀ θ ∈ Curves.Local.Derivations.boundedDerivations k Ω, ∀ θ' ∈ Curves.Local.Derivations.boundedDerivations k Ω, (∀ a : algClosureInCompletion D.residueField, θ a = θ' a) → θ = θ' := fun θ h θ' h' he =>
    boundedDerivation_eq_of_eqOn_dense _ hdense ((mem_boundedDerivations_iff _).1 h) ((mem_boundedDerivations_iff _).1 h') he
  have hne : δ ≠ 0 := fun h => by
    have : bd.toAlgebroid.anchorOrder g = ⊤ := by
      show derivationOrder δ = ⊤
      rw [h]; exact le_antisymm le_top (le_iInf₂ fun x hx => by simp [addVal, hx])
    rw [this] at hhor
    exact not_top_lt hhor
  obtain ⟨φ, hφ⟩ := exists_phi_eq_coe hDD hne
  have hφX : bd.toAlgebroid.anchorOrder g = φ := hφ
  rw [hφX] at hhor hs1 ⊢
  obtain ⟨c1, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hhor
  obtain ⟨s1, hs2, hs3⟩ := EReal.lt_iff_exists_real_btwn.1 hs1
  have hc1' : φ < c1 := EReal.coe_lt_coe_iff.1 hc1
  have hs2' : φ < s1 := EReal.coe_lt_coe_iff.1 hs2
  choose Dj hext hLD using hbd.isFirstConnection
  let gK : Fin ρ → algClosureInCompletion D.residueField := fun j => ⟨g j, intermediateField_le_ka _ (hgK j)⟩
  let D0 : Derivation k (algClosureInCompletion D.residueField) (algClosureInCompletion D.residueField) := ∑ j, gK j • Dj j
  have hD0a : ∀ h, D0 h = ∑ j, gK j * Dj j h := fun h => by
    simp only [D0]
    suffices hh : ∀ t : Finset (Fin ρ), (∑ j ∈ t, gK j • Dj j) h = ∑ j ∈ t, gK j * Dj j h from hh _
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]; rfl
  have hδD0 : ∀ h : algClosureInCompletion D.residueField, δ h = (D0 h : Ω) := fun h => by
    rw [hD0a, hδdef, TerminalCase.hat_apply_eq_sum_anc']
    push_cast
    exact Finset.sum_congr rfl fun j _ => congrArg (g j * ·) (hext j h)
  have hstd0 : RestrictsToNonzeroDerivation D.residueField D0 := by
    refine ⟨fun a ha => hδD0 a ▸ TerminalCase.anchor_maps_KT hok.isValid.1.toIsValidWithoutGoodOrDensity htt hanc _ ha, ?_⟩
    by_contra h
    push Not at h
    refine hne (huniq _ hDD 0 (zero_mem _) fun a => derivation_eq_zero_on_algebraicClosure_of_killed_subfield δ D.residueField (fun x hx => ?_) a a.2)
    rw [hδD0 ⟨x, intermediateField_le_ka _ hx⟩, h _ hx]; rfl
  set a := maxFrameCoeff ch.frameOfResidueField D0 with hadef
  have haK : a ∈ D.residueField := maxFrameCoeff_mem hF hstd0
  have ha0 : a ≠ 0 := maxFrameCoeff_ne_zero
  have hvinv : addValReal a⁻¹ = -addValReal a := by simp [addValReal, norm_inv, Real.log_inv]
  set D1 := normalise ch.frameOfResidueField D0 with hD1
  have hstd1 : RestrictsToNonzeroDerivation D.residueField D1 := restrictsToNonzeroDerivation_normalise hF hstd0
  have hN1 : IsNormalised ch.frameOfResidueField D1 := isNormalised_normalise hF hstd0
  have hD1v : ∀ h : algClosureInCompletion D.residueField, (D1 h : Ω) = a⁻¹ * δ h := fun h => by
    rw [← derivationToFun_apply_coe_intermediateField, derivationToFun_normalise hF hstd0, derivationToFun_apply_coe_intermediateField, hδD0, div_eq_inv_mul]
  have hscale : ∀ (c : ℝ) (h : Ω), ‖δ h‖ ≤ Real.exp (-c) * ‖h‖ → ‖a⁻¹ * δ h‖ ≤ Real.exp (-(c - addValReal a)) * ‖h‖ := by
    intro c h hb
    rw [norm_mul, norm_inv, Curves.Local.ThickTowers.norm_eq_exp_addValReal ha0, ← Real.exp_neg, neg_neg, show -(c - addValReal a) = addValReal a + -c by ring,
      Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
  have hbdd : Curves.Local.BoundedCase.IsBoundedDerivation D1 := lt_of_lt_of_le (EReal.bot_lt_coe (φ - addValReal a)) (le_derivationOrderOn_of_norm_le_exp_neg_mul (by simp) fun h => by
    rw [hD1v]; exact hscale φ h (coe_le_phi_iff_derivationOrderGeOn.1 hφ.ge h trivial))
  obtain ⟨hD1DD, hagree, -⟩ := I.continuousExtensionOfBounded hStd D1 hstd1 hbdd
  have hhat : Curves.Local.BoundedCase.continuousExtension D1 = a⁻¹ • δ := huniq _ hD1DD _ (Submodule.smul_mem _ _ hDD) fun h => by rw [hagree, hD1v]; rfl
  obtain ⟨A, hAd⟩ := exists_isAdapted_of_isBoundedDerivation hStd hstd1 hN1 hbdd I.continuousExtensionOfBounded I.phiBaseFieldEqInfFrameCoeffs (adaptedTowerExists _ _)
  have hAφ : A.φ = φ - addValReal a := by
    have : derivationOrder (a⁻¹ • δ) = (A.φ : EReal) := hhat ▸ A.hφ
    rw [derivationOrder_smul _ (inv_ne_zero ha0), hφ, nu_eq_addValReal_of_ne_zero (inv_ne_zero ha0), hvinv, ← EReal.coe_add] at this
    rw [← EReal.coe_eq_coe_iff.1 this]; ring
  have hL0 : ∀ h ∈ frameFieldAlgClosure ch.frameOfResidueField, ‖a⁻¹ * δ h‖ ≤ Real.exp (-(c1 - addValReal a)) * ‖h‖ := fun h hh =>
    hscale c1 h (norm_le_exp_neg_mul_of_le_derivationOrderOn (f := fun a : frameFieldAlgClosure ch.frameOfResidueField => δ a) (by simp) (hc2.le.trans (min_le_left _ _)) ⟨h, hh⟩)
  have hlt : (A.φ : EReal) < derivationOrderOn (frameFieldAlgClosure ch.frameOfResidueField) (fun h => Curves.Local.BoundedCase.continuousExtension D1 h) :=
    lt_of_lt_of_le (b := ((c1 - addValReal a : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 (by rw [hAφ]; linarith))
      (le_derivationOrderOn_of_norm_le_exp_neg_mul (by simp) fun h => by rw [hhat]; exact hL0 h h.2)
  have hback : ∀ h ∈ algClosureInCompletion D.residueField, δ h = a * derivationToFun D1 h := fun h hh => by
    rw [derivationToFun_apply_coe_intermediateField D1 ⟨h, hh⟩, hD1v, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have hse : ((φ + (s1 - φ) : ℝ) : EReal) ≤ s := by rw [add_sub_cancel]; exact hs3.le
  have he : 0 < s1 - φ := by linarith
  obtain ⟨m, z, hzK, hzO, hzi, hzs⟩ := integralTranscendenceBasisExists _ _ hStd A.tower A.isMaxThick A.elem_mem
  obtain ⟨Rf, hRf⟩ := J.holds_MaxThickChartExists hStd A.tower A.isMaxThick
  let S : DenseBlockData ch.frameOfResidueField := ⟨D1, A.tower, m, z, Rf⟩
  have hS : S.IsStandard := ⟨hStd, hstd1.apply_mem, hstd1.exists_apply_ne_zero, A.isMaxThick, A.elem_mem, hzK, hzi, hzs, hRf⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have htop : A.tower.stageField ch.frameOfResidueField A.tower.numBlocks = algClosureInCompletion D.residueField := topFieldEqOfNoDenseBlock _ _ S hS hm
    refine ⟨A.tower, 0, Fin.elim0, A.tower, ⟨A.isMaxThick, A.elem_mem, fun l => l.elim0, fun _ => rfl,
      fun h => absurd h (lt_irrefl 0), A.isMaxThick.1, htop⟩, ?_⟩
    exact hasUnitCharts_of_scaled_derivation hStd haK ha0 hback hse A.isMaxThick.1 htop (hAφ ▸ hasUnitChartsInSlopeWindow_of_tower_top_eq hStd hstd1 hbdd A hAd htop hlt he)
  have hDB : S.IsDerivationBounded := hbdd
  have hx : ExtendsDerivation S.derivation S.extendedDerivation := extendsDerivation_of_isDerivationBounded S hS I.c1L15 I.c1Basic hDB
  obtain ⟨-, -, ⟨hdz, -⟩, -, ω, T, α, hcyc⟩ := J.holds_CyclicVectorCompanionData S hS hDB hx
  obtain ⟨-, hrank, hbij, -⟩ := S.normalSubmodule_finrank_eq_and_restrictToRelative_bijective_of_partialDenseExists I.c1L15 I.c1Basic (S.partialDenseExists_of_isStandard hS I.c1Basic) hS hDB
  obtain ⟨hom, hli, hsp⟩ := hok.isFirstNormalBasis
  have hmc : m = ch.firstNormalRank := by
    have h1 : Submodule.span Ω (Set.range ch.firstNormalBasis) = normalSubmodule D.residueField :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hom i)) hsp
    have h2 := finrank_span_eq_card hli
    rw [h1, Fintype.card_fin] at h2
    exact hrank.symm.trans h2
  subst hmc
  have hSD : S.extendedDerivation = bd.toAlgebroid.anchor (a⁻¹ • g) := by
    rw [dhat_eq_continuousExtension_of_bounded I S hS hstd1 hbdd, Splitting.hat_smul]; exact hhat
  have hB : ∀ l, lieDeriv hx (ch.firstNormalBasis l) = ∑ p, bd.firstNormalModule.connMatrixAt (a⁻¹ • g) l p • ch.firstNormalBasis p := by
    intro l
    let aK : algClosureInCompletion D.residueField := ⟨a⁻¹, inv_mem (intermediateField_le_ka _ haK)⟩
    rw [lieDeriv_linear_combination hx (fun j => aK * gK j) Dj bd.anchor hext hSD
      (fun h => Subtype.ext (by
        rw [show S.derivation h = D1 h from rfl, hD1v, hδD0, hD0a]
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm))
      hA.basisAnchor_mem _ (hom l)]
    simp only [hLD, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨v, hv⟩ := exists_cycData_of_cyclic_covector S hx (S.derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz I.c1L15 I.c1Basic hS).2 hbij ch.firstNormalBasis hom hli hsp _ hB hdz ω T α hcyc.2.1
    hcyc.2.2.2.1 hcyc.2.2.2.2.2.1
  rw [hSD] at hv
  have hsα := cyclicSlopesExceedPhi_smul hStd bd.toAlgebroid hA bd.firstNormalModule g hφX hc1' hc2.le hne hab hm (inv_ne_zero ha0) v α hv
  rw [cyclicSlope_eq_newtonSlopeOfCoeffs, hvinv] at hsα
  obtain ⟨c3, hc3, hc4⟩ := EReal.lt_iff_exists_real_btwn.1 hsα
  have hc3' : A.φ < c3 := by rw [hAφ]; linarith [EReal.coe_lt_coe_iff.1 hc3]
  obtain ⟨s0, hs0, hs01, hs02⟩ := exists_divisibleValueGroup_btwn hF I.c1D1.2.2.1
    (lt_min hc3' (show A.φ < c1 - addValReal a by rw [hAφ]; linarith))
  obtain ⟨znew, C, Cev, Sf, ρ7, hU⟩ := CodimOne.CurvesInputs.exists_setup_ok_of_isCyclic _ _ hStd D1 hstd1 hN1 hbdd A hAd _ z Rf hm hzO hS hx ω T α hcyc
    s0 hs0 ((EReal.coe_le_coe_iff.2 (hs02.le.trans (min_le_left _ _))).trans hc4.le)
  have hs0L : (s0 : EReal) ≤ phiBaseField ch.frameOfResidueField D1 := by
    refine le_trans (EReal.coe_le_coe_iff.2 (hs02.le.trans (min_le_right _ _))) (le_iInf ?_)
    have hKL : ∀ x ∈ frameFieldAlgClosure ch.frameOfResidueField, derivationToFun D1 x = a⁻¹ * δ x := fun x hx => by
      rw [derivationToFun_apply_coe_intermediateField D1 ⟨x, I.c1Basic.2.2.1 hx⟩, hD1v]
    rintro (i | j)
    · have hx : ch.frameOfResidueField.valueCoord i ∈ frameFieldAlgClosure ch.frameOfResidueField := Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩))
      rw [coe_le_nu_iff_norm_le]
      show ‖derivationToFun D1 (ch.frameOfResidueField.valueCoord i) / ch.frameOfResidueField.valueCoord i‖ ≤ _
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hF.valueCoord_ne_zero i)), hKL _ hx]
      exact hL0 _ hx
    · have ht : ch.frameOfResidueField.residueCoord j ∈ frameFieldAlgClosure ch.frameOfResidueField := Curves.Local.Derivations.le_relAlgClosure _ (t_mem_frameField j)
      rw [coe_le_nu_iff_norm_le]
      show ‖derivationToFun D1 (ch.frameOfResidueField.residueCoord j)‖ ≤ _
      rw [hKL _ ht]
      exact (hL0 _ ht).trans (mul_le_of_le_one_right (Real.exp_pos _).le (hF.norm_residueCoord_le_one j))
  refine ⟨A.tower, _, znew, A.tower.snoc znew, hU.isC4Tower, ?_⟩
  exact hasUnitCharts_of_scaled_derivation hStd haK ha0 hback hse hU.isC4Tower.2.2.2.2.2.1 hU.isC4Tower.2.2.2.2.2.2
    (hAφ ▸ hasUnitChartsInSlopeWindow_snoc_of_setup hStd _ hU hs01 hs0L hlt he)

end Foliation.AllRanks.Local.LieAlgebroid
