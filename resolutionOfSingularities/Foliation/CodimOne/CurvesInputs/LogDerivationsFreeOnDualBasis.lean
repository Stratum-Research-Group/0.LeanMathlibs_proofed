import Foliation.CodimOne.CurvesInputs.LiftDerivationsKillingOmega
import Foliation.CodimOne.CurvesInputs.LiftedDerivationsAndOmegaPartials
import Foliation.Curves.LocalToGlobal.HenselizationInMinimality
import Foliation.CodimOne.CurvesInputs.DimensionFormulaAtResiduePrime
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.Curves.LocalToGlobal.KummerCoverCoordinates
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.LiftAndMonomialDerivations
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.CodimOne.CurvesInputs.DerivationsOfLiftedField
import Foliation.CodimOne.CurvesInputs.EvaluationOnSharpRing
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.ResidueFieldTranscendenceDegree
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LiftedResidueAlgebra
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale

set_option linter.style.haveILetI false

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.LocalToGlobal.StrictHenselianSetting Curves.LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

noncomputable def chartRingCoordinates (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E
  | .inl (.inl i) => S.chartMonomialCoord c i
  | .inl (.inr (.inl j)) => S.residueEvalInv (S.frame.residueCoord j)
  | .inl (.inr (.inr p)) => S.residueEvalInv (c.normalizedCoord p)
  | .inr i => S.scaledParam M i

theorem chartRingCoordinates_inl (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (e0 : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) :
    chartRingCoordinates S c M (.inl e0) = S.residueEvalInv (c.coord e0) := by
  rcases e0 with i | j | p <;> rfl

def IsBoundaryCoordinate (S : StrictHenselianSetting k Ω E) : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Prop
  | .inl (.inl _) => True
  | .inr i => (i : ℕ) < S.numRoots
  | _ => False

theorem coord_mem_chartRing {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (e0 : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) :
    c.coord e0 ∈ c.stageRing S.extendedTower.numBlocks := by
  rcases e0 with i | j | p
  · exact chart_R_mono c (Nat.zero_le _) (Curves.Local.Derivations.subset_henselizationIn' _ (Or.inr ⟨i, rfl⟩))
  · exact chart_R_mono c (Nat.zero_le _)
      (show S.frame.residueCoord j ∈ c.toBaseChart.baseRing from Curves.Local.Derivations.subset_henselizationIn' _ (Or.inl (frameParam_mem_kap hc j)))
  · exact chart_u_mem_topRing c p

theorem coord_mem_Ka (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (e0 : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) : c.coord e0 ∈ algClosureInCompletion S.residueField :=
  (chartRing_top_subset_Ka_norm_le_one_of_isStdRg hS h7 hc (coord_mem_chartRing hc e0)).1

theorem chartRingCoordinates_mem_R (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (e : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim) : chartRingCoordinates S c M e ∈ S.chartScaledHenselization c M := by
  rcases e with e0 | i
  · rw [chartRingCoordinates_inl]; exact up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS h7 hc h1 le_rfl (coord_mem_chartRing hc e0) M
  · exact omega_mem_R c M i

theorem derivation_finset_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k E E) (a : E) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem derivation_eq_zero_of_kills_chartRingCoordinates (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (W : Derivation k E E) (hW : ∀ e, W (chartRingCoordinates S c M e) = 0) : W = 0 := by
  haveI : CharZero k := hS.charZero
  have hI := algebraicIndependent_omega_up_chartCoordinates_of_isStdRg hS hL1 h7 hReg hc hM
  have hT := trdeg_E_le_e_add_card_Idx_of_coefficientFieldLifts_of_isStdRg hS h1
  have hB : IsTranscendenceBasis k (Sum.elim (S.scaledParam M) (fun e => S.residueEvalInv (c.coord e))) := by
    refine hI.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    have hcard : Fintype.card (Fin S.dim ⊕ (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index)) = S.dim + Fintype.card S.CoordIndex := by
      rw [Fintype.card_sum, Fintype.card_fin]
    rw [Cardinal.mk_fintype, hcard, Cardinal.lift_natCast]
    exact (Cardinal.lift_le.2 hT).trans_eq (Cardinal.lift_natCast _)
  have halg := hB.isAlgebraic_field
  ext x
  rw [Derivation.zero_apply]
  refine DerivationExtension.derivation_eq_zero_of_isAlgebraic W (fun a ha => ?_) (halg.isAlgebraic x)
  refine derivation_eq_zero_on_adjoin W ?_ a ha
  rintro _ ⟨j, rfl⟩
  rcases j with i | e0
  · exact hW (.inr i)
  · have := hW (.inl e0); rw [chartRingCoordinates_inl] at this; exact this

theorem exists_dual_basis_chartLogDerivations (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (hL1 : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (h10 : ChartDerivationLatticeBasis S.residueField S.frame) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart)
    (M : Fin S.dim → ℝ) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    ∃ θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E,
      (∀ e, θ e ∈ S.chartLogDerivations c M) ∧
      (∀ e e', S.ActsAsDualCoordinate c M θ e e') ∧
      ∀ V ∈ S.chartLogDerivations c M, ∃ g : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E,
        (∀ e, g e ∈ S.chartScaledHenselization c M) ∧ V = ∑ e, g e • θ e := by
  classical
  haveI : CharZero k := hS.charZero
  have hT' := isTower_T'_of_isStdRg hS
  have h10c := h10 S.extendedTower hT' c hc
  have hbas : ∀ e0, c.IsBasisDerivation e0 (c.basisDerivation e0) := fun e0 => by
    have hex := (h10c.1 e0).exists
    rw [TowerChart.basisDerivation, dif_pos hex]
    exact hex.choose_spec
  have hLam : ∀ e0, c.basisDerivation e0 ∈ c.logDerivations := h10c.2.1

  have hex : ∀ e0 : Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index, ∃ D : Derivation k E E,
      IsLiftOfResidueMap S D (derivationToFun (c.basisDerivation e0)) ∧ ∀ i, D (S.scaledParam M i) = 0 := by
    intro e0
    obtain ⟨V0, hV0⟩ := exists_derivation_transport_of_eq (top_field_of_tower_eq_Ka_of_isStdRg hS).symm (c.basisDerivation e0)
    have hfn : derivationToFun V0 = derivationToFun (c.basisDerivation e0) := by
      funext a
      by_cases ha : a ∈ algClosureInCompletion S.residueField
      · rw [derivationToFun_apply_of_mem V0 ha, hV0]
      · have ha' : a ∉ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [top_field_of_tower_eq_Ka_of_isStdRg hS]; exact ha
        unfold derivationToFun; rw [dif_neg ha, dif_neg ha']
    obtain ⟨D, hD, hDω⟩ := exists_derivation_actsViaResidueEval_omega_eq_zero hS h1 hM V0
    exact ⟨D, fun h hh => by rw [← hfn]; exact hD h hh, hDω⟩
  choose θL hθL using hex
  have hder := dualDerivationsExist_of_coefficientFieldLifts S hS h1
  let θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E := fun
    | .inl e0 => θL e0
    | .inr i => if (i : ℕ) < S.numRoots then S.scaledParam M i • S.scaledParamDerivation M i else S.scaledParamDerivation M i

  obtain ⟨-, hROc, hRH⟩ := r_le_Oc_isHenselianLocalAt_of_isStdRg hS c hc hM
  have hRO : S.chartScaledHenselization c M ≤ S.strictHenselization := hROc.trans (oc_le_strictHensel_of_isStdRg hS)
  have derR : ∀ D : Derivation k E E, (∀ h ∈ S.chartRing c, D h ∈ S.chartScaledHenselization c M) → (∀ i, D (S.scaledParam M i) ∈ S.chartScaledHenselization c M) →
      ∀ h ∈ S.chartScaledHenselization c M, D h ∈ S.chartScaledHenselization c M := by
    intro D hRT hω
    refine Foliation.Curves.LocalToGlobal.derivation_mem_of_mem_henselizationIn hRH hRO D (S.chartScaledHenselization c M : Set E) (S.chartScaledHenselization c M).zero_mem (fun a ha b hb => (S.chartScaledHenselization c M).add_mem ha hb)
      (fun r hr j hj => (S.chartScaledHenselization c M).mul_mem hr hj) ?_
    rintro x (hx | ⟨i, rfl⟩)
    · exact hRT x hx
    · exact hω i
  have hdOmF : ∀ i, ∀ h ∈ S.liftFieldAlgClosure, S.scaledParamDerivation M i h = 0 := fun i h hh => apply_eq_zero_of_mem_liftFieldAlgClosure_of_actsViaResidueEval_zero hS h1 (scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega_of_dualDerivationsExist hder hM i).1 hh
  have hdOmR : ∀ i, ∀ h ∈ S.chartScaledHenselization c M, S.scaledParamDerivation M i h ∈ S.chartScaledHenselization c M := by
    intro i
    refine derR _ (fun h hh => by rw [hdOmF i h hh.1]; exact (S.chartScaledHenselization c M).zero_mem) fun j => ?_
    rw [(scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega_of_dualDerivationsExist hder hM i).2 j]; split_ifs
    · exact (S.chartScaledHenselization c M).one_mem
    · exact (S.chartScaledHenselization c M).zero_mem

  have hval : ∀ e e', θ e (chartRingCoordinates S c M e') = if e = e' then (if IsBoundaryCoordinate S e then chartRingCoordinates S c M e else 1) else 0 := by
    intro e e'
    rcases e with e0 | i <;> rcases e' with e0' | j
    · have hK := coord_mem_Ka hS h7 hc e0'
      have hL : c.coord e0' ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [top_field_of_tower_eq_Ka_of_isStdRg hS]; exact hK
      rw [chartRingCoordinates_inl]
      show θL e0 (S.residueEvalInv (c.coord e0')) = _
      rw [apply_up_eq_up_derivationToFun_of_isLiftOfResidueMap hS h7 hc h1 (hθL e0).1 hK, derivationToFun_apply_of_mem _ hL, hbas e0 e0' ⟨_, hL⟩ rfl]
      by_cases hee : e0 = e0'
      · subst hee
        rw [if_pos rfl, if_pos rfl]
        rcases e0 with i | j | p
        · simp [IsBoundaryCoordinate, chartRingCoordinates]; rfl
        · simp [IsBoundaryCoordinate, chartRingCoordinates, up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]
        · simp [IsBoundaryCoordinate, chartRingCoordinates, up_one_of_coefficientFieldLifts_of_isStdRg h1 hS]
      · rw [if_neg hee, if_neg (fun h => hee (Sum.inl.inj h)), up_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
    · show θL e0 (S.scaledParam M j) = _
      rw [(hθL e0).2 j, if_neg Sum.inl_ne_inr]
    · have hF : chartRingCoordinates S c M (.inl e0') ∈ S.liftFieldAlgClosure := by rw [chartRingCoordinates_inl]; exact up_mem_liftFieldAlgClosure_of_coefficientFieldLifts h1 (coord_mem_Ka hS h7 hc e0')
      rw [if_neg Sum.inr_ne_inl]
      show (if (i : ℕ) < S.numRoots then S.scaledParam M i • S.scaledParamDerivation M i else S.scaledParamDerivation M i) (chartRingCoordinates S c M (.inl e0')) = 0
      split_ifs
      · rw [Derivation.smul_apply, hdOmF i _ hF, smul_zero]
      · exact hdOmF i _ hF
    · show (if (i : ℕ) < S.numRoots then S.scaledParam M i • S.scaledParamDerivation M i else S.scaledParamDerivation M i) (S.scaledParam M j) = _
      have hd := (scaledParamDerivation_actsViaResidueEval_zero_and_apply_omega_of_dualDerivationsExist hder hM i).2 j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        by_cases hi : (i : ℕ) < S.numRoots
        · rw [if_pos hi, Derivation.smul_apply, hd, if_pos rfl, smul_eq_mul, mul_one, if_pos (show IsBoundaryCoordinate S (.inr i) from hi)]
          rfl
        · rw [if_neg hi, hd, if_pos rfl, if_neg (show ¬ IsBoundaryCoordinate S (.inr i) from hi)]
      · rw [if_neg (fun h => hij (Sum.inr.inj h))]
        split_ifs
        · rw [Derivation.smul_apply, hd, if_neg hij, smul_zero]
        · rw [hd, if_neg hij]
  refine ⟨θ, fun e => ?_, fun e e' => ?_, fun V hV => ?_⟩
  ·
    rcases e with e0 | i
    · exact mem_logDerivations_R_of_isLiftOfResidueMap hS h7 hc h1 (hθL e0).1 (hLam e0) M (hθL e0).2
        (derR _ (fun h hh => chartRing_subset_R c M (apply_mem_chartRing_of_isLiftOfResidueMap hS h7 hc h1 (hθL e0).1 (hLam e0) hh))
          (fun i => by rw [(hθL e0).2 i]; exact (S.chartScaledHenselization c M).zero_mem))
    · refine ⟨fun h hh => ?_, ?_⟩
      · show (if (i : ℕ) < S.numRoots then S.scaledParam M i • S.scaledParamDerivation M i else S.scaledParamDerivation M i) h ∈ S.chartScaledHenselization c M
        split_ifs
        · rw [Derivation.smul_apply, smul_eq_mul]
          exact (S.chartScaledHenselization c M).mul_mem (omega_mem_R c M i) (hdOmR i h hh)
        · exact hdOmR i h hh
      · rintro x (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
        · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
          have := hval (.inr i) (.inl (.inl j))
          rw [if_neg Sum.inr_ne_inl] at this
          rw [mul_zero]; exact this
        · have := hval (.inr i) (.inr j)
          by_cases hij : i = j
          · subst hij
            refine ⟨1, (S.chartScaledHenselization c M).one_mem, ?_⟩
            rw [if_pos rfl, if_pos (show IsBoundaryCoordinate S (.inr i) from hj)] at this
            rw [mul_one]; exact this
          · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
            rw [if_neg (fun h => hij (Sum.inr.inj h))] at this
            rw [mul_zero]; exact this
  ·
    show (e = e' → ((IsBoundaryCoordinate S e → θ e (chartRingCoordinates S c M e) = chartRingCoordinates S c M e) ∧ (¬ IsBoundaryCoordinate S e → θ e (chartRingCoordinates S c M e) = 1))) ∧
      (e ≠ e' → θ e (chartRingCoordinates S c M e') = 0)
    refine ⟨fun hee => ⟨fun hb => ?_, fun hb => ?_⟩, fun hne => ?_⟩
    · subst hee
      rw [hval, if_pos rfl, if_pos hb]
    · subst hee
      rw [hval, if_pos rfl, if_neg hb]
    · rw [hval, if_neg hne]
  ·
    obtain ⟨hVR, hVbd⟩ := hV
    have hgx : ∀ i : Fin S.frame.valueRank, ∃ g ∈ S.chartScaledHenselization c M, V (S.chartMonomialCoord c i) = S.chartMonomialCoord c i * g :=
      fun i => hVbd _ (Or.inl ⟨i, rfl⟩)
    have hgω : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.chartScaledHenselization c M, V (S.scaledParam M i) = S.scaledParam M i * g :=
      fun i hi => hVbd _ (Or.inr ⟨i, hi, rfl⟩)
    choose gx hgxR hgxV using hgx
    choose gω hgωR hgωV using hgω
    let g : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E := fun
      | .inl (.inl i) => gx i
      | .inl (.inr q) => V (chartRingCoordinates S c M (.inl (.inr q)))
      | .inr i => if hi : (i : ℕ) < S.numRoots then gω i hi else V (S.scaledParam M i)
    have hgR : ∀ e, g e ∈ S.chartScaledHenselization c M := by
      rintro ((i | q) | i)
      · exact hgxR i
      · exact hVR _ (chartRingCoordinates_mem_R hS h1 h7 hc M (.inl (.inr q)))
      · show (if hi : (i : ℕ) < S.numRoots then gω i hi else V (S.scaledParam M i)) ∈ S.chartScaledHenselization c M
        split_ifs with hi
        · exact hgωR i hi
        · exact hVR _ (omega_mem_R c M i)
    have hgv : ∀ e, g e * (if IsBoundaryCoordinate S e then chartRingCoordinates S c M e else 1) = V (chartRingCoordinates S c M e) := by
      rintro ((i | q) | i)
      · rw [if_pos (show IsBoundaryCoordinate S (.inl (.inl i)) from trivial)]
        show gx i * S.chartMonomialCoord c i = V (S.chartMonomialCoord c i)
        rw [hgxV i, mul_comm]
      · rw [if_neg (show ¬ IsBoundaryCoordinate S (.inl (.inr q)) from fun h => h), mul_one]
      · by_cases hi : (i : ℕ) < S.numRoots
        · rw [if_pos (show IsBoundaryCoordinate S (.inr i) from hi)]
          show (if hi : (i : ℕ) < S.numRoots then gω i hi else V (S.scaledParam M i)) * S.scaledParam M i = V (S.scaledParam M i)
          rw [dif_pos hi, hgωV i hi, mul_comm]
        · rw [if_neg (show ¬ IsBoundaryCoordinate S (.inr i) from hi), mul_one]
          show (if hi : (i : ℕ) < S.numRoots then gω i hi else V (S.scaledParam M i)) = V (S.scaledParam M i)
          rw [dif_neg hi]
    refine ⟨g, hgR, ?_⟩
    rw [← sub_eq_zero]
    refine derivation_eq_zero_of_kills_chartRingCoordinates hS h1 hL1 h7 hReg hc hM _ fun e' => ?_
    rw [Derivation.sub_apply, derivation_finset_sum_apply, sub_eq_zero]
    simp only [Derivation.smul_apply, smul_eq_mul, hval]
    rw [Finset.sum_eq_single e' (fun b _ hb => by rw [if_neg hb, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      if_pos rfl, hgv]

end Foliation.CodimOne.CurvesInputs
