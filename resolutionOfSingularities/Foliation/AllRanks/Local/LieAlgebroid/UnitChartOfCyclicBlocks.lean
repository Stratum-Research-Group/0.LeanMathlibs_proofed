import Foliation.AllRanks.Local.LieAlgebroid.TowerCoordinateUnitChart
import Foliation.AllRanks.Local.LieAlgebroid.CompanionExpansion
import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCaseOverSetting
import Foliation.AllRanks.Local.LieAlgebroid.RuleListScaledPart
import Foliation.AllRanks.Local.LieAlgebroid.ScaledDerivationOnChart

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts Splitting
open GradedData
open LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem isCyclicBlockCompletion_length_le {D : UniformizationData k Ω E} {e' : ℕ} {X : Derivation k E E} {nl : Fin e' → E}
    {bl : Fin e' → Fin D.numBoundary → ℤ} {pos blk : Fin e' → ℕ} {qlen : ℕ → ℕ} {α : ℕ → ℕ → Ω}
    (hB : IsCyclicBlockCompletion D X nl bl pos blk qlen α) (m : Fin e') : qlen (blk m) ≤ e' := by
  classical
  let f : Fin (qlen (blk m)) → Fin e' := fun j => (hB.existsUnique_position m j j.2).exists.choose
  have hf : ∀ j, blk (f j) = blk m ∧ pos (f j) = j := fun j => (hB.existsUnique_position m j j.2).exists.choose_spec
  have hinj : Function.Injective f := fun j j' h => Fin.ext (by rw [← (hf j).2, ← (hf j').2, h])
  simpa using Fintype.card_le_of_injective f hinj

theorem blockPosition_lt_of_isCyclicBlockCompletion {D : UniformizationData k Ω E} {e' : ℕ} (he : S.dim = S.numRoots + e') {X : Derivation k E E} {nl : Fin e' → E}
    {bl : Fin e' → Fin D.numBoundary → ℤ} {pos blk : Fin e' → ℕ} {qlen : ℕ → ℕ} {α : ℕ → ℕ → Ω}
    (hB : IsCyclicBlockCompletion D X nl bl pos blk qlen α) (l : Fin S.dim) : blockPosition S pos l < S.dim := by
  by_cases hl : S.numRoots ≤ (l : ℕ)
  · obtain ⟨m, rfl⟩ : ∃ m, l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
    rw [blockPosition_shiftPastBoundary]; have := hB.position_lt_length m; have := isCyclicBlockCompletion_length_le hB m; omega
  · unfold blockPosition; rw [dif_neg (fun h => hl h.1)]; exact lt_of_le_of_lt (Nat.zero_le _) l.2

noncomputable def exponentOfCyclicBlocks (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) (γ : ℝ) (d : S.extendedTower.Index → Ω × ℝ) : ℝ := by
  classical exact
  L.minScale + |L.scaleConstant + realValuation S L.positiveMonomial| + realValuation S L.positiveMonomial + (if γ ∈ divisibleValueGroup S.residueField then ((2 * S.dim + 2 : ℕ) : ℝ) * |γ| else 0) +
    (if S.centreBound Cq d ∈ divisibleValueGroup S.residueField then |L.scaleConstant + S.centreBound Cq d| else 0)

noncomputable def exponentVecOfCyclicBlocks (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) (ps : Fin S.dim → ℕ) (γ : ℝ)
    (d : S.extendedTower.Index → Ω × ℝ) : Fin S.dim → ℝ := by
  classical exact fun i => if (i : ℕ) < S.numRoots then 2 * exponentOfCyclicBlocks S L Cq γ d
    else (exponentOfCyclicBlocks S L Cq γ d + (if γ ∈ divisibleValueGroup S.residueField then (ps i : ℝ) * γ else 0))

theorem exponentVecOfCyclicBlocks_eq {L : TowerChartList S} {Cq : Ω → ℝ} {ps : Fin S.dim → ℕ} {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField)
    (d : S.extendedTower.Index → Ω × ℝ) : exponentVecOfCyclicBlocks S L Cq ps γ d = blockExponents S ps γ (exponentOfCyclicBlocks S L Cq γ d) := by
  funext i; unfold exponentVecOfCyclicBlocks blockExponents; simp only [if_pos hγ]

theorem abs_mem_divisibleValueGroup_of_mem {K : IntermediateField k Ω} {x : ℝ} (hx : x ∈ divisibleValueGroup K) : |x| ∈ divisibleValueGroup K := by
  rcases abs_choice x with h | h <;> rw [h]
  · exact hx
  · exact neg_mem hx

theorem natCast_mul_mem_divisibleValueGroup {K : IntermediateField k Ω} (m : ℕ) {x : ℝ} (hx : x ∈ divisibleValueGroup K) : (m : ℝ) * x ∈ divisibleValueGroup K := by
  rw [← nsmul_eq_mul]; exact nsmul_mem hx m

section Bounds

variable {L : TowerChartList S} (hL : L.IsValid) (Cq : Ω → ℝ)
include hL

theorem exponentOfCyclicBlocks_mem_divisibleValueGroup (γ : ℝ) (d : S.extendedTower.Index → Ω × ℝ) : exponentOfCyclicBlocks S L Cq γ d ∈ divisibleValueGroup S.residueField := by
  classical
  obtain ⟨-, -, -, hwP⟩ := hL.positiveMonomial_spec
  have hwΓ := (hL.positiveValues_spec _ hwP).1
  obtain ⟨hCΓ, -, -⟩ := hL.scaleConstant_spec
  obtain ⟨hM0Γ, -, -⟩ := hL.minScale_spec
  unfold exponentOfCyclicBlocks
  refine add_mem (add_mem (add_mem (add_mem hM0Γ (abs_mem_divisibleValueGroup_of_mem (add_mem hCΓ hwΓ))) hwΓ) ?_) ?_
  · split_ifs with h
    · exact natCast_mul_mem_divisibleValueGroup _ (abs_mem_divisibleValueGroup_of_mem h)
    · exact zero_mem _
  · split_ifs with h
    · exact abs_mem_divisibleValueGroup_of_mem (add_mem hCΓ h)
    · exact zero_mem _

theorem exponentOfCyclicBlocks_lower_bounds (γ : ℝ) (d : S.extendedTower.Index → Ω × ℝ) :
    0 < exponentOfCyclicBlocks S L Cq γ d ∧ L.minScale + realValuation S L.positiveMonomial ≤ exponentOfCyclicBlocks S L Cq γ d ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ exponentOfCyclicBlocks S L Cq γ d ∧
    (γ ∈ divisibleValueGroup S.residueField → L.minScale + (S.dim : ℝ) * |γ| + realValuation S L.positiveMonomial ≤ exponentOfCyclicBlocks S L Cq γ d ∧
      L.scaleConstant + realValuation S L.positiveMonomial + (S.dim : ℝ) * |γ| ≤ exponentOfCyclicBlocks S L Cq γ d) ∧
    (γ ∈ divisibleValueGroup S.residueField → S.centreBound Cq d ∈ divisibleValueGroup S.residueField →
      L.scaleConstant + S.centreBound Cq d + 2 * (S.dim : ℝ) * |γ| + γ < exponentOfCyclicBlocks S L Cq γ d) := by
  classical
  obtain ⟨-, -, hwpos, -⟩ := hL.positiveMonomial_spec
  obtain ⟨-, hC0, -⟩ := hL.scaleConstant_spec
  obtain ⟨-, hM00, -⟩ := hL.minScale_spec
  have h1 := le_abs_self (L.scaleConstant + realValuation S L.positiveMonomial)
  have h2 := abs_nonneg (L.scaleConstant + realValuation S L.positiveMonomial)
  have hγ0 := abs_nonneg γ
  have he0 : (0 : ℝ) ≤ S.dim := Nat.cast_nonneg _
  have hT1 : 0 ≤ (if γ ∈ divisibleValueGroup S.residueField then ((2 * S.dim + 2 : ℕ) : ℝ) * |γ| else 0) := by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hγ0
    · exact le_rfl
  have hT2 : 0 ≤ (if S.centreBound Cq d ∈ divisibleValueGroup S.residueField then |L.scaleConstant + S.centreBound Cq d| else 0) := by
    split_ifs
    · exact abs_nonneg _
    · exact le_rfl
  unfold exponentOfCyclicBlocks
  refine ⟨by linarith, by linarith, by linarith, fun hγ => ?_, fun hγ hCT => ?_⟩
  · rw [if_pos hγ] at hT1 ⊢
    have : ((2 * S.dim + 2 : ℕ) : ℝ) * |γ| = 2 * (S.dim : ℝ) * |γ| + 2 * |γ| := by push_cast; ring
    rw [this]
    have : (S.dim : ℝ) * |γ| ≤ 2 * (S.dim : ℝ) * |γ| := by nlinarith
    constructor <;> linarith
  · rw [if_pos hγ, if_pos hCT]
    have : ((2 * S.dim + 2 : ℕ) : ℝ) * |γ| = 2 * (S.dim : ℝ) * |γ| + 2 * |γ| := by push_cast; ring
    rw [this]
    have h3 := le_abs_self (L.scaleConstant + S.centreBound Cq d)
    have h4 := le_abs_self γ
    linarith

theorem exponentVecOfCyclicBlocks_mem_divisibleValueGroup_and_ge {ps : Fin S.dim → ℕ} (hps : ∀ i, ps i < S.dim) (γ : ℝ) (d : S.extendedTower.Index → Ω × ℝ) (i : Fin S.dim) :
    exponentVecOfCyclicBlocks S L Cq ps γ d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ exponentVecOfCyclicBlocks S L Cq ps γ d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ exponentVecOfCyclicBlocks S L Cq ps γ d i := by
  classical
  have hM := exponentOfCyclicBlocks_mem_divisibleValueGroup hL Cq γ d
  obtain ⟨hpos, hge0, hgeC, hgeγ, -⟩ := exponentOfCyclicBlocks_lower_bounds hL Cq γ d
  obtain ⟨-, -, hwpos, -⟩ := hL.positiveMonomial_spec
  unfold exponentVecOfCyclicBlocks
  split_ifs with hi hγ
  · refine ⟨by rw [two_mul]; exact add_mem hM hM, by linarith, by linarith⟩
  · have h1 : (ps i : ℝ) ≤ S.dim := by exact_mod_cast (hps i).le
    have h2 : (ps i : ℝ) * (-|γ|) ≤ (ps i : ℝ) * γ := mul_le_mul_of_nonneg_left (neg_abs_le γ) (Nat.cast_nonneg _)
    have h3 : (ps i : ℝ) * |γ| ≤ (S.dim : ℝ) * |γ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg γ)
    obtain ⟨h4, h5⟩ := hgeγ hγ
    refine ⟨add_mem hM (natCast_mul_mem_divisibleValueGroup _ hγ), by nlinarith, by nlinarith⟩
  · refine ⟨by rw [add_zero]; exact hM, by linarith, by linarith⟩

end Bounds

theorem abarX_eq_sum_hasResidueCoordinates_mul_ab {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValidWithoutGoodOrDensity n ρ) (hS : S.IsStandardRings) (hC : SameTowerData S D)
    {ρ' : ℕ} {Xb : Fin ρ' → Derivation k E E} {al : Fin ρ' → Fin D.numBoundary → ℤ} (hbasis : IsHomogeneousBasis D Xb al)
    {ab : Fin ρ' → Fin D.numBoundary → Ω} (hab : IsResidueBoundaryCoefficients D Xb ab) {X : Derivation k E E} {g : Fin ρ' → Ω}
    (hfc : HasResidueCoordinates D Xb X g) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) :
    Statement.derivParamLogResidue S X i = ∑ j, g j * ab j ⟨i, by rw [hC.r'_eq]; exact hi⟩ := by
  haveI : IsLocalRing D.boundaryNormalization := hV.isNormalized.1
  set i' : Fin D.numBoundary := ⟨i, by rw [hC.r'_eq]; exact hi⟩ with hi'
  have hni : D.n i' = S.regularParams i := hC.n_eq i' i rfl
  have hn0 : S.regularParams i ≠ 0 := hni ▸ TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hV i'
  obtain ⟨c, hc, hXc, hres⟩ := hfc
  have hw : ∀ j, ∃ w ∈ D.boundaryNormalization, Xb j (D.n i') = D.n i' * w := fun j => (hbasis.inTTxi j).2.2 i'
  choose w hwO hwe using hw
  have hXn : X (S.regularParams i) / S.regularParams i = ∑ j, c j * w j := by
    rw [hXc, derivation_sum_smul_apply, div_eq_iff hn0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hni, hwe j]; ring
  have hOs : ∀ z, z ∈ D.boundaryNormalization ↔ z ∈ S.kummerNormalization := TerminalCase.mem_boundaryNormalization_iff_of_compat hV hS hC
  unfold Statement.derivParamLogResidue Statement.derivParamLogCoeff
  rw [hXn, residueEval_sum_of_toIsStandardRings hS _ _ (fun j _ => hS.kummerNormalization_le ((hOs _).1 (D.boundaryNormalization.mul_mem (hc j) (hwO j))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS.residueEval_mul _ (hS.kummerNormalization_le ((hOs _).1 (hc j))) _ (hS.kummerNormalization_le ((hOs _).1 (hwO j))),
    TerminalCase.ev_eq_of_isResidue hV hS hC (hres j)]
  congr 1
  have hr := hab j i'
  have : Xb j (D.n i') / D.n i' = w j := by rw [hwe j, mul_div_cancel_left₀ _ (hni ▸ hn0)]
  rw [this] at hr
  exact TerminalCase.ev_eq_of_isResidue hV hS hC hr

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts Splitting LieAlgebroid
open GradedData
open LieAlgebroid

set_option maxHeartbeats 1000000 in

theorem existsUnitChartOfCyclicBlockCompletion_of_centredCharts (h9 : ExistsThickTowerWithCentredUnitCharts.{u}) : ExistsUnitChartOfCyclicBlockCompletion.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hIm bd hbd hA hf1 hf2 g X hgK hg0 hh htt hfc hanc hI1 hI2 nl bl pos blk
    qlen α hP hB hs
  classical

  set sN : EReal := Finset.univ.inf (fun l : Fin ch.complementLength => cyclicSlope (fun j : Fin (qlen (blk l)) => α (blk l) j))
    with hsN
  set s : EReal := min sN (bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g) with hsdef
  have hφtop : bd.toAlgebroid.anchorOrder g < ⊤ := lt_of_lt_of_le hI1 le_top
  have hs1 : bd.toAlgebroid.anchorOrder g < s := lt_min ((Finset.lt_inf_iff hφtop).2 fun l _ => hs l) hI1
  have hs2 : s ≤ bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g := min_le_right _ _

  obtain ⟨T, nz, z, T', hT4, hCP⟩ :=
    h9 k Ω E n ρ D ch hok hIm bd hbd hA hf1 hf2 g X hgK hg0 hh htt hfc hanc hI1 hI2 s hs1 hs2
  obtain ⟨S, hSG, hC, hSet⟩ := TerminalCase.settingExists n ρ D ‹CharZero k› hok.isValid hok.conventions ch.frameOfResidueField hok.isStandardFrame
    T nz z T' hT4 ch.complementLength nl bl hP
  have hCPS : HasCentredUnitCharts S.residueField S.frame S.extendedTower (bd.toAlgebroid.anchor g) (bd.toAlgebroid.anchorOrder g) s D.rootOrder :=
    hasCentredUnitCharts_congr hSet.field_eq hSet.frame_heq hSet.extendedTower_eq hCP
  have hS := hSG.toIsStandardRings
  have hVB : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI : IsLocalRing D.boundaryNormalization := hVB.isNormalized.1
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨h1C, h7, h10'⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hL2 := CodimOne.CurvesInputs.valuationRingPreimageHenselian_of_isStandardRings hS
  have hD5 := CodimOne.CurvesInputs.chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS h1 h1C h7 h10'
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have htop : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  have hTw : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -⟩ := allStatements_of_std S.residueField S.frame hS.frame_standard
  have hKT : D.residueField = S.residueField := TerminalCase.kT_eq_of_compat hS hC
  have hOs : ∀ w, w ∈ D.boundaryNormalization ↔ w ∈ S.kummerNormalization := TerminalCase.mem_boundaryNormalization_iff_of_compat hVB hS hC
  have he : S.dim = S.numRoots + ch.complementLength := by rw [hSet.numParams_eq, hC.r'_eq]
  have hn : ∀ l : Fin ch.complementLength, boundaryNat S (S.numRoots + l) = nl l := fun l => by rw [← hC.r'_eq]; exact hSet.param_completion l

  have hXS : IsLogDerivation S X := by
    refine ⟨fun h hh => (hOs _).1 (htt.2.1 _ ((hOs _).2 hh)), fun i hi => ?_⟩
    have hi' : (i : ℕ) < D.numBoundary := by rw [hC.r'_eq]; exact hi
    obtain ⟨w, hw, hweq⟩ := htt.2.2 ⟨i, hi'⟩
    have hni : D.n ⟨i, hi'⟩ = S.regularParams i := hC.n_eq ⟨i, hi'⟩ i rfl
    exact ⟨w, (hOs _).1 hw, by rw [← hni]; exact hweq⟩
  have htan : ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0 := by
    intro h hh h0
    have hm : Slicing.IsInMaximalIdeal S.kummerNormalization h := (isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).2 ⟨hh, h0⟩
    have hmD := (TerminalCase.isInMaximalIdeal_boundaryNormalization_iff_of_compat hVB hS hC h).2 hm
    have hX' := (hIm X htt).1 h hmD
    exact ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1 ((TerminalCase.isInMaximalIdeal_boundaryNormalization_iff_of_compat hVB hS hC _).1 hX')).2
  have hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0 := fun l _ =>
    htan _ (hS.regularParams_mem l) ((isInMaximalIdeal_osharp_iff_residueEval_eq_zero hS).1 (param_isInMaximalIdeal_osharp hS l)).2
  obtain ⟨fpc, aij, eli, elll, hE, hComp⟩ := exists_hasCoefficientExpansions_companionMatrixOfBlocks hVB hSG hC nl he hn X hXS hT hB
  have hxev := ev_derivation_eq_anchor hVB hSG hC hXS htan hanc

  set Bco := companionMatrixOfBlocks S pos blk qlen α with hBco
  let sc : Finset E :=
    Finset.univ.image (fun p => S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p))) ∪
      Finset.univ.image (fun x : S.CoordIndex × Fin S.dim => fpc x.1 x.2) ∪
      Finset.univ.image (fun i => S.residueEvalInv (Statement.derivParamLogResidue S X i)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => aij x.1 x.2) ∪
      Finset.univ.image (fun l => S.residueEvalInv (Statement.derivParamResidue S X l)) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => Bco x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim => eli x.1 x.2) ∪
      Finset.univ.image (fun x : Fin S.dim × Fin S.dim × Fin S.dim => elll x.1 x.2.1 x.2.2)
  have hsc1 : ∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, h ∈ sc := by
    intro h hh
    simp only [sc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    rcases hh with ⟨p, rfl⟩ | ⟨p, i, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, j, rfl⟩ | ⟨l, -, rfl⟩ | ⟨l, l', rfl⟩ |
      ⟨l, i, rfl⟩ | ⟨l, l', l'', rfl⟩
    · left; left; left; left; left; left; left; exact ⟨p, rfl⟩
    · left; left; left; left; left; left; right; exact ⟨p, i, rfl⟩
    · left; left; left; left; left; right; exact ⟨i, rfl⟩
    · left; left; left; left; right; exact ⟨i, j, rfl⟩
    · left; left; left; right; exact ⟨l, rfl⟩
    · left; left; right; exact ⟨l, l', rfl⟩
    · left; right; exact ⟨l, i, rfl⟩
    · right; exact ⟨l, l', l'', rfl⟩
  have hsc2 : ∀ h ∈ sc, h ∈ S.strictHenselization := by
    intro h hh
    simp only [sc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hh
    rcases hh with ((((((⟨p, rfl⟩ | ⟨p, i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨l, rfl⟩) | ⟨l, l', rfl⟩) |
      ⟨l, i, rfl⟩) | ⟨l, l', l'', rfl⟩
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.1 p i
    · exact up_mem_Osh_of_isStandardRings _
    · exact hE.2.2.2.2.1 i j
    · exact up_mem_Osh_of_isStandardRings _
    · exact liftFieldAlgClosure_subset_Osh_of_isStandardRings (hE.2.2.2.2.2.2.2 l l')
    · exact hE.2.2.2.2.2.1 l i
    · exact hE.2.2.2.2.2.2.1 l l' l''
  obtain ⟨L, hL, hDn, hLL, hLsc⟩ := exists_ruleList_containing S hSG D hC hok.conventions hok.isValid.1.monomials_not_mem_supportPrime
    (fun γ hγ => by rw [← hKT]; exact hok.isValid.1.positiveValues_mem_divisibleValueGroup γ hγ) hok.isValid.1.divisorEquations_mem_supportPrime sc hsc2
  set Cq := frameNegValuationSum S with hCqdef
  have hCq : S.IsCentreBoundAdmissible Cq := isCentreBoundAdmissible_frameNegValuationSum hS
  obtain ⟨-, -, hwpos, hwP⟩ := hL.positiveMonomial_spec
  have hwΓ : realValuation S L.positiveMonomial ∈ divisibleValueGroup S.residueField := (hL.positiveValues_spec _ hwP).1
  obtain ⟨hCΓ, hC0, -⟩ := hL.scaleConstant_spec
  obtain ⟨hM0Γ, hM00, -⟩ := hL.minScale_spec
  set ps : Fin S.dim → ℕ := blockPosition S pos with hpsdef
  have hps : ∀ i, ps i < S.dim := blockPosition_lt_of_isCyclicBlockCompletion he hB

  set iA : Finset (Fin S.dim) := Finset.univ.filter (fun i : Fin S.dim => (i : ℕ) < S.numRoots ∧ Statement.derivParamLogResidue S X i ≠ 0) with hiA
  set jB : Finset (Fin ch.complementLength × Fin ch.complementLength) := Finset.univ.filter
    (fun mj : Fin ch.complementLength × Fin ch.complementLength => (mj.2 : ℕ) < qlen (blk mj.1) ∧ α (blk mj.1) mj.2 ≠ 0) with hjB
  have habK : ∀ i ∈ iA, Statement.derivParamLogResidue S X i ∈ algClosureInCompletion S.residueField := by
    intro i hi
    have hi' : (i : ℕ) < S.numRoots := (Finset.mem_filter.1 hi).2.1
    obtain ⟨gi, hgi, hXgi⟩ := hXS.2 i hi'
    have hn0 : S.regularParams i ≠ 0 := by
      have hi'' : (i : ℕ) < D.numBoundary := by rw [hC.r'_eq]; exact hi'
      rw [← hC.n_eq ⟨i, hi''⟩ i rfl]; exact TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hVB _
    have : Statement.derivParamLogResidue S X i = S.residueEval gi := by
      unfold Statement.derivParamLogResidue Statement.derivParamLogCoeff; rw [hXgi, mul_div_cancel_left₀ _ hn0]
    rw [this]; exact mem_ka_of_mem S.residueField (hS.residueEval_mem_residueField _ hgi)
  have hαK : ∀ mj ∈ jB, α (blk mj.1) mj.2 ∈ algClosureInCompletion S.residueField := by
    intro mj hmj
    have := hB.αKT mj.1 mj.2 (Finset.mem_filter.1 hmj).2.1
    rw [hKT] at this; exact mem_ka_of_mem S.residueField this
  obtain ⟨Qm, hQm, hmono⟩ := exists_rules_monoUnit_of_finset hF htop hD1
    (iA.image (Statement.derivParamLogResidue S X) ∪ jB.image (fun mj => α (blk mj.1) mj.2)) (by
      intro h hh
      rcases Finset.mem_union.1 hh with hh | hh
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hh
        exact ⟨habK i hi, (Finset.mem_filter.1 hi).2.2⟩
      · obtain ⟨mj, hmj, rfl⟩ := Finset.mem_image.1 hh
        exact ⟨hαK mj hmj, (Finset.mem_filter.1 hmj).2.2⟩)
  have hcoef : ∀ mj ∈ jB, ((qlen (blk mj.1) : ℝ) - (mj.2 : ℕ)) = ((qlen (blk mj.1) - (mj.2 : ℕ) : ℕ) : ℝ) :=
    fun mj hmj => by rw [Nat.cast_sub (Finset.mem_filter.1 hmj).2.1.le]
  let f0 : ℝ → (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun γ d => {exponentOfCyclicBlocks S L Cq γ d, L.minScale}
  let g0 : ℝ → (S.extendedTower.Index → Ω × ℝ) → Finset ℝ := fun γ d =>
    if γ ∈ divisibleValueGroup S.residueField ∧ S.centreBound Cq d ∈ divisibleValueGroup S.residueField then
      ({exponentOfCyclicBlocks S L Cq γ d, exponentOfCyclicBlocks S L Cq γ d - S.errorExponent L.scaleConstant (S.centreBound Cq d) γ - γ} ∪ (if γ ≠ 0 then {|γ|} else ∅) ∪
        (iA.filter (fun i => γ < addValReal (Statement.derivParamLogResidue S X i))).image (fun i => addValReal (Statement.derivParamLogResidue S X i) - γ)) ∪
      (jB.filter (fun mj => ((qlen (blk mj.1) : ℝ) - (mj.2 : ℕ)) * γ < addValReal (α (blk mj.1) mj.2))).image
        (fun mj => addValReal (α (blk mj.1) mj.2) - ((qlen (blk mj.1) : ℝ) - (mj.2 : ℕ)) * γ)
    else ∅
  have hf0 : ∀ γ d, ∀ x ∈ f0 γ d, x ∈ divisibleValueGroup S.residueField := by
    intro γ d x hx
    simp only [f0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact exponentOfCyclicBlocks_mem_divisibleValueGroup hL Cq γ d
    · exact hM0Γ
  have hg0 : ∀ γ d, ∀ x ∈ g0 γ d, x ∈ divisibleValueGroup S.residueField ∧ 0 < x := by
    intro γ d x hx
    simp only [g0] at hx
    by_cases hγd : γ ∈ divisibleValueGroup S.residueField ∧ S.centreBound Cq d ∈ divisibleValueGroup S.residueField
    · rw [if_pos hγd] at hx
      obtain ⟨hγ, hCT⟩ := hγd
      obtain ⟨hpos, -, -, -, hgt⟩ := exponentOfCyclicBlocks_lower_bounds hL Cq γ d
      have hMΓ := exponentOfCyclicBlocks_mem_divisibleValueGroup hL Cq γ d
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_filter] at hx
      rcases hx with (((rfl | rfl) | hx) | ⟨i, ⟨hi, hlt⟩, rfl⟩) | ⟨mj, ⟨hmj, hlt⟩, rfl⟩
      · exact ⟨hMΓ, hpos⟩
      · refine ⟨sub_mem (sub_mem hMΓ ?_) hγ, ?_⟩
        · unfold errorExponent
          exact add_mem (add_mem hCΓ hCT) (by
            rw [show (2 * (S.dim : ℝ) * |γ|) = ((2 * S.dim : ℕ) : ℝ) * |γ| by push_cast; ring]
            exact natCast_mul_mem_divisibleValueGroup _ (abs_mem_divisibleValueGroup_of_mem hγ))
        · unfold errorExponent; linarith [hgt hγ hCT]
      · by_cases h0 : γ = 0
        · rw [if_neg (not_not.2 h0)] at hx; simp at hx
        · rw [if_pos h0, Finset.mem_singleton] at hx; subst hx
          exact ⟨abs_mem_divisibleValueGroup_of_mem hγ, abs_pos.2 h0⟩
      · exact ⟨sub_mem (hD1.1 _ (Finset.mem_filter.1 hi).2.2) hγ, by linarith⟩
      · refine ⟨sub_mem (hD1.1 _ (Finset.mem_filter.1 hmj).2.2) ?_, by linarith⟩
        rw [hcoef mj hmj]; exact natCast_mul_mem_divisibleValueGroup _ hγ
    · rw [if_neg hγd] at hx; simp at hx
  obtain ⟨Qup, hQup, hall⟩ := exists_rules_forcing_meetsTowerChartRules S hSG L hL Cq hCq
  have hMf : ∀ γ, ∀ d i, exponentVecOfCyclicBlocks S L Cq ps γ d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ exponentVecOfCyclicBlocks S L Cq ps γ d i ∧
      L.scaleConstant + realValuation S L.positiveMonomial ≤ exponentVecOfCyclicBlocks S L Cq ps γ d i := fun γ d i => exponentVecOfCyclicBlocks_mem_divisibleValueGroup_and_ge hL Cq hps γ d i
  choose Q0 hQ0 hlev hmeetG using fun γ => hall (exponentVecOfCyclicBlocks S L Cq ps γ) (hMf γ)
  let Q : ℝ → RequirementRules S.extendedTower := fun γ =>
    ((Qup.union (Q0 γ)).union Qm).union (levelZeroRules S.extendedTower (f0 γ) (g0 γ))
  have hQr : ∀ γ, (Q γ).IsAdmissible S.frame := fun γ =>
    RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible hQup (hQ0 γ)) hQm)
      (levelZeroRules_isAdmissible _ _ (hf0 γ) (hg0 γ))
  have hGam : GammaOnlyAtLevelZero Q := by
    intro γ γ' j hj
    have e1 := hlev γ j (by omega)
    have e2 := hlev γ' j (by omega)
    have hj0 : j ≠ 0 := by omega
    refine ⟨funext fun d => ?_, funext fun d => ?_, funext fun d => ?_, funext fun d => ?_⟩ <;>
      simp only [Q, RequirementRules.union, levelZeroRules, (e1 d).1, (e2 d).1, (e1 d).2.1, (e2 d).2.1,
        (e1 d).2.2.1, (e2 d).2.2.1, (e1 d).2.2.2, (e2 d).2.2.2, if_neg hj0]

  obtain ⟨c, hc, γ, hγΓ, hγL, hQmeet, hφγ, hγs, ⟨mp, hmp0, hmdvd, hmgam, ζ, hζ, hprim⟩, θ, hθ, hθL, p, hu1, hu2,
    hu3, hcen⟩ := hCPS Q hQr hGam
  have hlev0m := RequirementRules.meets_union_right hQmeet
  have hrest := RequirementRules.meets_union_left hQmeet
  have hQmm := RequirementRules.meets_union_right hrest
  have hUQ := RequirementRules.meets_union_left hrest
  have hR : MeetsTowerChartRules S L Cq c (exponentVecOfCyclicBlocks S L Cq ps γ c.dataPairs) :=
    hmeetG γ c hc (RequirementRules.meets_union_left hUQ) (RequirementRules.meets_union_right hUQ)
  set M := exponentOfCyclicBlocks S L Cq γ c.dataPairs with hMdef
  set Mv := exponentVecOfCyclicBlocks S L Cq ps γ c.dataPairs with hMvdef
  have hMvP : Mv = blockExponents S ps γ M := exponentVecOfCyclicBlocks_eq hγΓ c.dataPairs
  have hMvΓ : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => (hMf γ c.dataPairs i).1
  obtain ⟨-, -, -, hL5, -, -, -, ht5, -, -, ⟨hEC, hECT, -, -, ht8q⟩, -⟩ := id hR
  have hCT : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hECT.1
  obtain ⟨hf0m, hg0m⟩ := levelZeroRules_meets hlev0m
  have hR0 : ∀ x ∈ g0 γ c.dataPairs, S.frame.valuePow x ∈ c.stageRing 0 := fun x hx => (hg0m x hx).1
  have hg0eq : g0 γ c.dataPairs =
      ({M, M - S.errorExponent L.scaleConstant (S.centreBound Cq c.dataPairs) γ - γ} ∪ (if γ ≠ 0 then {|γ|} else ∅) ∪
        (iA.filter (fun i => γ < addValReal (Statement.derivParamLogResidue S X i))).image (fun i => addValReal (Statement.derivParamLogResidue S X i) - γ)) ∪
      (jB.filter (fun mj => ((qlen (blk mj.1) : ℝ) - (mj.2 : ℕ)) * γ < addValReal (α (blk mj.1) mj.2))).image
        (fun mj => addValReal (α (blk mj.1) mj.2) - ((qlen (blk mj.1) : ℝ) - (mj.2 : ℕ)) * γ) := by
    simp only [g0]; rw [if_pos ⟨hγΓ, hCT⟩]
  have hML : M ∈ c.lattice := hf0m M (Finset.mem_insert_self _ _)
  have hM0L : L.minScale ∈ c.lattice := hf0m L.minScale (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hpos, -, -, hgeγ, hgt⟩ := exponentOfCyclicBlocks_lower_bounds hL Cq γ c.dataPairs

  have hlist := (gradedTowerChartCondAAndLocIndEtale S hSG L hL Cq hCq c Mv hMvΓ hR).1
  have hCX : ChartHypothesesLinearPattern S X fpc aij Bco eli elll L.scaleConstant L.minScale Cq c ps γ M := by
    refine ⟨hc, hCq, hL5, hCΓ, hC0, hM0Γ, hM00, hγΓ, exponentOfCyclicBlocks_mem_divisibleValueGroup hL Cq γ c.dataPairs, ?_, hEC.1, hECT.1, hM0L, hML, hγL,
      ?_, hps, ?_⟩
    · linarith [(hgeγ hγΓ).1]
    · intro N hN
      simp only [linearPatternExponentSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hN
      rcases hN with ((rfl | rfl | rfl | rfl) | ⟨q, rfl | rfl⟩) | ⟨i, rfl⟩
      · exact hEC.2
      · exact hECT.2
      · by_cases h0 : γ = 0
        · rw [h0, abs_zero, Curves.Local.Derivations.xpow_zero hF]; exact Subalgebra.one_mem _
        · exact hR0 _ (by rw [hg0eq]; simp [h0])
      · exact hR0 _ (by rw [hg0eq]; simp)
      · exact (ht8q q).1.2
      · exact (ht8q q).2.1.2
      · rw [← hMvP]; exact (ht5 i).2.2.2
    · intro h hh
      rw [← hMvP]
      exact hlist (Set.mem_union_right _ ⟨h, hLsc h (hsc1 h hh), rfl⟩)

  have hltA : ∀ i : Fin S.dim, (hi : (i : ℕ) < S.numRoots) → Statement.derivParamLogResidue S X i ≠ 0 → γ < addValReal (Statement.derivParamLogResidue S X i) := by
    intro i hi ha0
    have hab := abarX_eq_sum_hasResidueCoordinates_mul_ab hVB hS hC hok.isHomogeneousBasis hbd.isBoundaryCoefficients hfc i hi
    have h1' : s ≤ addVal (bd.toAlgebroid.boundaryCoeffApply g ⟨i, show (i : ℕ) < D.numBoundary by rw [hC.r'_eq]; exact hi⟩) :=
      hs2.trans ((min_le_right _ _).trans (iInf_le _ _))
    have h2' : bd.toAlgebroid.boundaryCoeffApply g ⟨i, show (i : ℕ) < D.numBoundary by rw [hC.r'_eq]; exact hi⟩ = Statement.derivParamLogResidue S X i := hab.symm
    rw [h2', nu_eq_addValReal ha0] at h1'
    exact EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le hγs h1')
  have hltB : ∀ (m : Fin ch.complementLength) (j : ℕ) (hj : j < qlen (blk m)), α (blk m) j ≠ 0 →
      ((qlen (blk m) : ℝ) - j) * γ < addValReal (α (blk m) j) := by
    intro m j hj hα0
    have h1' : s ≤ cyclicSlope (fun j' : Fin (qlen (blk m)) => α (blk m) j') :=
      (min_le_left _ _).trans (Finset.inf_le (Finset.mem_univ m))
    have h2' : cyclicSlope (fun j' : Fin (qlen (blk m)) => α (blk m) j') ≤
        ((addValReal (α (blk m) j) / ((qlen (blk m) : ℝ) - j) : ℝ) : EReal) := by
      unfold cyclicSlope
      refine (iInf_le _ (⟨j, hj⟩ : Fin (qlen (blk m)))).trans (le_of_eq ?_)
      rw [if_neg hα0]
    have h3 := EReal.coe_lt_coe_iff.1 (lt_of_lt_of_le hγs (h1'.trans h2'))
    have hq : (0 : ℝ) < (qlen (blk m) : ℝ) - j := by
      have : (j : ℝ) < qlen (blk m) := by exact_mod_cast hj
      linarith
    rw [lt_div_iff₀ hq] at h3
    linarith

  have huJ : c.normalizedCoord p ∈ c.stageRing S.extendedTower.numBlocks := TowerChart.u_mem_R_length c p
  have hRJ : ∀ a ∈ c.stageRing S.extendedTower.numBlocks, a ∈ algClosureInCompletion S.residueField ∧ ‖a‖ ≤ 1 := fun a ha => by
    have := ((h7 S.extendedTower hTw c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
    exact ⟨htop ▸ this.1, this.2⟩
  have huK : c.normalizedCoord p ∈ algClosureInCompletion S.residueField := (hRJ _ huJ).1
  set w := S.frame.valuePow (-γ) * bd.toAlgebroid.anchor g (c.normalizedCoord p) with hwdef
  have hw1 : ‖w‖ = 1 := by
    have h1' := (hRJ _ hu1).2
    have h2' := (hRJ _ hu3).2
    rw [norm_inv] at h2'
    have hpos' : 0 < ‖w‖ := norm_pos_iff.2 hu2
    have : 1 ≤ ‖w‖ := by
      by_contra hlt
      push Not at hlt
      have := (one_lt_inv₀ hpos').2 hlt
      linarith
    linarith
  have hθX : ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) (h : Ω) := fun h => by
    rw [hθ h, hxev _ (by rw [← htop]; exact h.2)]

  have habH : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Statement.derivParamLogResidue S X i ≠ 0 →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Statement.derivParamLogResidue S X i)) (Statement.derivParamLogResidue S X i) ∧ S.frame.valuePow (addValReal (Statement.derivParamLogResidue S X i) - γ) ∈ c.stageRing 0 := by
    intro i hi ha0
    have hiA : i ∈ iA := by simp [hiA, hi, ha0]
    refine ⟨hmono c hQmm _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiA)), hR0 _ ?_⟩
    rw [hg0eq]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inl (Or.inr ⟨i, ⟨hiA, hltA i hi ha0⟩, rfl⟩)
  have hαH : ∀ (l : Fin S.dim) (j : ℕ), S.numRoots ≤ (l : ℕ) → j < qlen (blockIndex S blk l) → α (blockIndex S blk l) j ≠ 0 →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (α (blockIndex S blk l) j)) (α (blockIndex S blk l) j) ∧
      S.frame.valuePow (addValReal (α (blockIndex S blk l) j) - ((qlen (blockIndex S blk l) : ℝ) - j) * γ) ∈ c.stageRing 0 := by
    intro l j hl hj hα0
    obtain ⟨m, rfl⟩ : ∃ m, l = shiftPastBoundary S he m := ⟨_, eq_shiftPastBoundary_of_ge he hl⟩
    rw [blockIndex_shiftPastBoundary] at hj hα0 ⊢
    have hjB : (m, (⟨j, lt_of_lt_of_le hj (isCyclicBlockCompletion_length_le hB m)⟩ : Fin ch.complementLength)) ∈ jB := by simp [hjB, hj, hα0]
    refine ⟨hmono c hQmm _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjB)), hR0 _ ?_⟩
    rw [hg0eq]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    exact Or.inr ⟨_, ⟨hjB, hltB m j hj hα0⟩, rfl⟩
  have hposM : 0 < M - S.errorExponent L.scaleConstant (S.centreBound Cq c.dataPairs) γ - γ := by
    unfold errorExponent; linarith [hgt hγΓ hCT]
  have hxM : S.frame.valuePow (M - S.errorExponent L.scaleConstant (S.centreBound Cq c.dataPairs) γ - γ) ∈ c.stageRing 0 := hR0 _ (by rw [hg0eq]; simp)

  obtain ⟨hLamX, hexp⟩ := scaledDerivation_isLogDerivation_and_tower_residue_agree hSG X hXS hE hT hComp hCX θ hθL hθX habH hαH hposM hxM
  rw [← hMvP] at hLamX
  obtain ⟨hm1, hm2⟩ := hexp p
  rw [← hMvP, hxev _ huK] at hm1
  rw [hxev _ huK] at hm2

  have hupR : S.residueEvalInv w ∈ S.chartScaledHenselization c Mv := CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc Mv hu1
  set y := S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)) with hydef
  have hyR : y ∈ S.chartScaledHenselization c Mv := by
    have := (S.chartScaledHenselization c Mv).add_mem hm1 hupR
    rwa [sub_add_cancel] at this
  have hMvL : ∀ i, Mv i ∈ divisibleValueGroup S.residueField ∧ Mv i ∈ c.lattice := fun i => ⟨hMvΓ i, (ht5 i).2.1.1⟩
  have hRO := CodimOne.CurvesInputs.R_le_Osh hS hL2 hD5 hc hMvL
  have hwK : w ∈ algClosureInCompletion S.residueField := (hRJ _ hu1).1
  have hevy : S.residueEval y = w + S.residueEval (y - S.residueEvalInv w) := by
    have e1 : y = S.residueEvalInv w + (y - S.residueEvalInv w) := by ring
    conv_lhs => rw [e1]
    rw [hS.residueEval_add _ (hRO hupR) _ (hRO hm1), (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS h1 hwK).2]
  have hny : ¬ ‖S.residueEval y‖ < 1 := by
    rw [hevy]
    have : ‖w + S.residueEval (y - S.residueEvalInv w)‖ = 1 := by
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hw1]; exact ne_of_gt hm2), hw1,
        max_eq_left hm2.le]
    rw [this]; exact lt_irrefl 1
  obtain ⟨hy0, hyinv⟩ := CodimOne.CurvesInputs.inv_mem_R_of_norm_ev_not_lt_one hS hL2 hD5 hc hMvL hyR hny
  have hunit : IsUnitInSubalgebra (S.chartScaledHenselization c Mv) y := ⟨hyR, hy0, hyinv⟩
  have hXX : S.liftedMonomial γ * S.liftedMonomial (-γ) = 1 := by
    rw [X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ, mul_inv_cancel₀ (X_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ)]
  have hlam : MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial γ) X :=
    ⟨S.liftedMonomial (-γ) • X, hLamX, by rw [smul_smul, hXX, one_smul]⟩

  have hmpOK : ClearsExponentDenominators S c mp := ⟨hmp0, by rw [← hC.m_eq]; exact hmdvd, hmgam⟩
  have hDnL : DnIsLeadCoeff S L c := dnIsLeadCoeff_of_isLeadingCoeffOfIrreducible S L c hDn (chart_centre_isAlgebraic hS hc)
  obtain ⟨eps, qx, nexp, rh, je, ee, P, heps, hrat, hRU⟩ :=
    towerChartIsRationalWithRoots S hSG D hC L hL hLL Cq hCq c Mv hMvΓ hR hDnL mp hmpOK ⟨ζ, hζ, hprim⟩
  have hu0 : c.normalizedCoord p ≠ 0 := fun h0 => hu2 (by rw [hwdef, h0, map_zero, mul_zero])
  exact isSlicingWitness_of_towerCoordinate hok.isValid hSG hC L hL Cq hCq c Mv hMvΓ hR eps mp qx nexp rh je ee P heps hrat hRU
    X 0 hh htt γ hγL hlam p huJ hu0 hcen hunit

end Foliation.AllRanks.Local.LieAlgebroid
