import Foliation.AllRanks.Local.GradedData.DerivationFrameExpansion

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal Curves.Local.Derivations Curves.Local.BoundedCase CoordinateDerivation Foliation.Statement
open StrictHenselianSetting
open CodimOne.CurvesInputs
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

section Gens
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hD5 : ChartScaledHenselizationIsRegular S)
include hS hL1 hDer h7 hD5

variable {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hMG : ∀ i, M i ∈ divisibleValueGroup S.residueField)
  (hML : ∀ i, M i ∈ c.lattice)
include hc hMG hML

theorem isHenselizationAt_R : IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet :=
  (hD5 c hc M fun i => ⟨hMG i, hML i⟩).2.1

theorem derivation_mapsTo_R (W : Derivation k E E) (hRT : ∀ x ∈ S.chartRing c, W x ∈ S.chartScaledHenselization c M)
    (hω : ∀ j, W (S.scaledParam M j) ∈ S.chartScaledHenselization c M) : ∀ s ∈ S.chartScaledHenselization c M, W s ∈ S.chartScaledHenselization c M := by
  refine derivation_mem_of_generators_of_isHenselizationAt (isHenselizationAt_R hS hL1 hDer h7 hD5 hc hMG hML)
    (Set.union_subset (DerivationFormula.chartRing_subset_R c M) (by rintro _ ⟨j, rfl⟩; exact DerivationFormula.omega_mem_R c M j)) W ?_
  rintro x (hx | ⟨j, rfl⟩)
  · exact hRT x hx
  · exact hω j

theorem chartMonomialCoord_mem_chartRing (i : Fin S.frame.valueRank) : S.chartMonomialCoord c i ∈ S.chartRing c := by
  have h0 : c.monomial i ∈ c.stageRing 0 := Curves.Local.Derivations.subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)
  exact up_mem_chartRing hS hL1 h7 hc (TowerChart.R_monotone c (Nat.zero_le _) h0)

theorem mem_liftFieldAlgClosure_of_mem_chartRing {x : E} (hx : x ∈ S.chartRing c) : x ∈ S.liftFieldAlgClosure := hx.1

theorem scaledParamDerivation_mem_chartLogDerivations (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) : S.scaledParamDerivation M l ∈ S.chartLogDerivations c M := by
  refine ⟨derivation_mapsTo_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_), ?_⟩
  · rw [scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG l (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML hx)]; exact (S.chartScaledHenselization c M).zero_mem
  · rw [(scaledParamDerivation_spec hS hL1 hDer hMG l).2 j]; split_ifs
    · exact (S.chartScaledHenselization c M).one_mem
    · exact (S.chartScaledHenselization c M).zero_mem
  · rintro x (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by
        rw [scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG l (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML
          (chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML i)), mul_zero]⟩
    · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
      rw [(scaledParamDerivation_spec hS hL1 hDer hMG l).2 i, if_neg (fun h => by subst h; omega), mul_zero]

theorem omega_smul_scaledParamDerivation_mem_chartLogDerivations (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) : S.scaledParam M i • S.scaledParamDerivation M i ∈ S.chartLogDerivations c M := by
  have hD : ∀ s ∈ S.chartScaledHenselization c M, S.scaledParamDerivation M i s ∈ S.chartScaledHenselization c M := by
    refine derivation_mapsTo_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_)
    · rw [scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG i (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML hx)]; exact (S.chartScaledHenselization c M).zero_mem
    · rw [(scaledParamDerivation_spec hS hL1 hDer hMG i).2 j]; split_ifs
      · exact (S.chartScaledHenselization c M).one_mem
      · exact (S.chartScaledHenselization c M).zero_mem
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]; exact (S.chartScaledHenselization c M).mul_mem (DerivationFormula.omega_mem_R c M i) (hD s hs)
  · rintro x (⟨j, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨0, (S.chartScaledHenselization c M).zero_mem, by
        rw [Derivation.smul_apply, smul_eq_mul, scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG i (mem_liftFieldAlgClosure_of_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML
          (chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML j)), mul_zero, mul_zero]⟩
    · have hmem : (if i = j then (1 : E) else 0) ∈ S.chartScaledHenselization c M := by
        split_ifs
        · exact (S.chartScaledHenselization c M).one_mem
        · exact (S.chartScaledHenselization c M).zero_mem
      refine ⟨if i = j then 1 else 0, hmem, ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, (scaledParamDerivation_spec hS hL1 hDer hMG i).2 j]
      split_ifs with h
      · subst h; ring
      · ring

theorem xpowLift_smul_coordDerivationScaled_mem_chartLogDerivations {CT : ℝ} (hCT : CT ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks))
    (hθ : θ ∈ c.logDerivations) (hθv : ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow CT * derivationToFun (S.coordDerivation p) (h : Ω)) :
    S.liftedMonomial CT • S.coordDerivationScaled M p ∈ S.chartLogDerivations c M := by
  have hLJ := towerField_eq_Ka hS
  have hR_LJ : ∀ {a : Ω}, a ∈ c.stageRing S.extendedTower.numBlocks → a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun ha =>
    (((h7 S.extendedTower (tower_isTower hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha).1
  have hval : ∀ x (hx : x ∈ S.chartRing c), (S.liftedMonomial CT • S.coordDerivationScaled M p) x =
      S.residueEvalInv ((θ ⟨S.residueEval x, hR_LJ hx.2⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) := by
    intro x hx
    rw [Derivation.smul_apply, smul_eq_mul, (coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG p hx.1).1, hθv]
    have hxK : S.residueEval x ∈ algClosureInCompletion S.residueField := ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hx.1
    rw [up_mul hS hL1 ((frame_isMonomialFrame hS).valuePow_mem _ hCT) (by rw [derivationToFun_eq_apply _ hxK]; exact ((S.coordDerivation p) ⟨_, hxK⟩).2)]
    rfl
  refine ⟨derivation_mapsTo_R hS hL1 hDer h7 hD5 hc hMG hML _ (fun x hx => ?_) (fun j => ?_), ?_⟩
  · rw [hval x hx]
    exact DerivationFormula.chartRing_subset_R c M (up_mem_chartRing hS hL1 h7 hc (hθ.1 ⟨S.residueEval x, hR_LJ hx.2⟩ hx.2))
  · rw [Derivation.smul_apply, smul_eq_mul, (coordDerivationScaled_spec hS hL1 hDer hMG p).2 j, mul_zero]
    exact (S.chartScaledHenselization c M).zero_mem
  · rintro x (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
    · have hx := chartMonomialCoord_mem_chartRing hS hL1 hDer h7 hD5 hc hMG hML i
      rw [hval _ hx]
      have hev : S.residueEval (S.chartMonomialCoord c i) = c.monomial i := (xpowLift_mem_and_ev hS hL1 (hc.isBaseChart.exponent_mem i)).2
      obtain ⟨g, hg, he⟩ := hθ.2 i ⟨S.residueEval (S.chartMonomialCoord c i), hR_LJ hx.2⟩ hev
      have hgK : g ∈ algClosureInCompletion S.residueField := by rw [← hLJ]; exact hR_LJ hg
      refine ⟨S.residueEvalInv g, DerivationFormula.chartRing_subset_R c M (up_mem_chartRing hS hL1 h7 hc hg), ?_⟩
      rw [he, up_mul hS hL1 (show c.monomial i ∈ algClosureInCompletion S.residueField from (frame_isMonomialFrame hS).valuePow_mem _ (hc.isBaseChart.exponent_mem i)) hgK]
      rfl
    · refine ⟨0, (S.chartScaledHenselization c M).zero_mem, ?_⟩
      rw [Derivation.smul_apply, smul_eq_mul, (coordDerivationScaled_spec hS hL1 hDer hMG p).2 j, mul_zero, mul_zero]

end Gens

variable (S)

noncomputable def coeffRemainderOfDerivation (X : Derivation k E E) (p : S.CoordIndex) : E := Statement.derivCoordCoeff S X p - S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p))

noncomputable def remainderLogDerivSumOfDerivation (X : Derivation k E E) (M : Fin S.dim → ℝ) (i : Fin S.dim) : E :=
  ∑ p, coeffRemainderOfDerivation S X p * (xpowLogDerivRat S M p i : E)

noncomputable def leadingOmegaCoeffOfDerivation (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E) (M : Fin S.dim → ℝ) (i : Fin S.dim) : E :=
  if (i : ℕ) < S.numRoots then (S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (M i))) * S.scaledParam M i
  else S.liftedMonomial (-(M i)) * S.residueEvalInv (Statement.derivParamResidue S X i) +
    (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (M l' - M i) * Bco i l' * S.scaledParam M l' else 0) -
    S.residueEvalInv (Statement.monomialLogDerivative S X (M i)) * S.scaledParam M i

noncomputable def omegaCoeffRemainderOfDerivation (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E) (M : Fin S.dim → ℝ) (i : Fin S.dim) : E :=
  X (S.scaledParam M i) - leadingOmegaCoeffOfDerivation S X Bco M i

variable {S}

theorem principalPart_eq (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E) (M : Fin S.dim → ℝ) : principalPart S X Bco M =
    (∑ p : S.CoordIndex, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) • S.coordDerivationScaled M p) + ∑ i, leadingOmegaCoeffOfDerivation S X Bco M i • S.scaledParamDerivation M i := by
  unfold principalPart
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold leadingOmegaCoeffOfDerivation
  by_cases hi : (i : ℕ) < S.numRoots
  · rw [if_pos hi, if_pos hi, if_neg (not_le.2 hi), add_zero]
  · rw [if_neg hi, if_neg hi, if_pos (not_lt.1 hi), zero_add]

section Decomp
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem sub_principalPart_eq (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E) (M : Fin S.dim → ℝ)
    (hMG : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    X - principalPart S X Bco M =
      (∑ p, coeffRemainderOfDerivation S X p • S.coordDerivationScaled M p) + ∑ i, omegaCoeffRemainderOfDerivation S X Bco M i • S.scaledParamDerivation M i := by
  rw [principalPart_eq]
  nth_rewrite 1 [derivation_eq_frameExpansion hS hL1 hDer X hMG]
  unfold coeffRemainderOfDerivation omegaCoeffRemainderOfDerivation
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end Decomp

section Coef
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hMG : ∀ i, M i ∈ divisibleValueGroup S.residueField)
include hS hL1 hDer hMG

theorem kq_spec (p : S.CoordIndex) (i : Fin S.dim) :
    derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i)) = (xpowLogDerivRat S M p i : Ω) * S.frame.valuePow (M i) := by
  have : CharZero k := hS.charZero
  have hex := exists_rat_derivationToFun_xpow (S.coordDerivation p) (frame_isMonomialFrame hS) (coordDerivation_isDualCoordinateDerivation hS p).onMonomialCoords (hMG i)
  unfold xpowLogDerivRat; rw [dif_pos hex]; exact hex.choose_spec

theorem coordDerivationScaled_xpowLift (p : S.CoordIndex) (i : Fin S.dim) :
    S.coordDerivationScaled M p (S.liftedMonomial (M i)) = (xpowLogDerivRat S M p i : E) * S.liftedMonomial (M i) := by
  obtain ⟨hXF, hXe⟩ := xpowLift_mem_and_ev hS hL1 (hMG i)
  rw [(coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG p hXF).1, hXe, kq_spec hS hL1 hDer hMG,
    up_mul hS hL1 (ratCast_mem_Ka (S := S) _) ((frame_isMonomialFrame hS).valuePow_mem _ (hMG i)), up_ratCast hS hL1]
  rfl

theorem derivation_apply_xpowLift (X : Derivation k E E) (i : Fin S.dim) :
    X (S.liftedMonomial (M i)) = (∑ p, Statement.derivCoordCoeff S X p * (xpowLogDerivRat S M p i : E)) * S.liftedMonomial (M i) := by
  conv_lhs => rw [derivation_eq_frameExpansion hS hL1 hDer X hMG]
  rw [Derivation.add_apply, Curves.Local.Derivations.derivation_finset_sum_apply, Curves.Local.Derivations.derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have h2 : ∑ j, X (S.scaledParam M j) * S.scaledParamDerivation M j (S.liftedMonomial (M i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [scaledParamDerivation_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG j (xpowLift_mem_and_ev hS hL1 (hMG i)).1, mul_zero]
  rw [h2, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coordDerivationScaled_xpowLift hS hL1 hDer hMG]; ring

theorem up_monomialLogDerivative (X : Derivation k E E) (hX : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) (i : Fin S.dim) :
    S.residueEvalInv (Statement.monomialLogDerivative S X (M i)) = ∑ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) * (xpowLogDerivRat S M p i : E) := by
  have hxK : S.frame.valuePow (M i) ∈ algClosureInCompletion S.residueField := (frame_isMonomialFrame hS).valuePow_mem _ (hMG i)
  have hxne : S.frame.valuePow (M i) ≠ 0 := (frame_isMonomialFrame hS).valuePow_ne_zero _ (hMG i)
  have hfK : ∀ p, S.residueEval (Statement.derivCoordCoeff S X p) ∈ algClosureInCompletion S.residueField := fun p => ev_mem_Ka hS (hX p)
  have hell : Statement.monomialLogDerivative S X (M i) = ∑ p, S.residueEval (Statement.derivCoordCoeff S X p) * (xpowLogDerivRat S M p i : Ω) := by
    unfold Statement.monomialLogDerivative
    rw [div_eq_iff hxne, derivationToFun_eq_apply _ hxK]
    unfold Statement.residueDerivation
    rw [Curves.Local.Derivations.derivation_finset_sum_apply]
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coe_toAlgClosureInCompletion_of_mem (hfK p), ← derivationToFun_eq_apply _ hxK, kq_spec hS hL1 hDer hMG]; ring
  rw [hell, up_sum hS hL1 _ _ (fun p _ => (algClosureInCompletion S.residueField).mul_mem (hfK p) (ratCast_mem_Ka _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [up_mul hS hL1 (hfK p) (ratCast_mem_Ka _), up_ratCast hS hL1]

theorem boundary_eq_xpowLift_mul_omega (i : Fin S.dim) : S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
  unfold scaledParam; field_simp [xpowLift_ne_zero hS hL1 (hMG i)]

theorem derivation_apply_omega (X : Derivation k E E) (i : Fin S.dim) :
    X (S.scaledParam M i) = X (S.regularParams i) / S.liftedMonomial (M i) - S.scaledParam M i * ∑ p, Statement.derivCoordCoeff S X p * (xpowLogDerivRat S M p i : E) := by
  have hXne := xpowLift_ne_zero hS hL1 (hMG i)
  have h := congrArg X (boundary_eq_xpowLift_mul_omega hS hL1 hDer hMG i)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivation_apply_xpowLift hS hL1 hDer hMG] at h
  rw [eq_sub_iff_add_eq, eq_div_iff hXne, h]
  ring

theorem remainderLogDerivSumOfDerivation_eq (X : Derivation k E E) (i : Fin S.dim) :
    remainderLogDerivSumOfDerivation S X M i = (∑ p, Statement.derivCoordCoeff S X p * (xpowLogDerivRat S M p i : E)) - ∑ p, S.residueEvalInv (S.residueEval (Statement.derivCoordCoeff S X p)) * (xpowLogDerivRat S M p i : E) := by
  unfold remainderLogDerivSumOfDerivation coeffRemainderOfDerivation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem derivation_apply_boundary (X : Derivation k E E) (i : Fin S.dim) : X (S.regularParams i) = Statement.derivParamLogCoeff S X i * S.regularParams i := by
  unfold Statement.derivParamLogCoeff
  by_cases h : S.regularParams i = 0
  · rw [h, map_zero, mul_zero]
  · rw [div_mul_cancel₀ _ h]

theorem omegaCoeffRemainderOfDerivation_of_lt (X : Derivation k E E) (hX : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) {fpc : S.CoordIndex → Fin S.dim → E}
    {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E} {elll : Fin S.dim → Fin S.dim → Fin S.dim → E}
    (hE : HasCoefficientExpansions S X fpc aij Bco eli elll) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) :
    omegaCoeffRemainderOfDerivation S X Bco M i = S.scaledParam M i * ((∑ j, S.regularParams j * aij i j) - remainderLogDerivSumOfDerivation S X M i) := by
  have hXne := xpowLift_ne_zero hS hL1 (hMG i)
  unfold omegaCoeffRemainderOfDerivation leadingOmegaCoeffOfDerivation
  rw [if_pos hi, derivation_apply_omega hS hL1 hDer hMG, derivation_apply_boundary hS hL1 hDer hMG, hE.2.1 i hi, remainderLogDerivSumOfDerivation_eq hS hL1 hDer hMG,
    up_monomialLogDerivative hS hL1 hDer hMG X hX, boundary_eq_xpowLift_mul_omega hS hL1 hDer hMG i]
  field_simp
  ring

theorem boundary_div_xpowLift (j i : Fin S.dim) : S.regularParams j / S.liftedMonomial (M i) = S.liftedMonomial (M j - M i) * S.scaledParam M j := by
  rw [xpowLift_sub hS hL1 (hMG j) (hMG i), boundary_eq_xpowLift_mul_omega hS hL1 hDer hMG j]
  field_simp [xpowLift_ne_zero hS hL1 (hMG i)]

theorem boundary_mul_boundary_div_xpowLift (j j' i : Fin S.dim) :
    S.regularParams j * S.regularParams j' / S.liftedMonomial (M i) = S.liftedMonomial (M j + M j' - M i) * (S.scaledParam M j * S.scaledParam M j') := by
  rw [xpowLift_sub hS hL1 (add_mem (hMG j) (hMG j')) (hMG i), xpowLift_add hS hL1 (hMG j) (hMG j'),
    boundary_eq_xpowLift_mul_omega hS hL1 hDer hMG j, boundary_eq_xpowLift_mul_omega hS hL1 hDer hMG j']
  field_simp [xpowLift_ne_zero hS hL1 (hMG i)]

theorem omegaCoeffRemainderOfDerivation_of_ge (X : Derivation k E E) (hX : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization) {fpc : S.CoordIndex → Fin S.dim → E}
    {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E} {elll : Fin S.dim → Fin S.dim → Fin S.dim → E}
    (hE : HasCoefficientExpansions S X fpc aij Bco eli elll) (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) :
    omegaCoeffRemainderOfDerivation S X Bco M l = (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.liftedMonomial (M i - M l) * S.scaledParam M i * eli l i else 0) +
      (∑ l' : Fin S.dim, ∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
        S.liftedMonomial (M l' + M l'' - M l) * (S.scaledParam M l' * S.scaledParam M l'') * elll l l' l'' else 0) -
      S.scaledParam M l * remainderLogDerivSumOfDerivation S X M l := by
  have hXne := xpowLift_ne_zero hS hL1 (hMG l)
  unfold omegaCoeffRemainderOfDerivation leadingOmegaCoeffOfDerivation
  rw [if_neg (not_lt.2 hl), derivation_apply_omega hS hL1 hDer hMG, show X (S.regularParams l) = Statement.derivParam S X l from rfl, hE.2.2.1 l hl,
    remainderLogDerivSumOfDerivation_eq hS hL1 hDer hMG, up_monomialLogDerivative hS hL1 hDer hMG X hX]
  rw [add_div, add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
  have e1 : ∀ l' : Fin S.dim, (if S.numRoots ≤ (l' : ℕ) then Bco l l' * S.regularParams l' else 0) / S.liftedMonomial (M l) =
      if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (M l' - M l) * Bco l l' * S.scaledParam M l' else 0 := by
    intro l'; split_ifs
    · rw [mul_div_assoc, boundary_div_xpowLift hS hL1 hDer hMG]; ring
    · rw [zero_div]
  have e2 : ∀ i : Fin S.dim, (if (i : ℕ) < S.numRoots then S.regularParams i * eli l i else 0) / S.liftedMonomial (M l) =
      if (i : ℕ) < S.numRoots then S.liftedMonomial (M i - M l) * S.scaledParam M i * eli l i else 0 := by
    intro i; split_ifs
    · rw [mul_comm, mul_div_assoc, boundary_div_xpowLift hS hL1 hDer hMG]; ring
    · rw [zero_div]
  have e3 : ∀ l' : Fin S.dim, (∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
      S.regularParams l' * S.regularParams l'' * elll l l' l'' else 0) / S.liftedMonomial (M l) =
      ∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
        S.liftedMonomial (M l' + M l'' - M l) * (S.scaledParam M l' * S.scaledParam M l'') * elll l l' l'' else 0 := by
    intro l'
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l'' _ => ?_
    split_ifs
    · rw [mul_comm, mul_div_assoc, boundary_mul_boundary_div_xpowLift hS hL1 hDer hMG]; ring
    · rw [zero_div]
  simp only [e1, e2, e3]
  rw [xpowLift_neg hS hL1 (hMG l)]
  field_simp
  ring

end Coef

end Foliation.AllRanks.Local.GradedData
