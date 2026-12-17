import Foliation.Curves.Local.BoundedCase.CaseRequirements
import Foliation.Curves.Local.Derivations.ChartCoordinates
import Foliation.Curves.Local.ThickTowers.ChartLevelCoordinates
import Foliation.Curves.Local.NormalModule.MonomialPowersInCharts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D)

structure IsGoodSetup : Prop where
  isAdapted : IsAdaptedTower U.adaptedTower
  isStdDer : RestrictsToNonzeroDerivation K D
  isNormalised : IsNormalised F D
  bddKa : IsBoundedDerivation D
  isStandard : U.denseData.IsStandard
  denseCard_pos : 0 < U.denseCard
  isCBound : U.denseData.IsCoeffBound U.coeffValBound
  neg_coeffValBound_le_nu_denseBlock : ∀ l, ((-U.coeffValBound : ℝ) : EReal) ≤ addVal (U.denseBlock l)
  evalBound_mem_divisibleValueGroup : U.evalBound ∈ divisibleValueGroup K
  two_mul_coeffValBound_add_flatEtaReal_le_evalBound : 2 * U.coeffValBound + U.flatEtaReal ≤ U.evalBound
  patternStep_mem_divisibleValueGroup : U.patternStep ∈ divisibleValueGroup K
  patternStep_le_newtonSlopeOfCoeffs : (U.patternStep : EReal) ≤ newtonSlopeOfCoeffs U.α
  hΛ : ∀ i q, ((gapBound U.denseCard U.patternStep : ℝ) : EReal) < addVal (U.denseData.connectionEntry i q - NormalModule.companion U.α i q)
  residueField_eq_adjoin_flatResidueGenerators : U.flatChart.residueField = IntermediateField.adjoin k (Set.range F.residueCoord ∪ (U.flatResidueGenerators : Set Ω))
  hρ7 : ∀ zd : BlockData Ω U.denseCard, U.denseData.IsValidDenseData zd → U.ρ7 < U.denseData.minDenseExponent zd →
    ∃ c : TowerChart F U.denseData.towerSnocDense, U.denseData.IsAdmissibleChart U.coeffValBound U.coeffValBound zd c
  isC4Tower : IsMaxThickTowerWithDenseBlock K F U.adaptedTower.tower U.denseBlock (U.adaptedTower.tower.snoc U.denseBlock)
  isInfiniteBreadthBlock_holds : U.denseData.IsInfiniteBreadthBlock

def rhoPattern (M : ℝ) (i : Fin U.denseCard) : ℝ := M + (i : ℕ) * U.patternStep

noncomputable def thickThreshold : ℝ :=
  max (U.ρ7 + U.denseCard * |U.patternStep|) (U.adaptedTower.φ + U.adaptedTower.τ + 1 + U.coeffValBound + U.flatEtaReal + U.denseCard * |U.patternStep|)

noncomputable def caseThreshold : ℝ :=
  3 * |U.evalBound| + 3 * |U.coeffValBound| + |U.flatEtaReal| + 4 * (U.denseCard + 1) * |U.patternStep| + |U.adaptedTower.φ| + 3

end BoundedCaseChoices

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D)

theorem data_trdeg_eq_n : U.denseData.trdeg = U.denseCard := rfl

theorem rhoPattern_ge (M : ℝ) (i : Fin U.denseCard) : M - U.denseCard * |U.patternStep| ≤ U.rhoPattern M i := by
  unfold rhoPattern
  have hi : ((i : ℕ) : ℝ) ≤ U.denseCard := by exact_mod_cast i.isLt.le
  have h1 : -(((i : ℕ) : ℝ) * |U.patternStep|) ≤ ((i : ℕ) : ℝ) * U.patternStep := by
    have := neg_abs_le U.patternStep
    nlinarith [abs_nonneg U.patternStep, (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))]
  nlinarith [abs_nonneg U.patternStep]

theorem rhoPattern_le (M : ℝ) (i : Fin U.denseCard) : U.rhoPattern M i ≤ M + U.denseCard * |U.patternStep| := by
  unfold rhoPattern
  have hi : ((i : ℕ) : ℝ) ≤ U.denseCard := by exact_mod_cast i.isLt.le
  have h1 : ((i : ℕ) : ℝ) * U.patternStep ≤ ((i : ℕ) : ℝ) * |U.patternStep| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
  nlinarith [abs_nonneg U.patternStep]

theorem rhoPattern_mem_divisibleValueGroup {M : ℝ} (hM : M ∈ divisibleValueGroup K) (hs0 : U.patternStep ∈ divisibleValueGroup K) (i : Fin U.denseCard) :
    U.rhoPattern M i ∈ divisibleValueGroup K := by
  unfold rhoPattern
  refine add_mem hM ?_
  have := NormalModule.natCast_mul_mem_divisibleValueGroup hs0 (i : ℕ)
  exact this

theorem exists_rhoMin_eq_rho (hn : 0 < U.denseCard) (zd : BlockData Ω U.denseCard) : ∃ l, U.denseData.minDenseExponent zd = zd.radius l := by
  classical
  have hc2 : 0 < U.denseData.trdeg := hn
  unfold DenseBlockData.minDenseExponent
  rw [dif_pos hc2]
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, hc2⟩, Finset.mem_univ _⟩ zd.radius
  exact ⟨l, hl⟩

theorem rhoMin_le_rho (hn : 0 < U.denseCard) (zd : BlockData Ω U.denseCard) (q : Fin U.denseCard) : U.denseData.minDenseExponent zd ≤ zd.radius q := by
  classical
  have hc2 : 0 < U.denseData.trdeg := hn
  unfold DenseBlockData.minDenseExponent
  rw [dif_pos hc2]
  exact Finset.inf'_le _ (Finset.mem_univ q)

theorem rhoPattern_lower_le_rhoMin (hn : 0 < U.denseCard) {M : ℝ} {zd : BlockData Ω U.denseCard} (hpat : zd.radius = U.rhoPattern M) :
    M - U.denseCard * |U.patternStep| ≤ U.denseData.minDenseExponent zd := by
  obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
  rw [hl, hpat]; exact U.rhoPattern_ge M l

theorem mz_of_rhoPattern (hn : 0 < U.denseCard) {M : ℝ} {zd : BlockData Ω U.denseCard} (hpat : zd.radius = U.rhoPattern M) : U.patternStart zd = M := by
  unfold patternStart; rw [dif_pos hn, hpat]; simp [rhoPattern]

end BoundedCaseChoices

theorem norm_xpow_eq_exp (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) :=
  ThickTowers.norm_xpow hF hγ

theorem norm_eq_exp_neg_addValReal {a : Ω} (ha : a ≠ 0) : ‖a‖ = Real.exp (-addValReal a) := ThickTowers.norm_eq_exp_addValReal ha

theorem xpow_zero_eq_one (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := xpow_zero hF

theorem norm_monomial_normalised_eq_one (hF : F.IsMonomialFrame) {h : Ω} (h0 : h ≠ 0) (hg : addValReal h ∈ divisibleValueGroup K) :
    ‖F.valuePow (-addValReal h) * h‖ = 1 ∧ ‖F.valuePow (addValReal h) * h⁻¹‖ = 1 := by
  constructor
  · rw [norm_mul, norm_xpow_eq_exp hF (neg_mem hg), norm_eq_exp_neg_addValReal h0, ← Real.exp_add]; simp
  · rw [norm_mul, norm_xpow_eq_exp hF hg, norm_inv, norm_eq_exp_neg_addValReal h0, ← Real.exp_neg, ← Real.exp_add]; simp

theorem residueInKappa_mem_residueCoordAlgClosure (a : Ω) : residueInKappa F a ∈ residueCoordAlgClosure F := by
  classical
  unfold residueInKappa
  split_ifs with h
  · exact h.choose_spec.1
  · exact zero_mem _

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D)

section Mem
variable (zd : BlockData Ω U.denseCard)

theorem u_mem_ringRequirements (p : U.adaptedTower.tower.Index) : U.flatChart.normalizedCoord p ∈ U.ringRequirements zd := by
  simp only [ringRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p, rfl⟩)))

theorem xpow_Cl_mul_mem_ringRequirements (l : Fin U.denseCard) : F.valuePow (U.integralityExponent zd l) * zd.center l ∈ U.ringRequirements zd := by
  simp only [ringRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))

theorem xpow_C_mul_mem_ringRequirements (l : Fin U.denseCard) : F.valuePow U.coeffValBound * zd.center l ∈ U.ringRequirements zd := by
  simp only [ringRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))

theorem mem_ringRequirements_of_mem_monomialUnitPair_Gz (i : Fin U.denseCard) {x : Ω} (hx : x ∈ monomialUnitPair F (U.scaledGCoeff zd i)) : x ∈ U.ringRequirements zd := by
  simp only [ringRequirements, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, hx⟩)

theorem mem_ringRequirements_of_mem_monomialUnitPair_Hz (i q : Fin U.denseCard) {x : Ω} (hx : x ∈ monomialUnitPair F (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) :
    x ∈ U.ringRequirements zd := by
  simp only [ringRequirements, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨(i, q), hx⟩

theorem xpow_neg_addValReal_mul_mem_monomialUnitPair {h : Ω} (h0 : h ≠ 0) : F.valuePow (-addValReal h) * h ∈ monomialUnitPair F h := by
  simp only [monomialUnitPair, h0, if_false, Finset.mem_insert, Finset.mem_singleton, true_or]

theorem xpow_addValReal_mul_inv_mem_monomialUnitPair {h : Ω} (h0 : h ≠ 0) : F.valuePow (addValReal h) * h⁻¹ ∈ monomialUnitPair F h := by
  simp only [monomialUnitPair, h0, if_false, Finset.mem_insert, Finset.mem_singleton, or_true]

theorem mem_residueRequirements_of_mem_Sflat {x : Ω} (hx : x ∈ U.flatResidueGenerators) : x ∈ U.residueRequirements zd := by
  simp only [residueRequirements, Finset.mem_union]; exact Or.inl hx

theorem hbz_mem_residueRequirements (i q : Fin U.denseCard) : U.residueHMatrix zd i q ∈ U.residueRequirements zd := by
  simp only [residueRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(i, q), rfl⟩

variable (g : ℝ) (d : U.adaptedTower.tower.Index → Ω × ℝ)

theorem gam_mem_latticeRequirements (i : Fin F.valueRank) : U.flatChart.exponent i ∈ U.latticeRequirements zd g d := by
  simp only [latticeRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))

theorem rho_mem_latticeRequirements (l : Fin U.denseCard) : zd.radius l ∈ U.latticeRequirements zd g d := by
  simp only [latticeRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩)))

theorem mem_latticeRequirements_of_mem_constants {e : ℝ}
    (he : e ∈ ({U.denseData.minDenseExponent zd, U.coeffValBound, U.evalBound, g, |U.patternStep|, U.nStarOfAssignment zd d, U.evalBound - 2 * U.coeffValBound - U.rhoExcess d} : Finset ℝ)) :
    e ∈ U.latticeRequirements zd g d := by
  simp only [latticeRequirements, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr he))

theorem addValReal_Gz_mem_latticeRequirements (i : Fin U.denseCard) : addValReal (U.scaledGCoeff zd i) ∈ U.latticeRequirements zd g d := by
  simp only [latticeRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

theorem addValReal_Hz_sub_Hbz_mem_latticeRequirements (i q : Fin U.denseCard) : addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) ∈ U.latticeRequirements zd g d := by
  simp only [latticeRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(i, q), rfl⟩

variable (cs : ExponentCase) (γT : ℝ)

theorem rho_sub_rhoMin_mem_positiveExponentRequirements (q : Fin U.denseCard) : zd.radius q - U.denseData.minDenseExponent zd ∈ U.positiveExponentRequirements cs zd γT g d := by
  have hw : ∃ a, zd.radius a - U.denseData.minDenseExponent zd = zd.radius q - U.denseData.minDenseExponent zd := ⟨q, rfl⟩
  simp only [positiveExponentRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem mem_positiveExponentRequirements_of_mem_constants {e : ℝ} (he : e ∈ ({U.coeffValBound, |U.patternStep|, U.evalBound - 2 * U.coeffValBound - U.rhoExcess d} : Finset ℝ)) :
    e ∈ U.positiveExponentRequirements cs zd γT g d := by
  simp only [positiveExponentRequirements, Finset.mem_union]
  tauto

theorem cl_mem_positiveExponentRequirements (l : Fin U.denseCard) : U.integralityExponent zd l ∈ U.positiveExponentRequirements cs zd γT g d := by
  have hw : ∃ a, U.integralityExponent zd a = U.integralityExponent zd l := ⟨l, rfl⟩
  simp only [positiveExponentRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem abs_addValReal_Gz_mem_positiveExponentRequirements (i : Fin U.denseCard) : |addValReal (U.scaledGCoeff zd i)| ∈ U.positiveExponentRequirements cs zd γT g d := by
  have hw : ∃ a, |addValReal (U.scaledGCoeff zd a)| = |addValReal (U.scaledGCoeff zd i)| := ⟨i, rfl⟩
  simp only [positiveExponentRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem abs_addValReal_Hz_sub_Hbz_mem_positiveExponentRequirements (i q : Fin U.denseCard) : |addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)| ∈ U.positiveExponentRequirements cs zd γT g d := by
  have hw : ∃ a : Fin U.denseCard × Fin U.denseCard, |addValReal (U.scaledHCoeff zd a.1 a.2 - U.residueHMatrix zd a.1 a.2)| =
      |addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)| := ⟨(i, q), rfl⟩
  simp only [positiveExponentRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem mem_positiveExponentRequirements_of_mem_caseExponents {e : ℝ} (he : e ∈ caseExponents cs (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound (U.rhoExcess d)
    (U.nStarOfAssignment zd d) U.patternStep U.adaptedTower.φ γT g) : e ∈ U.positiveExponentRequirements cs zd γT g d := by
  simp only [positiveExponentRequirements, Finset.mem_union]
  exact Or.inr he

end Mem

theorem xpow_C_mul_mem_top_of_mem_coeffDerivativeSet {h : Ω} (hh : h ∈ U.denseData.coeffDerivativeSet) : F.valuePow U.coeffValBound * h ∈ U.topLevelRequirements := by
  simp only [topLevelRequirements, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨h, (U.mem_coeffDerivativeSet_finset_iff).2 hh, rfl⟩

theorem ax_mem_top (i : Fin F.valueRank) : U.denseData.frameLogDerivative i ∈ U.topLevelRequirements := by
  simp only [topLevelRequirements, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, rfl⟩

end BoundedCaseChoices

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D)

structure CaseChartProperties (cs : ExponentCase) (gamOf : ℝ → ℝ) (M : ℝ) (zd : BlockData Ω U.denseCard) (γ : ℝ)
    (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) : Prop where
  admissible : U.denseData.IsAdmissibleChart U.coeffValBound U.coeffValBound zd c
  σ0 : 0 ≤ U.denseData.thickExponentDefect c
  σle : U.denseData.thickExponentDefect c ≤ U.flatEtaReal
  xpow_abs_patternStep_mem_R : F.valuePow |U.patternStep| ∈ c.stageRing 0
  thresholdExponent_mem_Lat : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ c.lattice
  evalBound_mem_lat : U.evalBound ∈ c.lattice
  xpow_evalBound_sub_mem_R : F.valuePow (U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c) ∈ c.stageRing 0
  xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents : ∀ e ∈ caseExponents cs (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c)
                                                       (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (gamOf γ),
                                                     e ∈ divisibleValueGroup K → 0 < e → F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)
  gam_mem_Lat : gamOf γ ∈ divisibleValueGroup K → gamOf γ ∈ c.lattice
  residueHMatrix_mem_kap : ∀ i q, U.residueHMatrix zd i q ∈ c.residueField
  scaledGCoeff_monoUnit : ∀ i, U.scaledGCoeff zd i ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks → U.scaledGCoeff zd i ≠ 0 →
    c.restrict.IsMonomialTimesUnit U.adaptedTower.tower.numBlocks (addValReal (U.scaledGCoeff zd i)) (U.scaledGCoeff zd i)
  scaledHCoeff_sub_residueHMatrix_monoUnit : ∀ i q, U.scaledHCoeff zd i q - U.residueHMatrix zd i q ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks → U.scaledHCoeff zd i q - U.residueHMatrix zd i q ≠ 0 →
    c.restrict.IsMonomialTimesUnit U.adaptedTower.tower.numBlocks (addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)) (U.scaledHCoeff zd i q - U.residueHMatrix zd i q)
  ax_mem_R : ∀ i, U.denseData.frameLogDerivative i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks

variable {U}

theorem xpow_mem_R_zero_of_nonneg {c : TowerChart F U.adaptedTower.tower} {e : ℝ} (hF : F.IsMonomialFrame) (he : 0 ≤ e)
    (hpos : 0 < e → F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) : F.valuePow e ∈ c.stageRing 0 := by
  rcases he.lt_or_eq with h | h
  · exact (hpos h).1
  · rw [← h, xpow_zero_eq_one hF]; exact one_mem _

theorem caseChartProperties (I : DenseCaseInputs K F) (hU : U.IsGoodSetup) (cs : ExponentCase) (gamOf : ℝ → ℝ) {M : ℝ} (hMg : M ∈ divisibleValueGroup K)
    (hM : U.caseThreshold < M) {zd : BlockData Ω U.denseCard} (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd)
    (hpat : zd.radius = U.rhoPattern M) {c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)} (hc : c.IsTowerChart) (hcl : c.lastBlockData = zd)
    (γ : ℝ) (hown : (U.caseRules cs gamOf zd γ).Meets c.restrict)
    (htop : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) : U.CaseChartProperties cs gamOf M zd γ c := by
  classical
  have hF := I.standing.2
  have hn := hU.denseCard_pos
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hRf : U.flatChart.IsTowerChart := hU.isStandard.flatChart_isChart
  have hσd : U.rhoExcess c.restrict.dataPairs = U.denseData.thickExponentDefect c := rfl
  have hMz : U.patternStart zd = M := U.mz_of_rhoPattern hn hpat
  have hNS : U.nStarOfAssignment zd c.restrict.dataPairs = U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) := by
    unfold nStarOfAssignment; rw [hMz, hσd]
  have hLJ0 : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := fun γ hγ =>
    (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT 0 U.adaptedTower.tower.numBlocks (Nat.zero_le _)).1 (I.c1Basic.1 γ hγ)
  have hρmin : U.denseData.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
    rw [hl]; exact (hzd l).2.1
  have hρminM := U.rhoPattern_lower_le_rhoMin hn hpat
  have hCg : U.coeffValBound ∈ divisibleValueGroup K := hU.isCBound.1
  have hC0 : 0 ≤ U.coeffValBound := hU.isCBound.2.1
  have hthr : U.caseThreshold < M := hM
  unfold caseThreshold at hthr
  have habs1 := abs_nonneg U.evalBound
  have habs2 := abs_nonneg U.coeffValBound
  have habs3 := abs_nonneg U.flatEtaReal
  have habs4 := abs_nonneg U.patternStep
  have habs5 := abs_nonneg U.adaptedTower.φ
  have hnn : (0 : ℝ) ≤ U.denseCard := Nat.cast_nonneg _
  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd (gamOf γ)) (U.positiveExponentRequirements cs zd γ (gamOf γ))).Meets
      c.restrict := hown
  have hE : ∀ e ∈ U.latticeRequirements zd (gamOf γ) c.restrict.dataPairs, e ∈ divisibleValueGroup K → e ∈ c.lattice := fun e he hg =>
    rulesOfLists_meets_mem_lattice hown' he hg
  have hR0 : c.restrict.stageRing 0 = c.stageRing 0 := c.restrict_R_of_le 0 (Nat.zero_le _)
  have hEp : ∀ e ∈ U.positiveExponentRequirements cs zd γ (gamOf γ) c.restrict.dataPairs, e ∈ divisibleValueGroup K → 0 < e → F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    intro e he hg hp
    have := rulesOfLists_meets_xpow_mem_maxIdeal hown' he hg hp
    rw [hR0] at this; exact this
  have hEp' : ∀ e ∈ U.positiveExponentRequirements cs zd γ (gamOf γ) c.restrict.dataPairs, e ∈ divisibleValueGroup K → 0 ≤ e → F.valuePow e ∈ c.stageRing 0 := by
    intro e he hg h0
    have := xpow_mem_R_zero_of_nonneg (c := c.restrict) hF h0 (fun hp => rulesOfLists_meets_xpow_mem_maxIdeal hown' he hg hp)
    rw [hR0] at this; exact this
  have hRJ : ∀ x ∈ U.ringRequirements zd, x ∈ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) → x ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks := fun x hx hO =>
    rulesOfLists_meets_mem_ring hown' hx hO

  have hxC : F.valuePow U.coeffValBound ∈ c.stageRing 0 := hEp' U.coeffValBound (U.mem_positiveExponentRequirements_of_mem_constants zd _ _ cs γ (by simp)) hCg hC0
  have hadm : U.denseData.IsAdmissibleChart U.coeffValBound U.coeffValBound zd c := by
    refine ⟨hc, hcl, fun p => ?_, ?_, ?_, fun l => ?_, fun h hh => ?_, fun q => ?_, hxC, ?_⟩
    · exact hRJ _ (U.u_mem_ringRequirements zd p) ⟨u_mem_L_top I.standing hT hRf p, (TowerChart.norm_u_lt_one U.flatChart hF hRf p).le⟩
    · refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨i, rfl⟩
      exact hE _ (U.gam_mem_latticeRequirements zd _ _ i) (hRf.isBaseChart.exponent_mem i)
    · show U.flatChart.residueField ≤ c.residueField
      rw [hU.residueField_eq_adjoin_flatResidueGenerators]
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro x (⟨j, rfl⟩ | hx)
      · obtain ⟨S', hS'⟩ := hc.isBaseChart.residueField_fg
        show F.residueCoord j ∈ c.residueField
        rw [hS']; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
      · refine rulesOfLists_meets_mem_residue hown (U.mem_residueRequirements_of_mem_Sflat zd hx) ?_
        refine hRf.isBaseChart.residueField_le ?_
        rw [hU.residueField_eq_adjoin_flatResidueGenerators]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
    ·
      have hal : zd.center l ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := (hzd l).1
      refine hRJ _ (U.xpow_C_mul_mem_ringRequirements zd l) ⟨mul_mem (hLJ0 _ hCg) hal, ?_⟩
      have hρl : (0 : ℝ) ≤ zd.radius l := by
        rw [hpat]; have := U.rhoPattern_ge M l; nlinarith
      have h1 : ‖U.denseBlock l - zd.center l‖ ≤ 1 := by
        have := (coe_lt_nu_iff_norm_lt.mp (hzd l).2.2).le
        exact le_trans this (by rw [Real.exp_le_one_iff]; linarith)
      have h2 : ‖U.denseBlock l‖ ≤ Real.exp U.coeffValBound := by
        have := coe_le_nu_iff_norm_le.mp (hU.neg_coeffValBound_le_nu_denseBlock l); simpa using this
      have h3 : ‖zd.center l‖ ≤ Real.exp U.coeffValBound := by
        have : zd.center l = U.denseBlock l + -(U.denseBlock l - zd.center l) := by ring
        rw [this]
        refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h2 ?_)
        rw [norm_neg]
        refine le_trans h1 ?_
        exact Real.one_le_exp hC0
      rw [norm_mul, norm_xpow_eq_exp hF hCg]
      calc Real.exp (-U.coeffValBound) * ‖zd.center l‖ ≤ Real.exp (-U.coeffValBound) * Real.exp U.coeffValBound :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    · exact htop (U.xpow_C_mul_mem_top_of_mem_coeffDerivativeSet hh)
    · have hq := U.rhoMin_le_rho hn zd q
      have hg : zd.radius q - U.denseData.minDenseExponent zd ∈ divisibleValueGroup K := sub_mem (hzd q).2.1 hρmin
      exact hEp' _ (U.rho_sub_rhoMin_mem_positiveExponentRequirements zd _ _ cs γ q) hg (by linarith)
    · exact hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hρmin

  obtain ⟨⟨hσ0, hσle, -, -⟩, -, -⟩ := I.c3L3 U.denseData hU.isStandard hn U.coeffValBound U.coeffValBound zd c hU.isCBound (Or.inr rfl) hadm
  have hetaF : U.flatChart.totalGap ≠ ⊤ := eta_ne_top_of_thick hU.isC4Tower.1.2.1 U.flatChart
  have hσle' : U.denseData.thickExponentDefect c ≤ U.flatEtaReal := by
    unfold flatEtaReal
    have hbot : U.flatChart.totalGap ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hσle
    exact EReal.coe_le_coe_iff.mp (by rw [EReal.coe_toReal hetaF hbot]; exact hσle)
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hRf.isBlockData p.1 p.2).2.1
  have hCev0 : 0 ≤ U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c := by have := hU.two_mul_coeffValBound_add_flatEtaReal_le_evalBound; linarith
  refine ⟨hadm, hσ0, hσle', ?_, ?_, ?_, ?_, ?_, ?_, fun i q => ?_, fun i hG hG0 => ?_, fun i q hH hH0 => ?_,
    fun i => ?_⟩
  · exact hEp' _ (U.mem_positiveExponentRequirements_of_mem_constants zd _ _ cs γ (by simp)) (NormalModule.abs_mem_divisibleValueGroup hU.patternStep_mem_divisibleValueGroup) (abs_nonneg _)
  · refine hE _ (by rw [← hNS]; exact U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) ?_
    unfold DenseBlockData.thresholdExponent
    refine sub_mem (sub_mem (sub_mem hMg ?_) ?_) hσg
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup (NormalModule.abs_mem_divisibleValueGroup hU.patternStep_mem_divisibleValueGroup) (2 * U.denseData.trdeg)
      simpa [mul_assoc] using this
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2; simpa using this
  · exact hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hU.evalBound_mem_divisibleValueGroup
  · refine hEp' _ (by rw [← hσd]; exact U.mem_positiveExponentRequirements_of_mem_constants zd _ _ cs γ (by simp)) (sub_mem (sub_mem hU.evalBound_mem_divisibleValueGroup ?_) hσg) hCev0
    have := NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2; simpa using this
  · intro e he hg hp
    refine hEp e (U.mem_positiveExponentRequirements_of_mem_caseExponents zd _ _ cs γ ?_) hg hp
    rw [hσd, hNS]; exact he
  · intro hg; exact hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hg
  · exact rulesOfLists_meets_mem_residue hown (U.hbz_mem_residueRequirements zd i q) (residueInKappa_mem_residueCoordAlgClosure _)
  · have hvg : addValReal (U.scaledGCoeff zd i) ∈ divisibleValueGroup K := I.c1D1.1 _ hG0
    have hn1 := norm_monomial_normalised_eq_one hF hG0 hvg
    refine ⟨hG0, hE _ (U.addValReal_Gz_mem_latticeRequirements zd _ _ i) hvg, ?_, ?_, ?_⟩
    · exact hRJ _ (U.mem_ringRequirements_of_mem_monomialUnitPair_Gz zd i (xpow_neg_addValReal_mul_mem_monomialUnitPair hG0)) ⟨mul_mem (hLJ0 _ (neg_mem hvg)) hG, hn1.1.le⟩
    · exact hRJ _ (U.mem_ringRequirements_of_mem_monomialUnitPair_Gz zd i (xpow_addValReal_mul_inv_mem_monomialUnitPair hG0)) ⟨mul_mem (hLJ0 _ hvg) (inv_mem hG), hn1.2.le⟩
    · exact hEp' _ (U.abs_addValReal_Gz_mem_positiveExponentRequirements zd _ _ cs γ i) (NormalModule.abs_mem_divisibleValueGroup hvg) (abs_nonneg _)
  · have hvg : addValReal (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) ∈ divisibleValueGroup K := I.c1D1.1 _ hH0
    have hn1 := norm_monomial_normalised_eq_one hF hH0 hvg
    refine ⟨hH0, hE _ (U.addValReal_Hz_sub_Hbz_mem_latticeRequirements zd _ _ i q) hvg, ?_, ?_, ?_⟩
    · exact hRJ _ (U.mem_ringRequirements_of_mem_monomialUnitPair_Hz zd i q (xpow_neg_addValReal_mul_mem_monomialUnitPair hH0)) ⟨mul_mem (hLJ0 _ (neg_mem hvg)) hH, hn1.1.le⟩
    · exact hRJ _ (U.mem_ringRequirements_of_mem_monomialUnitPair_Hz zd i q (xpow_addValReal_mul_inv_mem_monomialUnitPair hH0)) ⟨mul_mem (hLJ0 _ hvg) (inv_mem hH), hn1.2.le⟩
    · exact hEp' _ (U.abs_addValReal_Hz_sub_Hbz_mem_positiveExponentRequirements zd _ _ cs γ i q) (NormalModule.abs_mem_divisibleValueGroup hvg) (abs_nonneg _)
  · exact htop (U.ax_mem_top i)

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
