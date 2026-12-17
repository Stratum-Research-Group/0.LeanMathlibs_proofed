import Foliation.Curves.Local.BoundedCase.ChartsOfExtendedTower
import Foliation.Curves.Local.BoundedCase.CaseExponentsPositive
import Foliation.Curves.Local.NormalModule.ResidueConnectionMatrix

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers BoundedCase
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section OwnR
variable {T : BlockTower Ω}

open Classical in

noncomputable def rulesOfLists (T : BlockTower Ω) (F : MonomialFrame K) (ReqJ csJ : Finset Ω)
    (E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ) : RequirementRules T :=
  ⟨fun j _ => if j = T.numBlocks then ReqJ.filter (· ∈ normLeOneIn (T.stageField F T.numBlocks)) else ∅,
    fun j d => if j = 0 then (E0 d).filter (· ∈ divisibleValueGroup K) else ∅,
    fun j d => if j = 0 then (Ep0 d).filter (fun e => e ∈ divisibleValueGroup K ∧ 0 < e) else ∅,
    fun j _ => if j = T.numBlocks then csJ.filter (· ∈ residueCoordAlgClosure F) else ∅⟩

theorem rulesOfLists_isAdmissible (ReqJ csJ : Finset Ω) (E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ) :
    (rulesOfLists T F ReqJ csJ E0 Ep0).IsAdmissible F := by
  classical
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d d' _; rfl
  · intro d d' hd
    by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => hd p (Nat.zero_le _)
      rw [this]
    · simp [rulesOfLists, hj]
  · intro d d' hd
    by_cases hj : j = 0
    · subst hj
      have : d = d' := funext fun p => hd p (Nat.zero_le _)
      rw [this]
    · simp [rulesOfLists, hj]
  · intro d d' _; rfl
  · intro j d x hx
    simp only [rulesOfLists] at hx
    split_ifs at hx with hj
    · subst hj; exact (Finset.mem_filter.mp hx).2
    · simp at hx
  · intro j d e he
    simp only [rulesOfLists] at he
    split_ifs at he with hj
    · exact (Finset.mem_filter.mp he).2
    · simp at he
  · intro j d e he
    simp only [rulesOfLists] at he
    split_ifs at he with hj
    · exact (Finset.mem_filter.mp he).2
    · simp at he
  · intro j d x hx
    simp only [rulesOfLists] at hx
    split_ifs at hx with hj
    · exact (Finset.mem_filter.mp hx).2
    · simp at hx

theorem gammaOnlyAtLevelZero_rulesOfLists {ReqJ csJ : Finset Ω} {E0 Ep0 : ℝ → (T.Index → Ω × ℝ) → Finset ℝ} :
    GammaOnlyAtLevelZero (fun γ => rulesOfLists T F ReqJ csJ (E0 γ) (Ep0 γ)) := by
  intro γ γ' j hj
  have hj0 : j ≠ 0 := by omega
  simp [rulesOfLists, hj0]

variable {ReqJ csJ : Finset Ω} {E0 Ep0 : (T.Index → Ω × ℝ) → Finset ℝ} {c : TowerChart F T}

theorem rulesOfLists_meets_mem_ring (h : (rulesOfLists T F ReqJ csJ E0 Ep0).Meets c) {x : Ω} (hx : x ∈ ReqJ)
    (hO : x ∈ normLeOneIn (T.stageField F T.numBlocks)) : x ∈ c.stageRing T.numBlocks := by
  classical
  have := (h T.numBlocks le_rfl).1
  simp only [rulesOfLists, if_true] at this
  exact this (Finset.mem_filter.mpr ⟨hx, hO⟩)

theorem rulesOfLists_meets_mem_lattice (h : (rulesOfLists T F ReqJ csJ E0 Ep0).Meets c) {e : ℝ} (he : e ∈ E0 c.dataPairs)
    (hg : e ∈ divisibleValueGroup K) : e ∈ c.lattice := by
  classical
  have := (h 0 (Nat.zero_le _)).2.1
  simp only [rulesOfLists, if_true] at this
  exact this e (Finset.mem_filter.mpr ⟨he, hg⟩)

theorem rulesOfLists_meets_xpow_mem_maxIdeal (h : (rulesOfLists T F ReqJ csJ E0 Ep0).Meets c) {e : ℝ} (he : e ∈ Ep0 c.dataPairs)
    (hg : e ∈ divisibleValueGroup K) (hpos : 0 < e) : F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) := by
  classical
  have := (h 0 (Nat.zero_le _)).2.2.1
  simp only [rulesOfLists, if_true] at this
  exact this e (Finset.mem_filter.mpr ⟨he, hg, hpos⟩)

theorem rulesOfLists_meets_mem_residue (h : (rulesOfLists T F ReqJ csJ E0 Ep0).Meets c) {x : Ω} (hx : x ∈ csJ)
    (hk : x ∈ residueCoordAlgClosure F) : x ∈ c.residueField := by
  classical
  have := (h T.numBlocks le_rfl).2.2.2
  simp only [rulesOfLists, if_true] at this
  exact this (Finset.mem_filter.mpr ⟨hx, hk⟩)

end OwnR

variable (K F) in

structure DenseCaseInputs : Prop where
  standing : IsStandardFramedSetup K F
  c1D1 : ValueGroupAndRankBounds K F
  c1Basic : TowerFieldsBasicFacts K F
  c1L1 : MonomialExpansionFacts K F
  c1L7 : ChartRingsRegularHenselisation K F
  c1L9 : ChartEvaluationProperties K F
  c1L10 : ChartDerivationLatticeBasis K F
  c1L11 : ChartTaylorEstimate K F
  c1L12 : ChartGoodPerturbationInvariance K F
  c1L15 : MaxThickTowerDerivationStructure K F
  c1D5mon : BaseMonomialMembership K F
  phiBaseFieldEqInfFrameCoeffs : PhiBaseFieldEqInfFrameCoeffs K F
  existsGoodChartOfAdaptedTower : ExistsGoodChartOfAdaptedTower K F
  existsChartDerivationMonomialMultiple : ExistsChartDerivationMonomialMultiple K F
  continuousExtensionOfBounded : ContinuousExtensionOfBounded K F
  c3L3 : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C Ca zd c, S.AdmissibleChartFrames C Ca zd c
  c3L4 : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C zd, S.DerivationDecomposition C zd
  c3L6 : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C zd, S.DhatGrowthBounds C zd
  c3L13 : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C Ca zd c, S.ApproxConnectionMatrixBounds C Ca zd c
  c3P5 : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C M s0 zd c, S.ZetaDerivativeLinearForm C M s0 zd c
  c3L14v : ∀ S : DenseBlockData F, S.ResidueConnectionBound
  c3D8mem : EvalLiesInTopField K F

variable (K F) in

structure BoundedCaseChoices (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) where
  adaptedTower : AdaptedTowerData F (continuousExtension D)
  denseCard : ℕ
  denseBlock : Fin denseCard → Ω
  flatChart : TowerChart F adaptedTower.tower
  coeffValBound : ℝ
  evalBound : ℝ
  patternStep : ℝ
  α : Fin denseCard → Ω
  flatResidueGenerators : Finset Ω
  ρ7 : ℝ

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D)

abbrev denseData : DenseBlockData F := ⟨D, U.adaptedTower.tower, U.denseCard, U.denseBlock, U.flatChart⟩

noncomputable def flatEtaReal : ℝ := U.flatChart.totalGap.toReal

noncomputable def patternStart (zd : BlockData Ω U.denseCard) : ℝ := if h : 0 < U.denseCard then zd.radius ⟨0, h⟩ else 0

noncomputable def rhoExcess (d : U.adaptedTower.tower.Index → Ω × ℝ) : ℝ := ∑ p, ((d p).2 - U.flatChart.radius p)

noncomputable def nStarOfAssignment (zd : BlockData Ω U.denseCard) (d : U.adaptedTower.tower.Index → Ω × ℝ) : ℝ :=
  U.denseData.thresholdExponent (U.patternStart zd) U.patternStep U.coeffValBound (U.rhoExcess d)

noncomputable def scaledGCoeff (zd : BlockData Ω U.denseCard) : Fin U.denseCard → Ω := U.denseData.normalizedEvalDerivative zd U.evalBound
noncomputable def scaledHCoeff (zd : BlockData Ω U.denseCard) : Fin U.denseCard → Fin U.denseCard → Ω := U.denseData.normalizedEvalConnection zd U.evalBound U.patternStep
noncomputable def residueHMatrix (zd : BlockData Ω U.denseCard) : Matrix (Fin U.denseCard) (Fin U.denseCard) Ω := U.denseData.residueConnectionMatrix zd U.evalBound U.patternStep

noncomputable def integralityExponent (zd : BlockData Ω U.denseCard) (l : Fin U.denseCard) : ℝ := max 0 (-addValReal (zd.center l))

open Classical in

noncomputable def monomialUnitPair (F : MonomialFrame K) (h : Ω) : Finset Ω :=
  if h = 0 then ∅ else {F.valuePow (-addValReal h) * h, F.valuePow (addValReal h) * h⁻¹}

open Classical in

noncomputable def ringRequirements (zd : BlockData Ω U.denseCard) : Finset Ω :=
  Finset.univ.image (fun p => U.flatChart.normalizedCoord p) ∪ Finset.univ.image (fun l => F.valuePow (U.integralityExponent zd l) * zd.center l) ∪
    Finset.univ.image (fun l => F.valuePow U.coeffValBound * zd.center l) ∪
    Finset.univ.biUnion (fun i => monomialUnitPair F (U.scaledGCoeff zd i)) ∪
    Finset.univ.biUnion (fun iq : Fin U.denseCard × Fin U.denseCard => monomialUnitPair F (U.scaledHCoeff zd iq.1 iq.2 - U.residueHMatrix zd iq.1 iq.2))

open Classical in

noncomputable def residueRequirements (zd : BlockData Ω U.denseCard) : Finset Ω :=
  U.flatResidueGenerators ∪ Finset.univ.image (fun iq : Fin U.denseCard × Fin U.denseCard => U.residueHMatrix zd iq.1 iq.2)

open Classical in

noncomputable def latticeRequirements (zd : BlockData Ω U.denseCard) (g : ℝ) (d : U.adaptedTower.tower.Index → Ω × ℝ) : Finset ℝ :=
  Finset.univ.image (fun i => U.flatChart.exponent i) ∪ Finset.univ.image zd.radius ∪
    {U.denseData.minDenseExponent zd, U.coeffValBound, U.evalBound, g, |U.patternStep|, U.nStarOfAssignment zd d, U.evalBound - 2 * U.coeffValBound - U.rhoExcess d} ∪
    Finset.univ.image (fun i => addValReal (U.scaledGCoeff zd i)) ∪
    Finset.univ.image (fun iq : Fin U.denseCard × Fin U.denseCard => addValReal (U.scaledHCoeff zd iq.1 iq.2 - U.residueHMatrix zd iq.1 iq.2))

open Classical in

noncomputable def positiveExponentRequirements (cs : ExponentCase) (zd : BlockData Ω U.denseCard) (γT g : ℝ) (d : U.adaptedTower.tower.Index → Ω × ℝ) : Finset ℝ :=
  Finset.univ.image (fun q => zd.radius q - U.denseData.minDenseExponent zd) ∪ {U.coeffValBound, |U.patternStep|, U.evalBound - 2 * U.coeffValBound - U.rhoExcess d} ∪
    Finset.univ.image (U.integralityExponent zd) ∪ Finset.univ.image (fun i => |addValReal (U.scaledGCoeff zd i)|) ∪
    Finset.univ.image (fun iq : Fin U.denseCard × Fin U.denseCard => |addValReal (U.scaledHCoeff zd iq.1 iq.2 - U.residueHMatrix zd iq.1 iq.2)|) ∪
    caseExponents cs (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound (U.rhoExcess d) (U.nStarOfAssignment zd d) U.patternStep U.adaptedTower.φ γT g

noncomputable def caseRules (cs : ExponentCase) (gamOf : ℝ → ℝ) (zd : BlockData Ω U.denseCard) (γ : ℝ) : RequirementRules U.adaptedTower.tower :=
  rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd (gamOf γ)) (U.positiveExponentRequirements cs zd γ (gamOf γ))

theorem caseRules_isAdmissible (cs : ExponentCase) (gamOf : ℝ → ℝ) (zd : BlockData Ω U.denseCard) (γ : ℝ) :
    (U.caseRules cs gamOf zd γ).IsAdmissible F := rulesOfLists_isAdmissible _ _ _ _

theorem gammaOnlyAtLevelZero_caseRules (cs : ExponentCase) (gamOf : ℝ → ℝ) (zd : BlockData Ω U.denseCard) : GammaOnlyAtLevelZero (U.caseRules cs gamOf zd) :=
  gammaOnlyAtLevelZero_rulesOfLists

open Classical in

noncomputable def coeffDerivativeFinset : Finset Ω :=
  Finset.univ.image U.denseData.allCoeffs ∪
    Finset.univ.image (fun x : (U.denseData.FlatCoordIndex ⊕ Fin U.denseData.trdeg) × Fin U.denseData.trdeg => U.denseData.partialDenseFn x.2 (U.denseData.allCoeffs x.1)) ∪
    Finset.univ.image (fun x : (U.denseData.FlatCoordIndex ⊕ Fin U.denseData.trdeg) × Fin U.denseData.trdeg × Fin U.denseData.trdeg =>
      U.denseData.partialDenseFn x.2.2 (U.denseData.partialDenseFn x.2.1 (U.denseData.allCoeffs x.1)))

theorem mem_coeffDerivativeSet_finset_iff {h : Ω} : h ∈ U.coeffDerivativeFinset ↔ h ∈ U.denseData.coeffDerivativeSet := by
  classical
  simp only [coeffDerivativeFinset, DenseBlockData.coeffDerivativeSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_range]

open Classical in

noncomputable def topLevelRequirements : Finset Ω :=
  U.coeffDerivativeFinset.image (fun h => F.valuePow U.coeffValBound * h) ∪ Finset.univ.image U.denseData.frameLogDerivative

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
