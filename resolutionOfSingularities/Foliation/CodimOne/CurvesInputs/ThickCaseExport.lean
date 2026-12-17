import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.BoundedCase.DenseCaseProofs
import Foliation.Curves.Local.BoundedCase.RequirementDescent
import Foliation.Curves.Local.BoundedCase.GoodChartDenseBlock
import Foliation.Curves.Local.Derivations.ChartEvaluationLemma
import Foliation.Curves.Local.Derivations.DerivationKernelSubfield
import Foliation.CodimOne.CurvesInputs.CyclicVectorChoices
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs
namespace Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum end Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

section PSum
variable {R X : Type*} [AddCommMonoid X] [SMul R X]

def _root_.Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum (P : R → X → Prop) (θ : X) : Prop :=
  ∃ (m : ℕ) (g : Fin m → R) (W : Fin m → X), (∀ j, P (g j) (W j)) ∧ θ = ∑ j, g j • W j

theorem _root_.Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum.zero (P : R → X → Prop) : CodimOne.CurvesInputs.IsFiniteSmulSum P (0 : X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum.smul {P : R → X → Prop} {g : R} {W : X} (h : P g W) : CodimOne.CurvesInputs.IsFiniteSmulSum P (g • W) :=
  ⟨1, fun _ => g, fun _ => W, fun _ => h, by simp⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum.add {P : R → X → Prop} {a b : X} (ha : CodimOne.CurvesInputs.IsFiniteSmulSum P a) (hb : CodimOne.CurvesInputs.IsFiniteSmulSum P b) : CodimOne.CurvesInputs.IsFiniteSmulSum P (a + b) := by
  obtain ⟨m1, g1, W1, p1, rfl⟩ := ha
  obtain ⟨m2, g2, W2, p2, rfl⟩ := hb
  refine ⟨m1 + m2, Fin.append g1 g2, Fin.append W1 W2, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact p1 i
    · simp only [Fin.append_right]; exact p2 i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem _root_.Foliation.CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum {P : R → X → Prop} {ι : Type*} (s : Finset ι) (f : ι → X)
    (h : ∀ i ∈ s, CodimOne.CurvesInputs.IsFiniteSmulSum P (f i)) : CodimOne.CurvesInputs.IsFiniteSmulSum P (∑ i ∈ s, f i) :=
  Finset.sum_induction f (CodimOne.CurvesInputs.IsFiniteSmulSum P) (fun _ _ ha hb => ha.add hb) (CodimOne.CurvesInputs.IsFiniteSmulSum.zero P) h

end PSum

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem _root_.Foliation.CodimOne.CurvesInputs.evA_zero (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω) (d : BlockData Ω q) :
    blockEvaluation F L y d 0 = 0 := by
  classical
  unfold blockEvaluation localEvaluation
  split_ifs with h
  · exact h.choose_spec.2.1 0 ⟨zero_mem _, by simp⟩ (zero_mem _)
  · rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.denseEval_zero (S : DenseBlockData F) (zd : BlockData Ω S.trdeg) (C : ℝ) : S.denseEval zd C 0 = 0 := by
  unfold DenseBlockData.denseEval
  rw [mul_zero, CodimOne.CurvesInputs.evA_zero, mul_zero]

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem derivationOrderOn_dsharp_eq (I : DenseCaseInputs K F) {U : BoundedCaseChoices K F D} (hU : U.IsGoodSetup)
    (Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks))
    (hphi : ((U.adaptedTower.φ + U.adaptedTower.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn U.adaptedTower.topField (fun h => continuousExtension D h - (Dsh h : Ω))) :
    derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => (Dsh h : Ω)) = ((U.adaptedTower.φ : ℝ) : EReal) := by
  refine le_antisymm ?_ (phi_le_derivationOrderOn_sharpDerivation I hU Dsh hphi)
  by_contra hlt
  push Not at hlt
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have e1 : (fun h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks => (Dsh h : Ω)) =
      fun h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks => derivationToFun Dsh (h : Ω) := by
    funext h; rw [derivationToFun_apply_of_mem Dsh h.2]
  have e2 : (fun h : U.adaptedTower.topField => continuousExtension D h - (Dsh h : Ω)) =
      fun h : U.adaptedTower.topField => (fun a => continuousExtension D a - derivationToFun Dsh a) (h : Ω) := by
    funext h; show _ = continuousExtension D h - derivationToFun Dsh h; rw [derivationToFun_apply_of_mem Dsh h.2]
  rw [e1] at hlt
  rw [e2] at hphi
  have h0 : derivationToFun Dsh 0 = 0 := by
    rw [derivationToFun_apply_of_mem Dsh (zero_mem _)]
    have : (⟨0, zero_mem _⟩ : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) = 0 := rfl
    rw [this, map_zero]; rfl
  have h0' : continuousExtension D 0 - derivationToFun Dsh 0 = 0 := by rw [h0, map_zero, sub_zero]
  have hτ := U.adaptedTower.hτ
  have hlt2 : ((U.adaptedTower.φ : ℝ) : EReal) < ((U.adaptedTower.φ + U.adaptedTower.τ + 1 : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨b, hb1, hb2⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min hlt hlt2)
  have hB1 := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (θ := fun a => derivationToFun Dsh a) h0).1
    (le_of_lt (lt_of_lt_of_le hb2 (min_le_left _ _)))
  have hB2 := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := U.adaptedTower.topField) (θ := fun a => continuousExtension D a - derivationToFun Dsh a) h0').1
    (le_trans (le_of_lt (lt_of_lt_of_le hb2 (min_le_right _ _))) hphi)
  have hB : DerivationOrderGeOn (fun a => continuousExtension D a) ((U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks : IntermediateField k Ω) : Set Ω) b := by
    intro h hh
    have a1 := hB1 h hh
    have a2 := hB2 h hh
    show ‖continuousExtension D h‖ ≤ _
    have hs : continuousExtension D h = (continuousExtension D h - derivationToFun Dsh h) + derivationToFun Dsh h := by ring
    rw [hs]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le a2 a1)
  have hle1 : ((b : ℝ) : EReal) ≤ derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => continuousExtension D h) :=
    (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (θ := fun a => continuousExtension D a) (map_zero _)).2 hB
  have hmono : derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => continuousExtension D h) ≤
      derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tieLength) (fun h => continuousExtension D h) := by
    have hLL : U.adaptedTower.tower.stageField F U.adaptedTower.tieLength ≤ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks :=
      (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT U.adaptedTower.tieLength U.adaptedTower.tower.numBlocks U.adaptedTower.tieLength_le).1
    unfold derivationOrderOn
    refine le_iInf₂ fun z hz => ?_
    refine iInf₂_le_of_le ⟨z, hLL z.2⟩ ?_ le_rfl
    intro e; apply hz; have := congrArg Subtype.val e; exact Subtype.ext (by simpa using this)
  have htie : derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tieLength) (fun h => continuousExtension D h) = ((U.adaptedTower.φ : ℝ) : EReal) := U.adaptedTower.derivationOrderOn_tieField_eq
  have := le_trans hle1 (le_trans hmono (le_of_eq htie))
  exact absurd (lt_of_lt_of_le hb1 this) (lt_irrefl _)

theorem dsharp_eq_zero_on_frameFieldAlgClosure (I : DenseCaseInputs K F) {U : BoundedCaseChoices K F D} (hU : U.IsGoodSetup) (hK : KillsBaseField F D)
    (zd : BlockData Ω U.denseCard) (Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks))
    (hDsh : ∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (Dsh h : Ω) = U.denseData.sharpDerivationFn zd U.coeffValBound h) :
    ∀ a : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → Dsh a = 0 := by
  classical
  intro a ha
  have hstd := I.standing
  have hF := hstd.2
  have : CharZero k := hstd.1.1
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hL0Ka : frameFieldAlgClosure F ≤ algClosureInCompletion K := I.c1Basic.2.2.1

  have hxKa : ∀ l, F.valueCoord l ∈ algClosureInCompletion K := fun l => intermediateField_le_ka K (hF.valueCoord_mem l)
  have hgen : frameField F ≤ derivationKernelField D := by
    unfold frameField
    refine adjoin_le_derivationKernelField D ?_
    rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨hxKa l, ?_⟩
      have h1 : frameCoeffs F D (.inl l) = 0 := hK _
      simp only [frameCoeffs] at h1
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · rw [derivationToFun_apply_of_mem D (hxKa l)] at h1
        exact Subtype.ext h1
      · exact absurd h1 (hF.valueCoord_ne_zero l)
    · have htK : F.residueCoord j ∈ algClosureInCompletion K := hL0Ka (Derivations.le_relAlgClosure _ (t_mem_frameField j))
      refine ⟨htK, ?_⟩
      have h1 : frameCoeffs F D (.inr j) = 0 := hK _
      simp only [frameCoeffs] at h1
      rw [derivationToFun_apply_of_mem D htK] at h1
      exact Subtype.ext h1
  have hkill : frameFieldAlgClosure F ≤ derivationKernelField D := relAlgClosure_le_derivationKernelField D hgen hL0Ka
  have hKill : ∀ b ∈ frameFieldAlgClosure F, derivationToFun D b = 0 := by
    intro b hb
    obtain ⟨hbK, hb0⟩ := hkill hb
    rw [derivationToFun_apply_of_mem D hbK, hb0]; rfl

  have H : U.flatChart.PowerSeriesEmbeddingDerivationHypotheses := ⟨⟨hstd, I.c1L1, I.c1L7, hT, hU.isStandard.flatChart_isChart⟩, I.c1L10⟩
  have hu : ∀ p, derivationToFun (U.denseData.basisDerivation (.inr (.inr p))) (a : Ω) = 0 := by
    intro p
    have hk := TowerChart.L_le_derivationKernelField_basisDerivation_of_le H p (j := 0) (Nat.zero_le _) (Nat.zero_le _) ha
    obtain ⟨h1, h2⟩ := hk
    rw [derivationToFun_apply_of_mem _ h1]
    show ((U.flatChart.basisDerivation (.inr (.inr p)) ⟨(a : Ω), h1⟩ : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) : Ω) = 0
    rw [h2]; rfl
  apply Subtype.ext
  rw [hDsh a]
  show U.denseData.sharpDerivationFn zd U.coeffValBound a = 0
  unfold DenseBlockData.sharpDerivationFn
  refine Finset.sum_eq_zero fun e _ => ?_
  rcases e with i | j | p
  · have hxp : U.flatChart.monomial i ∈ frameFieldAlgClosure F := I.c1Basic.1 _ (hU.isStandard.flatChart_isChart.isBaseChart.exponent_mem i)
    have hf : U.denseData.coeff (.inl i) = 0 := by
      show U.denseData.derivationFn (U.flatChart.monomial i) / U.flatChart.monomial i = 0
      rw [show U.denseData.derivationFn (U.flatChart.monomial i) = derivationToFun D (U.flatChart.monomial i) from rfl, hKill _ hxp, zero_div]
    rw [hf, CodimOne.CurvesInputs.denseEval_zero, zero_mul]
  · have hf : U.denseData.coeff (.inr (.inl j)) = 0 := by
      show U.denseData.derivationFn (F.residueCoord j) = 0
      exact hKill _ (Derivations.le_relAlgClosure _ (t_mem_frameField j))
    rw [hf, CodimOne.CurvesInputs.denseEval_zero, zero_mul]
  · rw [hu p, mul_zero]

def ThickChartChoiceOrAlternative (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ) : Prop :=
  U.ThickConclusionPhiLtS zd c0 γT ∧ (γT = U.adaptedTower.φ ∨ ∃ s : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (s : Ω) ∈ c0.stageRing U.adaptedTower.tower.numBlocks ∧
    ¬ ‖F.valuePow (-γT) * U.denseData.sharpDerivationFn zd U.coeffValBound s‖ < 1)

theorem exists_chart_thickChartChoiceOrAlternative (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hs0 : U.adaptedTower.φ < U.patternStep) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickChartChoiceOrAlternative zd c0 γT := by
  intro M hMg hM zd hzd hpat Q hQ hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern (U := U) I hU hMg hM hzd hpat
  obtain ⟨R, hR, γ, hγg, hγL, hγ1, hγ2, hQR, ⟨V, hV, hVg⟩, h0, h1⟩ :=
    I.existsGoodChartOfAdaptedTower I.standing (continuousExtension D) U.adaptedTower hU.isAdapted Dsh hphi (U.stepWidth zd) (U.stepWidth_pos zd hs0) Q hQ hg
  refine ⟨R, γ, hR, hQR, ⟨hγg, hγL, hγ1, hγ2, V, fun h => by rw [hV h, hDsh h], hVg⟩, ?_⟩
  rcases Nat.eq_zero_or_pos U.adaptedTower.tieLength with hi | hi
  · left
    obtain ⟨hγ0, -⟩ := h0 hi
    obtain ⟨hφ0, -⟩ := U.adaptedTower.noTie_spec hi
    rw [hγ0, hφ0]
  · rcases h1 hi with h | ⟨-, -, s, hs, hns⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, by rw [← hDsh s]; exact hns⟩

end BoundedCaseChoices

theorem _root_.Foliation.CodimOne.CurvesInputs.thickConclusion_of_setup_ok (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.BoundedCaseChartExistence K F := by
  intro hstd D U hU hs0 hs0L Q hQ hg
  classical
  have I := denseCaseInputs_holds K F hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, h5, -⟩ := allStatements_of_std K F hstd
  have hR1 : TopRequirementReducesToFiniteSet K F := topRequirementReducesToFiniteSet I.c1Basic h4 h5 I.c1L7
  have hF := hstd.2
  have hn : 0 < U.denseCard := hU.denseCard_pos
  have hTw := hU.isC4Tower
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hTw.2.2.2.2.2.2
  let d0 : (U.adaptedTower.tower.snoc U.denseBlock).Index → Ω × ℝ := fun _ => (0, 0)
  let top : Finset Ω := (Q 0).required (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0 ∪ U.topLevelRequirements
  have htopO : (↑top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
    have h1 := (hQ 0).2.1 (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0
    rw [htopF] at h1
    simp only [top, Finset.coe_union]
    exact Set.union_subset h1 (BoundedCaseChoices.topLevelRequirements_subset_integers I hU)

  have hR := hR1 hstd U.adaptedTower.tower U.denseCard U.denseBlock hn hTw
  obtain ⟨ρ0, hρ0⟩ := exists_forall_mem_of_monotone_threshold top
    (fun h ρ => ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd → (∀ l, ρ < zd.radius l) →
      h ∈ blockHenselization F (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd ∧ ∃ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) ∧
        ∀ c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock), c.IsTowerChart → c.lastBlockData = zd → (↑S : Set Ω) ⊆ c.stageRing U.adaptedTower.tower.numBlocks →
          h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
    (fun h ρ ρ' hle hP zd hzd hlt => hP zd hzd (fun l => lt_of_le_of_lt hle (hlt l)))
    (fun h hh => hR h (htopO hh))

  obtain ⟨M, hM, hMgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2
    (max (ρ0 + U.denseCard * |U.patternStep|) (max U.thickThreshold U.caseThreshold))
  have hM1 : ρ0 + U.denseCard * |U.patternStep| < M := lt_of_le_of_lt (le_max_left _ _) hMgt
  have hM2 : U.thickThreshold < M := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMgt
  have hM3 : U.caseThreshold < M := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMgt

  choose a ha hav using fun l => exists_nu_sub_gt_of_maxThick hTw.1 (hTw.2.2.1 l) (U.rhoPattern M l)
  let zd : BlockData Ω U.denseCard := ⟨a, U.rhoPattern M⟩
  have hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd := fun l => ⟨ha l, U.rhoPattern_mem_divisibleValueGroup hM hU.patternStep_mem_divisibleValueGroup l, hav l⟩
  have hρ : ∀ l, ρ0 < zd.radius l := fun l => by
    have := U.rhoPattern_ge M l
    show ρ0 < U.rhoPattern M l
    linarith

  have hS := fun h (hh : h ∈ top) => ((hρ0 h hh) zd hzd hρ).2
  choose Sf hSfO hSfm using hS
  let Sall : Finset Ω := top.attach.biUnion (fun h => Sf h.1 h.2)
  have hSallO : (↑Sall : Set Ω) ⊆ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) := by
    intro x hx
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion] at hx
    obtain ⟨h, -, hx⟩ := hx
    exact hSfO h.1 h.2 hx

  let Qt : ℝ → RequirementRules U.adaptedTower.tower := fun γT =>
    ((U.caseRules .exponentAbovePhi id zd γT).union ((Q γT).restrictTo zd)).union (finsetAtTopRules U.adaptedTower.tower Sall)
  have hQt : ∀ γT, (Qt γT).IsAdmissible F := fun γT =>
    RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible (U.caseRules_isAdmissible .exponentAbovePhi id zd γT)
      (RequirementRules.restrictTo_isAdmissible _ (hQ _) zd)) (finsetAtTopRules_isAdmissible Sall hSallO)
  have hgt : GammaOnlyAtLevelZero Qt := by
    intro γ γ' j hj
    have ho := U.gammaOnlyAtLevelZero_caseRules .exponentAbovePhi id zd γ γ' j hj
    have hq := hg γ γ' j hj
    have hq' := hg γ γ' (U.adaptedTower.tower.numBlocks + 1) (by omega)
    simp only [Qt, RequirementRules.union, RequirementRules.restrictTo, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hq.1,
      hq.2.1, hq.2.2.1, hq.2.2.2, hq'.2.1, hq'.2.2.1, hq'.2.2.2, true_and]
  obtain ⟨c0, γT, hc0, hmeet, hTCx⟩ := BoundedCaseChoices.exists_chart_thickChartChoiceOrAlternative I U hU hs0 M hM hM2 zd hzd rfl Qt hQt hgt
  have hmOwn : (U.caseRules .exponentAbovePhi id zd γT).Meets c0 :=
    RequirementRules.meets_union_left (RequirementRules.meets_union_left hmeet)
  have hmQ : ((Q γT).restrictTo zd).Meets c0 :=
    RequirementRules.meets_union_right (RequirementRules.meets_union_left hmeet)
  have hmS : (↑Sall : Set Ω) ⊆ c0.stageRing U.adaptedTower.tower.numBlocks := finset_subset_of_finsetAtTopRules_meets (RequirementRules.meets_union_right hmeet)

  let c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock) := TowerChart.snocWith (z := U.denseBlock) c0 zd
  have hcr : c.restrict = c0 := TowerChart.restrict_snocWith c0 zd
  have hcl : c.lastBlockData = zd := TowerChart.lastBlockData_snocWith c0 zd
  have hc : c.IsTowerChart := BoundedCaseChoices.isChart_snocWith_of_meets_caseRules I hU .exponentAbovePhi id hM hzd rfl hc0 γT hmOwn
  have hSc : (↑Sall : Set Ω) ⊆ c.stageRing U.adaptedTower.tower.numBlocks := by rw [← c.restrict_R_of_le U.adaptedTower.tower.numBlocks le_rfl, hcr]; exact hmS
  have htopR : ∀ h ∈ top, h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro h hh
    refine hSfm h hh c hc hcl (fun x hx => hSc ?_)
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨⟨h, hh⟩, Finset.mem_attach _ _, hx⟩
  have htop' : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => htopR x (Finset.mem_union_right _ hx)
  have hmeetQ : (Q γT).Meets c := by
    apply RequirementRules.meets_of_restrictTo
    · rw [hcl, hcr]; exact hmQ
    · have e1 : (Q γT).required (U.adaptedTower.tower.numBlocks + 1) c.dataPairs = (Q 0).required (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0 :=
        req_top_eq_of_gammaOnlyAtLevelZero Q hQ hg (by simp) _ _ _
      rw [e1]
      intro x hx
      exact htopR x (Finset.mem_union_left _ hx)
  obtain ⟨⟨hγg, hγL, hγ1, hγ2, V, hV, hVg⟩, halt⟩ := hTCx
  have hown : (U.caseRules .exponentAbovePhi id zd γT).Meets c.restrict := by rw [hcr]; exact hmOwn
  have hγLc : γT ∈ c.lattice := by rw [← hcr] at hγL; exact hγL

  obtain ⟨Dsh, hDsh, hphi⟩ := BoundedCaseChoices.exists_sharpDerivation_of_pattern (U := U) I hU hM hM2 hzd rfl

  obtain ⟨sG, g1, g2, g3, W1, W2, W3, gE, WE, p1, p2, p3, pE, hval⟩ :=
    BoundedCaseChoices.good_xpow_neg_gamma_on_chart_phiLtS I U hU hs0 hs0L hM hM3 hzd rfl hc hcl hown htop' hγg hγLc hγ2 V hV
  let L' := (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  let P : L' → Derivation k L' L' → Prop := fun g W => W ∈ c.logDerivations ∧ ∃ N ∈ c.lattice, (g : Ω) = F.valuePow N ∧
    (g : Ω) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
  have hPS : CodimOne.CurvesInputs.IsFiniteSmulSum P (∑ i ∈ sG, g1 i • W1 i + ∑ i, g2 i • W2 i + ∑ i, g3 i • W3 i + gE • WE) := by
    refine ((CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i hi => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p1 i hi)).add
      (CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i _ => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p2 i))).add
      (CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i _ => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p3 i)) |>.add (CodimOne.CurvesInputs.IsFiniteSmulSum.smul pE)
  obtain ⟨m, g, W, hP, hsum⟩ := hPS
  have hVlam : V ∈ c.restrict.logDerivations := by rw [hcr]; exact hVg.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have hzl : derivationExtendKillingAdjoined c V ∈ c.logDerivations := derivationExtendKillingAdjoined_mem_Lam I.standing I.c1L10 hT' hc I.c1L7 hVlam
  have hgR : ∀ i, (g i : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i => by
    obtain ⟨-, N, -, -, hm⟩ := hP i; exact hm.1
  have hsumLam : (derivationExtendKillingAdjoined c V + ∑ i, g i • W i) ∈ c.logDerivations :=
    add_mem_Lam c hzl (sum_smul_mem_Lam c Finset.univ g W (fun i _ => hgR i) (fun i _ => (hP i).1))
  refine ⟨c, hc, γT, hγg, hγLc, hγ1, ?_, hmeetQ, Dsh, BoundedCaseChoices.derivationOrderOn_dsharp_eq I hU Dsh hphi,
    fun hK => BoundedCaseChoices.dsharp_eq_zero_on_frameFieldAlgClosure I hU hK zd Dsh hDsh, V, fun h => by rw [hV h, hDsh h],
    by rw [hcr]; exact hVg, hzl, ?_, m, g, W, hP, hsumLam, ?_⟩
  · have : U.stepWidth zd ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  · rcases halt with h | ⟨s, hs, hns⟩
    · exact Or.inl h
    · refine Or.inr ⟨s, by rw [hcr]; exact hs, ?_⟩
      rw [hV s]; exact hns
  · intro h
    rw [← hsum]
    have := hval h
    simpa only [add_assoc] using this

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_setup_ok_thickConclusion (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.BoundedCaseGoodTowerExists K F :=
  CodimOne.CurvesInputs.exists_setup_ok_thickConclusion_of_choices K F (CodimOne.CurvesInputs.exists_setup_ok_of_isCyclic K F) (CodimOne.CurvesInputs.thickConclusion_of_setup_ok K F)

end Foliation.Curves.Local.BoundedCase
