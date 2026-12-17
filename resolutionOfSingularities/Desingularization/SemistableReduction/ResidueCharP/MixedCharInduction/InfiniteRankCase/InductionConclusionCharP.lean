import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.StabilizingGaussExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.CorankInductionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionBase
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TightRadiusWitnesses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionUnfold
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.EntireAdditiveLetterData
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FlowConfigurationExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ThetaLettersFixingSemiinvariants
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftRadiusAndMultiLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace TowerPushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.StartingFamilyData
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] (gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk) [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)]

theorem inductionConclusion_of_charP_of_not_rkFinite (hBall : LaterGaussExtensionHasBallProperty.{u}) (hBack : BackwardStability.{u}) (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hrk : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.MixedCharHahnFields.IsCompatibleHahnEmbedding gr κ)
    (hFE : FamiliesExtendToGaussExtensions gr.Eb (OfResidueField κ)) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation (OfResidueField κ)))
    (hTP : HahnFieldInduction.ExistsTowerAndPushedValuation gr.Eb κ) (hExistsInductionDatum : ExistsInductionDatumAtPushedValuation gr.Eb (OfResidueField κ)) (hLM : InductionCallAtPushedValuation gr.Eb (OfResidueField κ))
    (hOB : ConclusionsExceptAxesOfPullback gr.Eb (OfResidueField κ)) (hTA : RingAlphaBetaOfTightExpansion gr.Eb (OfResidueField κ)) (hBA : BallFormsOfPushedNonTightExpansion gr.Eb (OfResidueField κ))
    (hTo : ExistsToricRefinementRingAlphaBeta gr.Eb (OfResidueField κ)) (hCK : PreservedByToricRefinementChain gr.Eb (OfResidueField κ))
    (hAxisExt : FlowExtendsToGaussExtension gr.Eb (OfResidueField κ)) (hAxisFacts : FormalFlowRadiusProperties gr.Eb (OfResidueField κ)) (hTorELU : TorusInvariantValuationIsGauss gr.Eb (OfResidueField κ))
    {c : ℕ} (hrec : ∀ c' ≤ c, InductionAt gr.Eb (OfResidueField κ) c')
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (OfResidueField κ)] [IsAlgClosed (OfResidueField κ)] (hB : IsLargeExtension gr.Eb (OfResidueField κ))
    {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N : ℕ} {a : Fin N → OfResidueField κ} {n : ℕ}
    (St : FlowConfiguration K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (sd : LetterWord.EntireAdditiveLetterData (St.family t₀) j₀)
    (hS : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a) (hc : corank (adjoinParams K₀ T) = c + 1)
    {M : IntermediateField gr.Eb (OfResidueField κ)} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ)}
    {Ψ : Finset (OfResidueField κ)}
    (hC : StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ) : HasStabilizingGaussExtension gr.Eb (OfResidueField κ) K₀ j T N a n St M g A Ψ := by
  classical
  obtain ⟨hEss, hAI, hLocalUnifAllEmbeddings, hValuedFieldFin, hFull, hN, hGa⟩ := hS
  obtain ⟨hMle, hMtr, hg1, hAaff, hΨK⟩ := hC
  have hMonomialLocalUnif : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (hTorELU K₀ j T N a hEss hAI hGa fun i => (St.tori i).elim fun t ht => ⟨_, ht⟩).2 (CastChart.extensionProperty_of_forall hLocalUnifAllEmbeddings)
  have hthpos : ∀ l, 0 < (St.Ax l).radius := fun l => (hAxisFacts hB (adjoinParams K₀ T) (St.Ax l)).2.1 hFull hMonomialLocalUnif
  obtain ⟨nA, lA, ℓA, C₁, ρA, hinj, hact, hlet, hρ1, hthρ, hDA, hDB, hEf⟩ :=
    hTP p (Desingularization.SemistableReduction.MixedCharHahnFields.normValuation_natCast_p_lt_one kk (κ := κ) p) hB St t₀ j₀ sd ⟨hEss, hAI, hLocalUnifAllEmbeddings, hValuedFieldFin, hFull, hN, hGa⟩ (by omega) ⟨hMle, hMtr, hg1, hAaff, hΨK⟩
  set g₁ : ℝ≥0 := min g ρA with hg₁
  have hg₁1 : 1 < g₁ := lt_min hg1 hρ1
  set γ : ℝ≥0 := NNReal.sqrt g₁ with hγdef
  have hγ1 : 1 < γ := by rw [hγdef]; rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hg₁1
  have hγγ : γ * γ = g₁ := NNReal.mul_self_sqrt g₁
  choose W hWK hWt hWu using fun l => exists_finset_witnesses_tight_and_radius (St.Ax l) (hthpos l) hγ1
  set E : Finset (OfResidueField κ) := (Ψ ∪ Finset.univ.image (fun l => T (St.var l)) ∪
    Finset.univ.image (fun l => ((St.Ax l).lawc : OfResidueField κ)) ∪ Finset.univ.biUnion W).filter (· ≠ 0) with hEdef
  have hEK : ∀ x ∈ E, x ∈ adjoinParams K₀ T ∧ x ≠ 0 := by
    intro x hx
    rw [hEdef, Finset.mem_filter] at hx
    refine ⟨?_, hx.2⟩
    rcases Finset.mem_union.1 hx.1 with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact (hΨK x h).1
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
          exact (le_sup_right : adjoin gr.Eb (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨_, rfl⟩)
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
        exact ((St.Ax l).lawc).2
    · obtain ⟨l, -, h⟩ := Finset.mem_biUnion.1 h
      exact hWK l x h
  have memE : ∀ x, x ≠ 0 → (x ∈ Ψ ∨ (∃ l, x = T (St.var l)) ∨ (∃ l, x = ((St.Ax l).lawc : OfResidueField κ)) ∨ ∃ l, x ∈ W l) →
      x ∈ E := by
    intro x hx0 hx
    rw [hEdef, Finset.mem_filter]
    refine ⟨?_, hx0⟩
    rcases hx with h | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, h⟩
    · simp [h]
    · simp
    · simp
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, h⟩)
  obtain ⟨X, Y, hX1, hXρ, hνA, hEs, hzν, hGu⟩ := hEf E hEK
  have hSg : ∀ l, ((St.Ax l).Sg : Set (OfResidueField κ)) ⊆ X.C₁.R := fun l => by
    obtain ⟨B, hBa, hSgB⟩ := (St.Ax l).Sg_aff
    rw [hSgB, hX1]; exact StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring C₁ (hDB l B hBa hSgB).1
  have hlaw : ∀ l, ((St.Ax l).lawc : OfResidueField κ) ∈ X.C₂.R := fun l => by
    by_cases h0 : ((St.Ax l).lawc : OfResidueField κ) = 0
    · rw [h0]; exact X.C₂.R.zero_mem
    · exact (hEs _ (memE _ h0 (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))).2.1 (by
        show ‖((St.Ax l).lawc : OfResidueField κ)‖₊ ≤ 1
        exact_mod_cast (St.Ax l).law_le)
  have hco0 : ∀ l e, (St.Ax l).coeff e (0 : adjoinParams K₀ T) = 0 := fun l e => by simp [FormalFlow.coeff, seriesCoeff]
  have hU1 : ∀ i, (St.Ax (lA i)).radius < (St.Ax (lA i)).cap → ∃ (f : adjoinParams K₀ T) (e : ℕ) (t : ℝ≥0),
      t < (St.Ax (lA i)).radius * γ ∧ ‖(f : OfResidueField κ)‖₊ < ‖(St.Ax (lA i)).coeff e f‖₊ * t ^ e ∧ X.C₂.IsMonomial (f : OfResidueField κ) ∧
      X.C₂.IsMonomial ((St.Ax (lA i)).coeff e f) := fun i hi => by
    obtain ⟨f, e, t, ht, hft, h1, h2⟩ := hWu (lA i) hi
    have hc0 : (St.Ax (lA i)).coeff e f ≠ 0 := by
      intro h0; rw [h0, nnnorm_zero, zero_mul] at hft; exact absurd hft (not_lt.2 zero_le)
    have hf0 : (f : OfResidueField κ) ≠ 0 := by
      intro h0
      have : f = 0 := Subtype.ext h0
      rw [this, hco0] at hc0; exact hc0 rfl
    exact ⟨f, e, t, ht, hft, (hEs _ (memE _ hf0 (Or.inr (Or.inr (Or.inr ⟨_, h1⟩))))).1,
      (hEs _ (memE _ hc0 (Or.inr (Or.inr (Or.inr ⟨_, h2⟩))))).1⟩
  have hS' : StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a := ⟨hEss, hAI, hLocalUnifAllEmbeddings, hValuedFieldFin, hFull, hN, hGa⟩
  obtain ⟨b, rb, K₀', T₁, n₁, St₁, em, hrb, hGb, hK₀', hT₁T, hT₁u, hT₁b, hF₁, hS₁, hcor₁, hιF, hΘ, htoru, htorb,
    hAx₁, hfroz₁, hV₁⟩ := hExistsInductionDatum hB St hS' X Y lA hSg hlaw γ hγ1 hU1 M hMtr
  obtain ⟨M₁, A₁, Ψ₁, hC₁, hOut⟩ := hLM hB St hS' X Y M hMle hMtr hGu b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u
    hT₁b hF₁ hS₁ hιF hΘ htoru htorb γ hγ1
  obtain ⟨bs, hbs⟩ := hB.gauss M₁ hC₁.2.1 1 (fun _ => Y.ru) (fun _ => Y.ru_pos)
  have hGbs : IsGaussTuple (normValuation _) M₁.val ![bs 0] ![Y.ru] := by
    have e1 : (![bs 0] : Fin 1 → OfResidueField κ) = bs := by funext i; fin_cases i; rfl
    have e2 : (![Y.ru] : Fin 1 → ℝ≥0) = fun _ => Y.ru := by funext i; fin_cases i; rfl
    rw [e1, e2]; exact hbs
  obtain ⟨St₁', hS₁', hcor₁', hC₁', hbackX⟩ := AdjoinGaussVariable.exists_adjoin_gaussVar_existsStableChart hFE hAxisExt
    hAxisFacts hTorELU (stableAtOfTorusComposite gr.Eb (OfResidueField κ)) hB hDiv St₁ hS₁ hC₁ Y.ru_pos Y.ru_lt hGbs
  obtain ⟨s₀, u₀, c₀, hW₀⟩ :=
    hbackX (InductionStep.inductionAt_apply (hrec (corank (adjoinParams K₀' (Fin.append T₁ ![bs 0]))) (by omega)) p (Desingularization.SemistableReduction.MixedCharHahnFields.normValuation_natCast_p_lt_one kk (κ := κ) p) hB St₁' hS₁' rfl hC₁')
  obtain ⟨s'', u'', c'', ⟨z₁, C'', FF'', hc'', hG'', hDen'', hΨ'', hu'', hB'', hFF'', hTor'', hAx''⟩, i₀, hi₀u⟩ :=
    exists_index_eq_of_append_singleton (P := fun s u c => ExistsStableChartAfterGaussAdjoin gr.Eb (OfResidueField κ) _ _ _ _ _ _ St₁ M₁ γ A₁ Ψ₁ s u c) hW₀
  obtain ⟨Z, hm, hF, hR₁, hZb, hR₁u, hR₁b, hGfin, hJ, hΘZ, hTorZ⟩ :=
    hOut s'' u'' c'' C'' FF'' hc'' hG'' hDen'' hΨ'' hu'' hFF'' hTor''
  have hBallOK : Z.HasBallProperty := hBall kk gr κ p hrk hH (adjoinParams K₀ T) hValuedFieldFin hMonomialLocalUnif N a hGa n St.family nA ℓA X Y Z hFull
  have hMaxContactCover : ∃ j', Z.r j' = Y.ru := by
    refine ⟨Fin.cast hm.symm (Fin.natAdd nA i₀), ?_⟩
    have h := Z.gauss.1 (Fin.cast hm.symm (Fin.natAdd nA i₀))
    have hb : Z.b (Fin.cast hm.symm (Fin.natAdd nA i₀)) = bs 0 := by
      rw [hZb]; simp [hi₀u]
    have hr := hGbs.1 0
    simp only [Matrix.cons_val_zero] at hr
    rw [← h, hb, hr]
  obtain ⟨A₂, hA₂, hA₂c⟩ := X.C₂.exists_isAffineModel_eq_centerSubalgebra
  have hA₂c' : (X.C₂.R : Set (OfResidueField κ)) = localizationAtCenter (normValuation _) A₂ := by rw [hA₂c]; rfl
  have hEb : ∀ ψ ∈ E, ∃ (μ : OfResidueField κ) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e :=
    fun ψ hψ => ⟨ψ, 0, 0, (hEs ψ hψ).1, by simp [laurentMonomial]⟩
  obtain ⟨R₀, hR₀den, hR₀mono, hR₀u, hR₀b, hR₀Ψ, hR₀J, hR₀T, hR₀ball⟩ :=
    hBack kk gr κ p hrk hH (adjoinParams K₀ T) hValuedFieldFin N a hN hGa n St.family nA ℓA X Y Z hBallOK hMaxContactCover Set.univ A₂ hA₂ hA₂c'
      (fun t _ => hJ t) hΘZ hTorZ E hEb
  have hLeq : adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b = adjoinParams (adjoinParams K₀ T) (Fin.append ![Y.u] Z.b) :=
    CastChart.adjoinParams_adjoinParams_eq_append (adjoinParams K₀ T) ![Y.u] Z.b
  have hDA' : X.C₁.HasMonomialDenominatorsOver A := by rw [hX1]; exact hDA
  have hDB' : ∀ l (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ)), IsAffineModel (normValuation _) (adjoinParams K₀ T) B →
      ((St.Ax l).Sg : Set _) = localizationAtCenter (normValuation _) B → X.C₁.HasMonomialDenominatorsOver B := fun l B hBa hSgB => by
    rw [hX1]; exact hDB l B hBa hSgB
  obtain ⟨hDenA, hSeesΨ, hSeesU, hDenB, ⟨FF', hFF'⟩, hTorO⟩ :=
    hOB hB St hS' X Y Z M A A₂ Ψ hGfin hA₂ hA₂c' hDA' hDB' R₀ hR₀den hR₀mono hR₀u hR₀b
      (fun ψ hψ => hR₀Ψ ψ (memE ψ (hΨK ψ hψ).2 (Or.inl hψ))) (fun t => hR₀J t (Set.mem_univ t)) hR₀T _ rfl hLeq
  set rf : Fin (1 + Z.m) → ℝ≥0 := Fin.append ![Y.ru] Z.r with hrfdef
  have hrf : ∀ i, 0 < rf i ∧ rf i ≤ 1 := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [hrfdef, Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this
      exact ⟨Y.ru_pos, Y.ru_lt.le⟩
    · rw [hrfdef, Fin.append_right]; exact ⟨(Z.r_mem i1).1, (Z.r_mem i1).2.le⟩
  have hGK : IsGaussTuple (normValuation _) (adjoinParams K₀ T).val (Fin.append ![Y.u] Z.b) rf := MonomialElements.isGaussTuple_of_le (le_sup_left.trans le_sup_right) hGfin
  have hRuf : Set.range (Fin.append ![Y.u] Z.b) = insert Y.u (Set.range Z.b) := range_append_singleton Y.u Z.b
  have hRZb : Set.range Z.b = Set.range b ∪ Set.range u'' := range_append_cast b u'' hm Z.b hZb
  have hC₂R₀ : X.C₂.R ≤ R₀.R := fun x hx => by
    have hx' : x ∈ localizationAtCenter (normValuation _) A₂ := by rw [← hA₂c']; exact hx
    exact StabilizingGaussExtensionCorankZero.localizationAtCenter_subset_ring R₀ (le_sup_left.trans hR₀den.1) hx'
  have hmono₂ : ∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f := fun f hf => hf.of_ring_le hC₂R₀ hR₀mono
  have hzb : ∀ i', ∃ iz : Fin Z.m, Z.b iz = Fin.append T₁ u'' (z₁ i') := by
    intro i'
    rcases (hAx'' i').2.2.2.1 with ⟨i₁, hi₁, he⟩ | ⟨i₂, he⟩
    · rw [hV₁] at hi₁
      obtain ⟨i₀, rfl⟩ := hi₁
      refine ⟨Fin.cast hm.symm (Fin.castAdd s'' i₀), ?_⟩
      rw [hZb, he]
      simp [hT₁b]
    · refine ⟨Fin.cast hm.symm (Fin.natAdd nA i₂), ?_⟩
      rw [hZb, he]
      simp
  have hR₁R : Z.R₁.R = C''.R := by rw [hR₁]; exact CastChart.castChart_ring hF C''
  have hnormb : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1]; exact Y.ru_lt
  have hnormuf : ∀ i, ‖Fin.append ![Y.u] Z.b i‖₊ ≤ 1 := fun i => by
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this; exact hnormu.le
    · rw [Fin.append_right]; exact (hnormb i1).le
  have hQ₁ : Y.Q.fieldRange ≤ adjoinParams K₀' T₁ := by rw [hF₁]; exact le_sup_left
  have hmemT₁ : ∀ i, T₁ i ∈ adjoinParams K₀' T₁ := fun i =>
    (le_sup_right : adjoin gr.Eb (Set.range T₁) ≤ adjoinParams K₀' T₁) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  have hmemu : Y.u ∈ adjoinParams K₀' T₁ := by rw [← hT₁u]; exact hmemT₁ _
  have hmemb : ∀ i, b i ∈ adjoinParams K₀' T₁ := fun i => by rw [← hT₁b]; exact hmemT₁ _
  have hG''₀ : IsGaussTuple (normValuation _) (adjoinParams K₀' T₁).val u'' c'' := MonomialElements.isGaussTuple_of_le (le_sup_left.trans le_sup_right) hG''
  have hγρ : γ * γ ≤ X.ρA := by rw [hγγ, hXρ]; exact min_le_right _ _
  have hγg : γ * γ ≤ g := by rw [hγγ]; exact min_le_left _ _
  have hball : ∀ i : Fin nA, ∃ (A' : FormalFlow (adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b)) (iz : Fin Z.m),
      (St.Ax (lA i)).IsExtendedBy (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' ∧
      (A'.Sg : Set (OfResidueField κ)) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (OfResidueField κ))) (OfResidueField κ), IsAffineModel (normValuation _) (adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set (OfResidueField κ)) ⊆ (A'.Sg : Set (OfResidueField κ)) ∧ R₀.HasMonomialDenominatorsOver A₀) ∧
      (∀ zR : R₀.R, (zR : OfResidueField κ) = Z.b iz →
        (∀ π, IsInUnitBall (normValuation _) R₀.R R₀.x π → ∀ c : OfResidueField κ, ‖c‖ < 1 →
          ∃ π', IsInUnitBall (normValuation _) R₀.R R₀.x π' ∧ IsFlowTranslate gr.Eb (OfResidueField κ) A' zR c (insert Y.u (Set.range Z.b)) π π') ∧
        (‖Z.b iz‖₊ < (St.Ax (lA i)).cap → ∃ S : Finset (OfResidueField κ), (∀ s ∈ S, ‖s‖ ≤ 1) ∧
          ∀ π, IsInUnitBall (normValuation _) R₀.R R₀.x π → ∀ c : OfResidueField κ, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
            ¬ ∃ π', IsInUnitBall (normValuation _) R₀.R R₀.x π' ∧ IsFlowTranslate gr.Eb (OfResidueField κ) A' zR c (insert Y.u (Set.range Z.b)) π π')) ∧
      ‖Z.b iz‖₊ ≤ (St.Ax (lA i)).cap ∧ ‖Z.b iz‖₊ < (St.Ax (lA i)).radius * g := by
    intro i
    obtain ⟨iz, hiz⟩ := hzb (em.symm i)
    have hemi : em (em.symm i) = i := em.apply_symm_apply i
    obtain ⟨-, hcap₁, -, hth₁, hco₁, hSg₁, hfix₁⟩ := hAx₁ (em.symm i)
    rw [hemi] at hcap₁ hth₁ hco₁ hSg₁
    obtain ⟨hzcap, hzth, -, -, hRA⟩ := hAx'' (em.symm i)
    rw [← hiz] at hzcap hzth hRA
    have hzK : T (St.var (lA i)) ∈ adjoinParams K₀ T :=
      (le_sup_right : adjoin gr.Eb (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨_, rfl⟩)
    have hz0 : T (St.var (lA i)) ≠ 0 := by
      intro h0; have h := St.var_norm (lA i); rw [h0, nnnorm_zero] at h
      exact absurd h.symm (ne_of_gt (hthpos (lA i)))
    have hzm : X.C₂.IsMonomial (T (St.var (lA i))) := (hEs _ (memE _ hz0 (Or.inr (Or.inl ⟨_, rfl⟩)))).1
    have hzρ : ‖T (St.var (lA i))‖₊ * X.ρA < 1 := by rw [St.var_norm, hXρ]; exact hthρ _
    have hlt : ‖Z.b iz‖₊ < (St.Ax (lA i)).radius * g₁ := by
      calc ‖Z.b iz‖₊ < (St₁.Ax (em.symm i)).radius * γ := hzth
        _ ≤ (St.Ax (lA i)).radius * γ * γ := mul_le_mul_of_nonneg_right hth₁.le zero_le
        _ = (St.Ax (lA i)).radius * g₁ := by rw [mul_assoc, hγγ]
    have hnorm : ‖Z.b iz‖₊ ≤ ‖T (St.var (lA i))‖₊ * X.ρA := by
      rw [St.var_norm]
      refine hlt.le.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      rw [hXρ, hg₁]; exact min_le_right _ _
    obtain ⟨A', hExt', hSgR₀, hA₀, hM⟩ := exists_isExtendedBy_unitBall_moves hB hAxisExt hBA X Y Z i (St.Ax (lA i)) (T (St.var (lA i))) hzK
      (St.var_norm _) (hlet i).2 (fun B hBa hSgB => hDB' _ B hBa hSgB) hzm hzρ hνA (hzν i) b hQ₁ hmemu hmemb
      (St₁.Ax (em.symm i)) hco₁ hSg₁ hfix₁ u'' c'' hc'' hG''₀ C'' (hB'' _) (Z.b iz) hnorm hRA hcap₁ hF hR₁ hRZb
      hR₁u hR₁b ⟨iz, rfl⟩ R₀ hC₂R₀ hR₀b hmono₂
      (fun π hπ => (hR₀ball π hπ).elim fun π₁ h => ⟨π₁, h.1, h.2.1, fun c hc => h.2.2.2 i c hc⟩)
      (hDenB (lA i)) rf hrf hGK hLeq
    refine ⟨A', iz, hExt', hSgR₀, hA₀, hM, ?_, hlt.trans_le (mul_le_mul_of_nonneg_left (by rw [hg₁]; exact min_le_left _ _) zero_le)⟩
    rw [← hcap₁]; exact hzcap
  choose A' iz hExt hSgR hA0 hM hcap hth using hball
  have hzb0 : ∀ i, Z.b i ≠ 0 := fun i h0 => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl, h0, nnnorm_zero] at h
    exact absurd h.symm (ne_of_gt (Z.r_mem i).1)
  have hmemZ : ∀ y ∈ insert Y.u (Set.range Z.b), y ∈ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b := by
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact (le_sup_left : adjoinParams (adjoinParams K₀ T) ![Y.u] ≤ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b)
        ((le_sup_right : adjoin gr.Eb (Set.range ![Y.u]) ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]) (subset_adjoin gr.Eb _ ⟨0, rfl⟩))
    · exact (le_sup_right : adjoin gr.Eb (Set.range Z.b) ≤ adjoinParams (adjoinParams (adjoinParams K₀ T) ![Y.u]) Z.b) (subset_adjoin gr.Eb _ ⟨i, rfl⟩)
  have hinR : ∀ y ∈ insert Y.u (Set.range Z.b), y ∈ R₀.R := by
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hR₀u.2.1 hnormu.le
    · exact (hR₀b i).2.1 (hnormb i).le
  obtain ⟨C', hC', hRC'⟩ := IntegralFlowCoeffs.exists_isToricRefinement_flowCoeffsIntegral hTo hB _ R₀ nA A' (fun i => Z.b (iz i)) (insert Y.u (Set.range Z.b))
    (fun i => ‖Z.b (iz i)‖₊ < (St.Ax (lA i)).cap) hSgR (fun i => hR₀b _) (fun i => hzb0 _) (fun i => hnormb _) hA0
    (fun i y hy => ⟨⟨y, hmemZ y hy⟩, rfl, (hExt i).2.2 _ hy, hinR y hy⟩) hM
  have hR₀Ψ' : ∀ ψ ∈ Ψ, R₀.IsAdaptedMonomial ψ := fun ψ hψ => hR₀Ψ ψ (memE ψ (hΨK ψ hψ).2 (Or.inl hψ))
  obtain ⟨hDenAf, hSeesΨf, hSeesUf, hDenBf, ⟨FFf, hFFf⟩, hTorf⟩ :=
    hOB hB St hS' X Y Z M A A₂ Ψ hGfin hA₂ hA₂c' hDA' hDB' R₀ hR₀den hR₀mono hR₀u hR₀b hR₀Ψ'
      (fun t => hR₀J t (Set.mem_univ t)) hR₀T _ hLeq rfl
  rw [IntegralFlowCoeffs.subst_eq_chartCast] at hDenAf hSeesΨf hSeesUf hDenBf hFFf hTorf
  have hchf : Relation.ReflTransGen IsToricRefinement (StabilizingGaussExtensionCorankSucc.chartCast hLeq R₀) (StabilizingGaussExtensionCorankSucc.chartCast hLeq C') :=
    IntegralFlowCoeffs.reflTransGen_isToricRefinement_chartCast hLeq hC'
  obtain ⟨hCKd, hCKs, hCKst, -⟩ := hCK hB.ground _ _ _ hchf
  have hGsw : IsGaussTuple (normValuation _) (adjoinParams (adjoinParams K₀ T) (Fin.append ![Y.u] Z.b)).val a 1 :=
    MonomialElements.isGaussTuple_adjoinParams_swap hGa (MonomialElements.isGaussTuple_of_le le_sup_right hGfin)
  have hrf1 : ∀ i, 0 < rf i ∧ rf i < 1 := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [hrfdef, Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this
      exact ⟨Y.ru_pos, Y.ru_lt⟩
    · rw [hrfdef, Fin.append_right]; exact Z.r_mem i1
  have hSeesf : ∀ x ∈ E, (StabilizingGaussExtensionCorankSucc.chartCast hLeq R₀).IsAdaptedMonomial x := fun x hx =>
    (StabilizingGaussExtensionCorankSucc.isAdaptedMonomial_chartCast_iff hLeq R₀ x).2 (hR₀Ψ x hx)
  obtain ⟨zf, hzf⟩ : ∃ zf : Fin St.m → Fin (j + (1 + Z.m)), ∀ l, zf l =
      if h : ∃ i, lA i = l then Fin.natAdd j (Fin.natAdd 1 (iz h.choose)) else Fin.castAdd (1 + Z.m) (St.var l) :=
    ⟨_, fun l => rfl⟩
  refine ⟨1 + Z.m, Fin.append ![Y.u] Z.b, rf, zf, StabilizingGaussExtensionCorankSucc.chartCast hLeq C', FFf, hrf1, hGfin, hCKd _ hDenAf,
    fun ψ hψ => hCKs _ (hSeesΨf ψ hψ), fun i => hCKs _ (hSeesUf i), fun l B hBa hSgB => hCKd _ (hDenBf l B hBa hSgB),
    fun t => ⟨(hFFf t).1, (hFFf t).2.1, hCKst N a _ hGsw (FFf t).iso (FFf t).map_param (hFFf t).2.2.1⟩,
    fun Φ i hΦ => hCKst N a _ hGsw Φ.iso Φ.map_param (hTorf Φ i hΦ), fun l => ?_⟩
  by_cases hl : ∃ i, lA i = l
  · obtain ⟨i, hi1, hi2⟩ : ∃ i, hl.choose = i ∧ lA i = l := ⟨_, rfl, hl.choose_spec⟩
    rw [hzf l, dif_pos hl, hi1]
    subst hi2
    have hval : Fin.append T (Fin.append ![Y.u] Z.b) (Fin.natAdd j (Fin.natAdd 1 (iz i))) = Z.b (iz i) := by
      rw [Fin.append_right, Fin.append_right]
    rw [hval]
    refine ⟨hcap i, hth i, fun hfr => absurd (St.isTightAt_radius_of_markedTight _ hfr) ((hact _).2 ⟨i, rfl⟩), Or.inr ⟨_, rfl⟩,
      fun A'' hA'' => ?_⟩
    have hT := IntegralFlowCoeffs.flowCoeffsIntegral_and_hasUnitFlowCoeff_chartCast (Fin.append ![Y.u] Z.b) hLeq (St.Ax (lA i)) _ _ hRuf.symm (A' i) (hExt i) A'' hA''
      C' (Z.b (iz i))
    exact ⟨hT.1 (hRC' i).1, fun hlt => hT.2 ((hRC' i).2 hlt)⟩
  · rw [hzf l, dif_neg hl]
    have hval : Fin.append T (Fin.append ![Y.u] Z.b) (Fin.castAdd (1 + Z.m) (St.var l)) = T (St.var l) :=
      Fin.append_left _ _ _
    rw [hval]
    have htight : (St.Ax l).IsTightAt (St.Ax l).radius := by
      by_contra hn; exact hl ((hact l).1 hn)
    have hth0 := hthpos l
    have hzK : T (St.var l) ∈ adjoinParams K₀ T :=
      (le_sup_right : adjoin gr.Eb (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin gr.Eb _ ⟨_, rfl⟩)
    have hz0 : T (St.var l) ≠ 0 := by
      intro h0; have h := St.var_norm l; rw [h0, nnnorm_zero] at h; exact absurd h.symm (ne_of_gt hth0)
    have hz1 : ‖T (St.var l)‖₊ < 1 := by
      rw [St.var_norm]
      calc (St.Ax l).radius = (St.Ax l).radius * 1 := (mul_one _).symm
        _ ≤ (St.Ax l).radius * ρA := mul_le_mul_of_nonneg_left hρ1.le zero_le
        _ < 1 := hthρ l
    refine ⟨by rw [St.var_norm]; exact min_le_left _ _, by rw [St.var_norm]; exact lt_mul_of_one_lt_right hth0 hg1,
      fun _ => rfl, Or.inl ⟨_, St.var_mem l, rfl⟩, ?_⟩
    obtain ⟨f, e, he, hf0, heq, hfW, hcoW⟩ := (hWt l) htight
    have hco0 : (St.Ax l).coeff e f ≠ 0 := by
      intro h0; rw [h0, nnnorm_zero, zero_mul] at heq
      exact hf0 (nnnorm_eq_zero.1 heq.symm)
    exact IntegralFlowCoeffs.flowCoeffsIntegral_of_isExtendedBy_of_tightExpansion hTA hCK hB (adjoinParams K₀ T) (St.Ax l) N a (T (St.var l)) (St.par l) (St.family (St.fam l))
      (Fin.append ![Y.u] Z.b) rf (StabilizingGaussExtensionCorankSucc.chartCast hLeq R₀) (StabilizingGaussExtensionCorankSucc.chartCast hLeq C') (FFf (St.fam l)) hchf hGa hrf
      (MonomialElements.isGaussTuple_of_le le_sup_right hGfin) (St.isAx l) (St.var_norm l)
      ⟨⟨_, hzK⟩, rfl, St.toPowerSeries_adjoinedVar_eq_C l _ (St.var_mem l) ⟨_, hzK⟩ rfl⟩
      (hSeesf _ (memE _ hz0 (Or.inr (Or.inl ⟨l, rfl⟩))))
      ⟨f, e, he, hf0, heq, (hSeesf _ (memE _ hf0 (Or.inr (Or.inr (Or.inr ⟨l, hfW⟩))))).1,
        (hSeesf _ (memE _ hco0 (Or.inr (Or.inr (Or.inr ⟨l, hcoW⟩))))).1⟩
      (hFFf (St.fam l)).2.2.2 (hFFf (St.fam l)).2.1 (hFFf (St.fam l)).2.2.1
      (fun B hBa hSgB => hDenBf l B hBa hSgB) hSeesUf hz1

end
end TowerPushedValuation
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
