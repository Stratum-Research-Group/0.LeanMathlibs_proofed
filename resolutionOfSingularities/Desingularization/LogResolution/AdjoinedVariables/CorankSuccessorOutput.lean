import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.FormalFlowExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.TorusActionMonomialization
import Desingularization.LogResolution.FormalFlows.ScaledCoeffsChartOfEq
import Desingularization.LogResolution.FormalFlows.ToricRefinementIntegrality
import Desingularization.LogResolution.AdjoinedVariables.ChartAndFamilyOfAdjoinGauss
import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyExtension
import Desingularization.LogResolution.StableChartRefinement.TorusStability
import Desingularization.LogResolution.AdjoinedVariables.LetterPairsAndTowers
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace CorankInduction
open Desingularization.LogResolution.PushedBall.PushedRefinement

def OutputAtCorankSuccOfLowerCorank : Prop := ∀ {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)),
  ExistsLettersChartAndPushedTower k κ → ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) → RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ) → ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) → LiftsCloseMovesOfFull.{u} → HasChartDescent.{u} →
  FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) → FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ) → TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  Cardinal.aleph0 < Cardinal.mk κ → ∀ {c : ℕ},
  (∀ c' ≤ c, StabilizingChartTheoremAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c') →
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ∀ {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N), AdditiveWords.EntireAdditiveFamilyData (St.family t₀) j₀ →
  ∀ (ω : adjoinTuple K₀ T), (∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1) →
    (∀ t, (St.family t).IsSemiInvariant ω) → (St.family t₀).g ω = ω →
  StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a → corank κg (adjoinTuple K₀ T) = c + 1 →
  ∀ {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)},
  StabilizingChartTheoremCorankSucc.IsInductionInput κg K₀ T a M g A Ψ → ExistsStabilizingChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ

end CorankInduction

namespace PushedRefinement

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem existsStabilizingChart_of_isSemiInvariant_norm_aeval (hTP : ExistsLettersChartAndPushedTower k κ) (hInductionDatumAtPushedVal : ExistsLevelAtPushedValuation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hLM : ExistsRefinementDataAfterPush k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hOB : ChartConditionsFromPushedChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTA : RingConditionsOfTightTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBA : BallConditionsOfLooseTranslation k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hTo : ExistsToricRefinementRingConditions k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hCK : ToricRefinementPreservesChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hBall : LiftsCloseMovesOfFull.{u}) (hBack : HasChartDescent.{u})
    (hAxisExt : FlowExtendsToGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantIsGaussExtension k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hrk : Cardinal.aleph0 < Cardinal.mk κ) {c : ℕ}
    (hrec : ∀ c' ≤ c, StabilizingChartTheoremAtCorank k (Desingularization.AbsorbingWords.RealHahnSeries κ) c')
    (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] (hB : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (sd : AdditiveWords.EntireAdditiveFamilyData (St.family t₀) j₀)
    (ω : adjoinTuple K₀ T) (hω : ∀ g : Polynomial k, g ≠ 0 → ‖((Polynomial.aeval ω g : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = 1)
    (hωs : ∀ t, (St.family t).IsSemiInvariant ω) (hωf : (St.family t₀).g ω = ω)
    (hS : StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a) (hc : corank κg (adjoinTuple K₀ T) = c + 1)
    {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hC : StabilizingChartTheoremCorankSucc.IsInductionInput κg K₀ T a M g A Ψ) : ExistsStabilizingChart k (Desingularization.AbsorbingWords.RealHahnSeries κ) K₀ j T N a n St M g A Ψ := by
  classical
  obtain ⟨hEss, hAI, hLocalUnifAllEmbeddings, hSmallFiniteType, hFull, hN, hGa⟩ := hS
  obtain ⟨hMle, hMtr, hg1, hAaff, hΨK⟩ := hC
  have hHasLocalMonomialization : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_adjoinTuple_of_torusActions hTorELU hEss hAI hGa (fun i => (St.tori i).elim fun t ht => ⟨_, ht⟩) hLocalUnifAllEmbeddings hFull
  have hthpos : ∀ l, 0 < (St.Ax l).radius := fun l => (hAxisFacts κg hB (adjoinTuple K₀ T) (St.Ax l) (St.axG l) hSmallFiniteType.1.2).2.1 hFull hHasLocalMonomialization
  obtain ⟨nA, lA, ℓA, C₁, ρA, hinj, hact, hlet, hρ1, hthρ, hDA, hDB, hEf⟩ :=
    hTP κg p hB St t₀ j₀ sd ω hω hωs hωf ⟨hEss, hAI, hLocalUnifAllEmbeddings, hSmallFiniteType, hFull, hN, hGa⟩ (by omega) ⟨hMle, hMtr, hg1, hAaff, hΨK⟩
  set g₁ : ℝ≥0 := min g ρA with hg₁
  have hg₁1 : 1 < g₁ := lt_min hg1 hρ1
  set γ : ℝ≥0 := NNReal.sqrt g₁ with hγdef
  have hγ1 : 1 < γ := by rw [hγdef]; rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hg₁1
  have hγγ : γ * γ = g₁ := NNReal.mul_self_sqrt g₁
  choose W hWK hWt hWu using fun l => exists_finset_containing_radius_witnesses (St.Ax l) (hthpos l) hγ1
  set E : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Ψ ∪ Finset.univ.image (fun l => T (St.var l)) ∪
    Finset.univ.image (fun l => ((St.Ax l).lawc : Desingularization.AbsorbingWords.RealHahnSeries κ)) ∪ Finset.univ.biUnion W).filter (· ≠ 0) with hEdef
  have hEK : ∀ x ∈ E, x ∈ adjoinTuple K₀ T ∧ x ≠ 0 := by
    intro x hx
    rw [hEdef, Finset.mem_filter] at hx
    refine ⟨?_, hx.2⟩
    rcases Finset.mem_union.1 hx.1 with h | h
    · rcases Finset.mem_union.1 h with h | h
      · rcases Finset.mem_union.1 h with h | h
        · exact (hΨK x h).1
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
          exact (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨_, rfl⟩)
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h
        exact ((St.Ax l).lawc).2
    · obtain ⟨l, -, h⟩ := Finset.mem_biUnion.1 h
      exact hWK l x h
  have memE : ∀ x, x ≠ 0 → (x ∈ Ψ ∨ (∃ l, x = T (St.var l)) ∨ (∃ l, x = ((St.Ax l).lawc : Desingularization.AbsorbingWords.RealHahnSeries κ)) ∨ ∃ l, x ∈ W l) →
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
  have hSg : ∀ l, ((St.Ax l).Sg : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ⊆ X.C₁.R := fun l => by
    obtain ⟨B, hBa, hSgB⟩ := St.axG l
    rw [hSgB, hX1]; exact StabilizingChartTheoremCorankZero.centerLocalization_subset_centerRing C₁ (hDB l B hBa hSgB).1
  have hlaw : ∀ l, ((St.Ax l).lawc : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ X.C₂.R := fun l => by
    by_cases h0 : ((St.Ax l).lawc : Desingularization.AbsorbingWords.RealHahnSeries κ) = 0
    · rw [h0]; exact X.C₂.R.zero_mem
    · exact (hEs _ (memE _ h0 (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))).2.1 (by
        show ‖((St.Ax l).lawc : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ ≤ 1
        exact_mod_cast (St.Ax l).law_le)
  have hco0 : ∀ l e, (St.Ax l).coeff e (0 : adjoinTuple K₀ T) = 0 := fun l e => by simp [FormalFlow.coeff, axisCoeff]
  have hU1 : ∀ i, (St.Ax (lA i)).radius < (St.Ax (lA i)).cap → ∃ (f : adjoinTuple K₀ T) (e : ℕ) (t : ℝ≥0),
      t < (St.Ax (lA i)).radius * γ ∧ ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ < ‖(St.Ax (lA i)).coeff e f‖₊ * t ^ e ∧ X.C₂.IsMonomial (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∧
      X.C₂.IsMonomial ((St.Ax (lA i)).coeff e f) := fun i hi => by
    obtain ⟨f, e, t, ht, hft, h1, h2⟩ := hWu (lA i) hi
    have hc0 : (St.Ax (lA i)).coeff e f ≠ 0 := by
      intro h0; rw [h0, nnnorm_zero, zero_mul] at hft; exact absurd hft (not_lt.2 zero_le)
    have hf0 : (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ≠ 0 := by
      intro h0
      have : f = 0 := Subtype.ext h0
      rw [this, hco0] at hc0; exact hc0 rfl
    exact ⟨f, e, t, ht, hft, (hEs _ (memE _ hf0 (Or.inr (Or.inr (Or.inr ⟨_, h1⟩))))).1,
      (hEs _ (memE _ hc0 (Or.inr (Or.inr (Or.inr ⟨_, h2⟩))))).1⟩
  have hS' : StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a := ⟨hEss, hAI, hLocalUnifAllEmbeddings, hSmallFiniteType, hFull, hN, hGa⟩
  obtain ⟨b, rb, K₀', T₁, n₁, St₁, em, hrb, hGb, hK₀', hT₁T, hT₁u, hT₁b, hF₁, hS₁, hcor₁, hιF, hΘ, htoru, htorb,
    hAx₁, hfroz₁, hV₁⟩ := hInductionDatumAtPushedVal κg hB St hS' X Y lA hSg hlaw γ hγ1 hU1 M hMtr
  obtain ⟨M₁, A₁, Ψ₁, hC₁, hOut⟩ := hLM κg hB St hS' X Y M hMle hMtr hGu b rb K₀' T₁ n₁ St₁ hrb hGb hK₀' hT₁T hT₁u
    hT₁b hF₁ hS₁ hιF hΘ htoru htorb γ hγ1
  obtain ⟨bs, hbs⟩ := hB.gauss M₁ hC₁.2.1 1 (fun _ => Y.ru) (fun _ => Y.ru_pos)
  have hGbs : IsGaussTuple (normValuation _) M₁.val ![bs 0] ![Y.ru] := by
    have e1 : (![bs 0] : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) = bs := by funext i; fin_cases i; rfl
    have e2 : (![Y.ru] : Fin 1 → ℝ≥0) = fun _ => Y.ru := by funext i; fin_cases i; rfl
    rw [e1, e2]; exact hbs
  obtain ⟨St₁', hS₁', hcor₁', hC₁', hbackX⟩ := StabilizingChart.chartAndFamilyWithAdjoinedVariables_of_adjoin_gauss (Desingularization.LogResolution.AdditiveWords.familiesExtend k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hAxisExt
    hAxisFacts hTorELU (torusStability k (Desingularization.AbsorbingWords.RealHahnSeries κ)) hB St₁ hS₁ hC₁ Y.ru_pos Y.ru_lt hGbs
  obtain ⟨s₀, u₀', c₀, hW⟩ :=
    hbackX (StabilizingChartTheoremCorankSucc.existsStabilizingChart_of_stabilizingChartTheoremAtCorank (hrec (corank Y.pushedGround (adjoinTuple K₀' (Fin.append T₁ ![bs 0]))) (by omega)) p hB St₁' hS₁' rfl hC₁')
  obtain ⟨s'', u'', c'', ⟨z₁, C'', FF'', hc'', hG'', hDen'', hΨ'', hu'', hB'', hFF'', hTor'', hAx''⟩, i₀, hi₀u⟩ :
      ∃ (s'' : ℕ) (u'' : Fin s'' → Desingularization.AbsorbingWords.RealHahnSeries κ) (c'' : Fin s'' → ℝ≥0),
        ChartAndFamilyWithAdjoinedVariables _ _ _ _ _ _ _ _ St₁ M₁ γ A₁ Ψ₁ s'' u'' c'' ∧ ∃ i₀, u'' i₀ = bs 0 :=
    ⟨1 + s₀, Fin.append ![bs 0] u₀', Fin.append ![Y.ru] c₀, hW, Fin.castAdd s₀ 0, by simp⟩
  obtain ⟨Z, hm, hF, hR₁, hZb, hR₁u, hR₁b, hGfin, hJ, hΘZ, hTorZ⟩ :=
    hOut s'' u'' c'' C'' FF'' hc'' hG'' hDen'' hΨ'' hu'' hFF'' hTor''
  have hBallOK : Z.LiftsCloseMoves := hBall k κ p hrk κg (adjoinTuple K₀ T) hSmallFiniteType hHasLocalMonomialization N a hGa n St.family nA ℓA X Y Z hFull
  have hMaxContactCover : ∃ j', Z.r j' = Y.ru := by
    refine ⟨Fin.cast hm.symm (Fin.natAdd nA i₀), ?_⟩
    have h := Z.gauss.1 (Fin.cast hm.symm (Fin.natAdd nA i₀))
    have hb : Z.b (Fin.cast hm.symm (Fin.natAdd nA i₀)) = bs 0 := by
      rw [hZb]; simp [hi₀u]
    have hr := hGbs.1 0
    simp only [Matrix.cons_val_zero] at hr
    rw [← h, hb, hr]
  obtain ⟨A₂, hA₂, hA₂c⟩ := X.secondChart_isCenterOfFiniteType
  have hA₂c' : (X.C₂.R : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = centerLocalization (normValuation _) A₂ := by rw [hA₂c]
  have hEb : ∀ ψ ∈ E, ∃ (μ : Desingularization.AbsorbingWords.RealHahnSeries κ) (e₀ : ℤ) (e : Fin Z.m → ℤ), X.C₂.IsMonomial μ ∧ ψ = μ * Y.u ^ e₀ * laurentMonomial Z.b e :=
    fun ψ hψ => ⟨ψ, 0, 0, (hEs ψ hψ).1, by simp [laurentMonomial]⟩
  obtain ⟨R₀, hR₀den, hR₀mono, hR₀u, hR₀b, hR₀Ψ, hR₀J, hR₀T, hR₀ball⟩ :=
    hBack k κ p hrk κg (adjoinTuple K₀ T) hSmallFiniteType N a hN hGa n St.family nA ℓA X Y Z hBallOK hMaxContactCover Set.univ A₂ hA₂ hA₂c'
      (fun t _ => hJ t) hΘZ hTorZ E hEb
  have hLeq : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b) :=
    ChartCast.adjoinTuple_adjoinTuple (adjoinTuple K₀ T) ![Y.u] Z.b
  have hDA' : X.C₁.HasMonomialDenominators A := by rw [hX1]; exact hDA
  have hDB' : ∀ l (B : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel κg (normValuation _) (adjoinTuple K₀ T) B →
      ((St.Ax l).Sg : Set _) = centerLocalization (normValuation _) B → X.C₁.HasMonomialDenominators B := fun l B hBa hSgB => by
    rw [hX1]; exact hDB l B hBa hSgB
  obtain ⟨hDenA, hSeesΨ, hSeesU, hDenB, ⟨FF', hFF'⟩, hTorO⟩ :=
    hOB κg hB St hS' X Y Z M A A₂ Ψ hGfin hA₂ hA₂c' hDA' hDB' R₀ hR₀den hR₀mono hR₀u hR₀b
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
  have hGK : IsGaussTuple (normValuation _) (adjoinTuple K₀ T).val (Fin.append ![Y.u] Z.b) rf := MonomialElements.isGaussTuple_of_le (le_sup_left.trans le_sup_right) hGfin
  have hRuf : Set.range (Fin.append ![Y.u] Z.b) = insert Y.u (Set.range Z.b) := range_append_singleton_eq_insert Y.u Z.b
  have hRZb : Set.range Z.b = Set.range b ∪ Set.range u'' := range_eq_union_of_eq_append_cast b u'' hm Z.b hZb
  have hC₂R₀ : X.C₂.R ≤ R₀.R := fun x hx => by
    have hx' : x ∈ centerLocalization (normValuation _) A₂ := by rw [← hA₂c']; exact hx
    exact StabilizingChartTheoremCorankZero.centerLocalization_subset_centerRing R₀ (le_sup_left.trans hR₀den.1) hx'
  have hmono₂ : ∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f := fun f hf => hf.of_le hC₂R₀ hR₀mono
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
  have hR₁R : Z.R₁.R = C''.R := by rw [hR₁]; exact ChartCast.castChart_centerRing hF C''
  have hnormb : ∀ i, ‖Z.b i‖₊ < 1 := fun i => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl] at h
    rw [h]; exact (Z.r_mem i).2
  have hnormu : ‖Y.u‖₊ < 1 := by rw [(MonomialElements.nnnorm_gaussVariable_and_scaledParams Y).1]; exact Y.ru_lt
  have hnormuf : ∀ i, ‖Fin.append ![Y.u] Z.b i‖₊ ≤ 1 := fun i => by
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this; exact hnormu.le
    · rw [Fin.append_right]; exact (hnormb i1).le
  have hQ₁ : Y.Q.fieldRange ≤ adjoinTuple K₀' T₁ := by rw [hF₁]; exact le_sup_left
  have hmemT₁ : ∀ i, T₁ i ∈ adjoinTuple K₀' T₁ := fun i =>
    (le_sup_right : adjoin k (Set.range T₁) ≤ adjoinTuple K₀' T₁) (subset_adjoin k _ ⟨i, rfl⟩)
  have hmemu : Y.u ∈ adjoinTuple K₀' T₁ := by rw [← hT₁u]; exact hmemT₁ _
  have hmemb : ∀ i, b i ∈ adjoinTuple K₀' T₁ := fun i => by rw [← hT₁b]; exact hmemT₁ _
  have hG''₀ : IsGaussTuple (normValuation _) (adjoinTuple K₀' T₁).val u'' c'' := MonomialElements.isGaussTuple_of_le (le_sup_left.trans le_sup_right) hG''
  have hγρ : γ * γ ≤ X.ρA := by rw [hγγ, hXρ]; exact min_le_right _ _
  have hγg : γ * γ ≤ g := by rw [hγγ]; exact min_le_left _ _
  have hball : ∀ i : Fin nA, ∃ (A' : FormalFlow (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b)) (iz : Fin Z.m),
      (St.Ax (lA i)).IsExtensionTo (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' ∧ A'.IsAffineOver κg ∧
      (A'.Sg : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ⊆ R₀.R ∧
      (∃ A₀ : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ), IsAffineModel κg (normValuation _) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) A₀ ∧
        (A₀ : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ⊆ (A'.Sg : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) ∧ R₀.HasMonomialDenominators A₀) ∧
      (∀ zR : R₀.R, (zR : Desingularization.AbsorbingWords.RealHahnSeries κ) = Z.b iz →
        (∀ π, IsInUnitBall (normValuation _) R₀.R R₀.x π → ∀ c : Desingularization.AbsorbingWords.RealHahnSeries κ, ‖c‖ < 1 →
          ∃ π', IsInUnitBall (normValuation _) R₀.R R₀.x π' ∧ IsFlowTranslate k (Desingularization.AbsorbingWords.RealHahnSeries κ) A' zR c (insert Y.u (Set.range Z.b)) π π') ∧
        (‖Z.b iz‖₊ < (St.Ax (lA i)).cap → ∃ S : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ s ∈ S, ‖s‖ ≤ 1) ∧
          ∀ π, IsInUnitBall (normValuation _) R₀.R R₀.x π → ∀ c : Desingularization.AbsorbingWords.RealHahnSeries κ, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) →
            ¬ ∃ π', IsInUnitBall (normValuation _) R₀.R R₀.x π' ∧ IsFlowTranslate k (Desingularization.AbsorbingWords.RealHahnSeries κ) A' zR c (insert Y.u (Set.range Z.b)) π π')) ∧
      ‖Z.b iz‖₊ ≤ (St.Ax (lA i)).cap ∧ ‖Z.b iz‖₊ < (St.Ax (lA i)).radius * g := by
    intro i
    obtain ⟨iz, hiz⟩ := hzb (em.symm i)
    have hemi : em (em.symm i) = i := em.apply_symm_apply i
    obtain ⟨-, hcap₁, -, hth₁, hco₁, hSg₁, hfix₁⟩ := hAx₁ (em.symm i)
    rw [hemi] at hcap₁ hth₁ hco₁ hSg₁
    obtain ⟨hzcap, hzth, -, -, hRA⟩ := hAx'' (em.symm i)
    rw [← hiz] at hzcap hzth hRA
    have hzK : T (St.var (lA i)) ∈ adjoinTuple K₀ T :=
      (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨_, rfl⟩)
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
    obtain ⟨A', hExt', hGA', hSgR₀, hA₀, hM⟩ := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.exists_formalFlow_extension_liftsMoves hB hAxisExt hBA X Y Z i (St.Ax (lA i))
      (T (St.var (lA i))) hzK (St.var_norm _) (St.axG _) (hlet i).2 (fun B hBa hSgB => hDB' _ B hBa hSgB) hzm hzρ hνA (hzν i) b hQ₁ hmemu hmemb
      (St₁.Ax (em.symm i)) (St₁.axG _) hco₁ hSg₁ hfix₁ u'' c'' hc'' hG''₀ C'' (hB'' _) (Z.b iz) hnorm hRA hcap₁ hF hR₁ hRZb
      hR₁u hR₁b ⟨iz, rfl⟩ R₀ hC₂R₀ hR₀b hmono₂
      (fun π hπ => (hR₀ball π hπ).elim fun π₁ h => ⟨π₁, h.1, h.2.1, fun c hc => h.2.2.2 i c hc⟩)
      (hDenB (lA i)) rf hrf hGK hLeq
    refine ⟨A', iz, hExt', hGA', hSgR₀, hA₀, hM, ?_, hlt.trans_le (mul_le_mul_of_nonneg_left (by rw [hg₁]; exact min_le_left _ _) zero_le)⟩
    rw [← hcap₁]; exact hzcap
  choose A' iz hExt hGA hSgR hA0 hM hcap hth using hball
  have hzb0 : ∀ i, Z.b i ≠ 0 := fun i h0 => by
    have h := Z.gauss.1 i
    rw [show normValuation _ (Z.b i) = ‖Z.b i‖₊ from rfl, h0, nnnorm_zero] at h
    exact absurd h.symm (ne_of_gt (Z.r_mem i).1)
  have hmemZ : ∀ y ∈ insert Y.u (Set.range Z.b), y ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b := by
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact (le_sup_left : adjoinTuple (adjoinTuple K₀ T) ![Y.u] ≤ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b)
        ((le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩))
    · exact (le_sup_right : adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)
  have hinR : ∀ y ∈ insert Y.u (Set.range Z.b), y ∈ R₀.R := by
    intro y hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hR₀u.2.1 hnormu.le
    · exact (hR₀b i).2.1 (hnormb i).le
  obtain ⟨C', hC', hRC'⟩ := ScaledCoefficients.exists_reflTransGen_isToricRefinement_scaledCoeffsIntegral hTo hB _ R₀ nA A' (fun i => Z.b (iz i)) (insert Y.u (Set.range Z.b))
    (fun i => ‖Z.b (iz i)‖₊ < (St.Ax (lA i)).cap) hGA hSgR (fun i => hR₀b _) (fun i => hzb0 _) (fun i => hnormb _) hA0
    (fun i y hy => ⟨⟨y, hmemZ y hy⟩, rfl, (hExt i).2.2 _ hy, hinR y hy⟩) hM
  have hR₀Ψ' : ∀ ψ ∈ Ψ, R₀.IsAdaptedMonomial ψ := fun ψ hψ => hR₀Ψ ψ (memE ψ (hΨK ψ hψ).2 (Or.inl hψ))
  obtain ⟨hDenAf, hSeesΨf, hSeesUf, hDenBf, ⟨FFf, hFFf⟩, hTorf⟩ :=
    hOB κg hB St hS' X Y Z M A A₂ Ψ hGfin hA₂ hA₂c' hDA' hDB' R₀ hR₀den hR₀mono hR₀u hR₀b hR₀Ψ'
      (fun t => hR₀J t (Set.mem_univ t)) hR₀T _ hLeq rfl
  rw [ScaledCoefficients.eqRec_eq_chartOfEq] at hDenAf hSeesΨf hSeesUf hDenBf hFFf hTorf
  have hchf : Relation.ReflTransGen IsToricRefinement (StabilizingChartTheoremCorankSucc.chartOfEq hLeq R₀) (StabilizingChartTheoremCorankSucc.chartOfEq hLeq C') :=
    ScaledCoefficients.reflTransGen_isToricRefinement_chartOfEq hLeq hC'
  have hk1 : ∀ c : k, c ≠ 0 → ‖algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := fun c hc => by simpa using hB.triv c hc
  obtain ⟨hCKd, hCKs, hCKst, -⟩ := hCK κg hk1 _ _ _ hchf
  have hGsw : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b)).val a 1 :=
    MonomialElements.isGaussTuple_adjoinTuple_swap hGa (MonomialElements.isGaussTuple_of_le le_sup_right hGfin)
  have hrf1 : ∀ i, 0 < rf i ∧ rf i < 1 := by
    intro i
    refine Fin.addCases (fun i0 => ?_) (fun i1 => ?_) i
    · rw [hrfdef, Fin.append_left]
      have : i0 = 0 := Subsingleton.elim _ _
      subst this
      exact ⟨Y.ru_pos, Y.ru_lt⟩
    · rw [hrfdef, Fin.append_right]; exact Z.r_mem i1
  have hSeesf : ∀ x ∈ E, (StabilizingChartTheoremCorankSucc.chartOfEq hLeq R₀).IsAdaptedMonomial x := fun x hx =>
    (StabilizingChartTheoremCorankSucc.isAdaptedMonomial_chartOfEq_iff hLeq R₀ x).2 (hR₀Ψ x hx)
  have hCG : (StabilizingChartTheoremCorankSucc.chartOfEq hLeq R₀).IsCenterOfFiniteType κg := isCenterOfFiniteType_of_hasMonomialDenominators (ChartCast.adjoinTuple_sup_adjoin_of_nnnorm_le_one hB hAaff _ hnormuf) hDenAf
  obtain ⟨zf, hzf⟩ : ∃ zf : Fin St.m → Fin (j + (1 + Z.m)), ∀ l, zf l =
      if h : ∃ i, lA i = l then Fin.natAdd j (Fin.natAdd 1 (iz h.choose)) else Fin.castAdd (1 + Z.m) (St.var l) :=
    ⟨_, fun l => rfl⟩
  refine ⟨1 + Z.m, Fin.append ![Y.u] Z.b, rf, zf, StabilizingChartTheoremCorankSucc.chartOfEq hLeq C', FFf, hrf1, hGfin, hCKd _ hDenAf,
    fun ψ hψ => hCKs _ (hSeesΨf ψ hψ), fun i => hCKs _ (hSeesUf i), fun l B hBa hSgB => hCKd _ (hDenBf l B hBa hSgB),
    fun t => ⟨(hFFf t).1, (hFFf t).2.1, hCKst N a _ hGsw (FFf t).iso (FFf t).apply_param_eq hCG (FFf t).linked (hFFf t).2.2.1⟩,
    fun Φ i hΦ => hCKst N a _ hGsw Φ.iso Φ.apply_param_eq hCG Φ.linked (hTorf Φ i hΦ), fun l => ?_⟩
  by_cases hl : ∃ i, lA i = l
  · obtain ⟨i, hi1, hi2⟩ : ∃ i, hl.choose = i ∧ lA i = l := ⟨_, rfl, hl.choose_spec⟩
    rw [hzf l, dif_pos hl, hi1]
    subst hi2
    have hval : Fin.append T (Fin.append ![Y.u] Z.b) (Fin.natAdd j (Fin.natAdd 1 (iz i))) = Z.b (iz i) := by
      rw [Fin.append_right, Fin.append_right]
    rw [hval]
    refine ⟨hcap i, hth i, fun hfr => absurd (St.isTightAt_of_rigid _ hfr) ((hact _).2 ⟨i, rfl⟩), Or.inr ⟨_, rfl⟩,
      fun A'' hA'' => ?_⟩
    have hT := ScaledCoefficients.scaledCoeffs_chartOfEq_of_isExtensionTo (Fin.append ![Y.u] Z.b) hLeq (St.Ax (lA i)) _ _ hRuf.symm (A' i) (hExt i) A'' hA''
      C' (Z.b (iz i))
    exact ⟨hT.1 (hRC' i).1, fun hlt => hT.2 ((hRC' i).2 hlt)⟩
  · rw [hzf l, dif_neg hl]
    have hval : Fin.append T (Fin.append ![Y.u] Z.b) (Fin.castAdd (1 + Z.m) (St.var l)) = T (St.var l) :=
      Fin.append_left _ _ _
    rw [hval]
    have htight : (St.Ax l).IsTightAt (St.Ax l).radius := by
      by_contra hn; exact hl ((hact l).1 hn)
    have hth0 := hthpos l
    have hzK : T (St.var l) ∈ adjoinTuple K₀ T :=
      (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨_, rfl⟩)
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
    exact ScaledCoefficients.scaledCoeffsIntegral_of_reflTransGen_isToricRefinement hTA hCK hB (adjoinTuple K₀ T) (St.Ax l) N a (T (St.var l)) (St.par l) (St.family (St.fam l))
      (Fin.append ![Y.u] Z.b) rf (StabilizingChartTheoremCorankSucc.chartOfEq hLeq R₀) (StabilizingChartTheoremCorankSucc.chartOfEq hLeq C') (FFf (St.fam l)) hchf (St.axG l) hSmallFiniteType hFull hGa hrf
      (MonomialElements.isGaussTuple_of_le le_sup_right hGfin) (St.isAx l) (St.var_norm l)
      ⟨⟨_, hzK⟩, rfl, St.expansion_adjoinedVar_eq_C l _ (St.var_mem l) ⟨_, hzK⟩ rfl⟩
      (hSeesf _ (memE _ hz0 (Or.inr (Or.inl ⟨l, rfl⟩))))
      ⟨f, e, he, hf0, heq, (hSeesf _ (memE _ hf0 (Or.inr (Or.inr (Or.inr ⟨l, hfW⟩))))).1,
        (hSeesf _ (memE _ hco0 (Or.inr (Or.inr (Or.inr ⟨l, hcoW⟩))))).1⟩
      (hFFf (St.fam l)).2.2.2 (hFFf (St.fam l)).2.1 (hFFf (St.fam l)).2.2.1
      (fun B hBa hSgB => hDenBf l B hBa hSgB) hSeesUf hz1

end

theorem outputAtCorankSuccOfLowerCorank : CorankInduction.OutputAtCorankSuccOfLowerCorank.{u} := fun _ => existsStabilizingChart_of_isSemiInvariant_norm_aeval

end PushedRefinement
end Desingularization.LogResolution.PushedBall
