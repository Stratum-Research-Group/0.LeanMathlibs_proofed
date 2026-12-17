import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
import Desingularization.LogResolution.StableChartRefinement.LetterWords
import Desingularization.LogResolution.HahnFieldEmbeddings.LetterExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.LetterOfFamily
import Desingularization.LogResolution.HahnFieldEmbeddings.IntegerMapPresentedFunction
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0} [CompleteSpace Ω] [IsAlgClosed Ω]

noncomputable def padLetter {e : ℕ} (i₀ : Fin e) (A : ParametrizedPointMap k v Ω 1) : ParametrizedPointMap k v Ω e where
  act P s := A.act P ![s i₀]
  gr := A.gr
  gr_ok := A.gr_ok
  lnk P s hP hs := A.lnk P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)
  hf f hf0 := by
    obtain ⟨c, hc, g, hg, hact⟩ := A.hf f hf0
    let ρ : MvPolynomial (Fin 1) v.integer →+* MvPolynomial (Fin e) v.integer := (rename fun _ => i₀).toRingHom
    have hρ : ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer 1, ρ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e := by
      intro x hx
      have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer 1 ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e).comap ρ := by
        rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
        rintro _ ⟨r, hr, rfl⟩
        show ρ (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e
        simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
        exact Ideal.subset_span ⟨r, hr, rfl⟩
      exact this hx
    refine ⟨c, hc, fun π => g (π.comp ρ), ?_, fun P s hP hs => ?_⟩
    · have hle : A.gr.toSubring ≤ v.integer := fun c hc => A.gr_ok.2 c hc
      have := isPresentedFunctionWithResidue_comp ρ hρ (IsPresentedFunction.isGround_groundPolynomial_of_map_C hle le_rfl ρ fun r => by simp [ρ]; rfl) hg
      simpa [ρ, rename_C] using this
    · have e1 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp ρ = Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) ![s i₀] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
        · intro l; fin_cases l; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
      simp only
      rw [e1]
      exact hact P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)

theorem padLetter_act {e : ℕ} (i₀ : Fin e) (A : ParametrizedPointMap k v Ω 1) (P : L →ₐ[k] Ω) (s : Fin e → Ω) :
    (padLetter i₀ A).act P s = A.act P ![s i₀] := rfl

end

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem preservesValuation_of_isIsometricPoint {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P) : PreservesValuation (normValuation Ω) P :=
  fun f => hP f

theorem isIsometricPoint_of_preservesValuation {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P :=
  fun f => hP f

theorem nonempty_extendedLetters [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    (hV : IsValuedFunctionFieldOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) (hLet : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {e : ℕ} (he : 1 ≤ e) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hgr : Desingularization.LogResolution.PushedBall.IsLeadingTermTrivial k Ω Θ ∧ Desingularization.LogResolution.PushedBall.IsLeadingTermTrivial k Ω Θi)
    (hgΘ : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) : Nonempty (ExtendedLetters K a FF ℓA Θ Θi) := by
  have hLE := Desingularization.LogResolution.AdditiveWords.letterExtendsToAdjoin k Ω κg hB K N a hV.1 hG
  have hFL := Desingularization.LogResolution.AdditiveWords.familyDefinesLetter k Ω κg hB K N a hV hG
  have hΘ : ∀ b : Bool, ∃ ℓ' : ParametrizedPointMap k (adjoinValuation K a) Ω e, ℓ'.gr = groundComapSubfield κg (adjoinTuple K a) ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro b
    refine hLE e (if b then Θ else Θi) (fun P s hP hs f hf => ?_) (by cases b; exacts [hgΘ.2, hgΘ.1])
    cases b
    · exact hgr.2 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
    · exact hgr.1 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
  have hA : ∀ l, ∃ ℓ' : ParametrizedPointMap k (adjoinValuation K a) Ω 1, ℓ'.gr = groundComapSubfield κg (adjoinTuple K a) ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro l
    obtain ⟨t, j, hl⟩ := hLet l
    exact hLE 1 (ℓA l) hl.2.1 hl.2.2.2
  choose Θ' gΘ hΘ' using hΘ
  choose A₁ gA hA₁ using hA
  choose φ' gφ hφ' using fun (b : Bool) (t : Fin n) => hFL (FF t) e b
  have he' : 0 < e := he
  refine ⟨{ he := he', Θ' := Θ', φ' := φ', A' := fun l => padLetter ⟨0, he'⟩ (A₁ l), hΘ := ?_, hA := ?_, hφ := ?_, gr := ⟨gΘ, gφ, gA⟩ }⟩
  · intro b P s hP hs
    exact hΘ' b P s (preservesValuation_of_isIsometricPoint hP) hs
  · intro l P s hP hs
    have hs' : ∀ i, ‖(![s ⟨0, he'⟩] : Fin 1 → Ω) i‖ ≤ 1 := fun i => by fin_cases i; simpa using hs _
    obtain ⟨h1, h2⟩ := hA₁ l P ![s ⟨0, he'⟩] (preservesValuation_of_isIsometricPoint hP) hs'
    exact ⟨fun f => by rw [padLetter_act]; exact h1 f, fun i f hf => by rw [padLetter_act]; exact h2 i f hf⟩
  · intro b t P s j hj hjP f
    exact hφ' b t P s j hj hjP f

end Desingularization.LogResolution.PushedBall.ChartPointTower
