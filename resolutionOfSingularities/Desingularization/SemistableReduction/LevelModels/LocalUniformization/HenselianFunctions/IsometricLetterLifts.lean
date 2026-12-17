import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionEquality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedLetters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismLetters
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0} [CompleteSpace Ω] [IsAlgClosed Ω]

noncomputable def liftOneParameter {e : ℕ} (i₀ : Fin e) (A : EntireLetter k v Ω 1) : EntireLetter k v Ω e where
  act P s := A.act P ![s i₀]
  hf f hf0 := by
    obtain ⟨c, hc, g, hg, hact⟩ := A.hf f hf0
    let ρ : MvPolynomial (Fin 1) v.integer →+* MvPolynomial (Fin e) v.integer := (rename fun _ => i₀).toRingHom
    have hρ : ∀ x ∈ extendedMaximalIdeal v v.integer 1, ρ x ∈ extendedMaximalIdeal v v.integer e := by
      intro x hx
      have : extendedMaximalIdeal v v.integer 1 ≤ (extendedMaximalIdeal v v.integer e).comap ρ := by
        rw [extendedMaximalIdeal, Ideal.span_le]
        rintro _ ⟨r, hr, rfl⟩
        show ρ (C r) ∈ extendedMaximalIdeal v v.integer e
        simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
        exact Ideal.subset_span ⟨r, hr, rfl⟩
      exact this hx
    refine ⟨c, hc, fun π => g (π.comp ρ), ?_, fun P s hP hs => ?_⟩
    · have := henselianFunction_comp ρ hρ hg
      simpa [ρ, rename_C] using this
    · have e1 : (evalPoint (restrictPoint P v.integer) s).comp ρ = evalPoint (restrictPoint P v.integer) ![s i₀] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [ρ, evalPoint]
        · intro l; fin_cases l; simp [ρ, evalPoint]
      simp only
      rw [e1]
      exact hact P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)

theorem act_liftOneParameter {e : ℕ} (i₀ : Fin e) (A : EntireLetter k v Ω 1) (P : L →ₐ[k] Ω) (s : Fin e → Ω) :
    (liftOneParameter i₀ A).act P s = A.act P ![s i₀] := rfl

end

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem preservesValuation_of_isIsometricPoint {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsIsometricPoint (restrictValuation (normValuation Ω) L) P) : PreservesValuation (normValuation Ω) P :=
  fun f => hP f

theorem isIsometricPoint_of_preservesValuation {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) : IsIsometricPoint (restrictValuation (normValuation Ω) L) P :=
  fun f => hP f

theorem nonempty_adjoinedLetters [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω)
    (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ} (FF : Fin n → ParameterFamily K a)
    {nA : ℕ} (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) (hLet : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {e : ℕ} (he : 1 ≤ e) (Θ Θi : EntireLetter k (restrictValuation (normValuation Ω) K) Ω e)
    (hgr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGradedTrivialLetter k Ω Θ ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGradedTrivialLetter k Ω Θi) : Nonempty (AdjoinedLetters K a FF ℓA Θ Θi) := by
  have hLE := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.lettersExtendToGaussExtension k Ω hB K N a hK hG
  have hFL := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.familyActsByLetters k Ω hB K N a hK
  have hΘ : ∀ b : Bool, ∃ ℓ' : EntireLetter k (adjoinValuation K a) Ω e, ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinParams K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro b
    refine hLE e (if b then Θ else Θi) fun P s hP hs f hf => ?_
    cases b
    · exact hgr.2 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
    · exact hgr.1 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
  have hA : ∀ l, ∃ ℓ' : EntireLetter k (adjoinValuation K a) Ω 1, ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinParams K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro l
    obtain ⟨t, j, hl⟩ := hLet l
    exact hLE 1 (ℓA l) hl.2.1
  choose Θ' hΘ' using hΘ
  choose A₁ hA₁ using hA
  choose φ' hφ' using fun (b : Bool) (t : Fin n) => hFL (FF t) e b
  have he' : 0 < e := he
  refine ⟨{ he := he', Θ' := Θ', φ' := φ', A' := fun l => liftOneParameter ⟨0, he'⟩ (A₁ l), hΘ := ?_, hA := ?_, hφ := ?_ }⟩
  · intro b P s hP hs
    exact hΘ' b P s (preservesValuation_of_isIsometricPoint hP) hs
  · intro l P s hP hs
    have hs' : ∀ i, ‖(![s ⟨0, he'⟩] : Fin 1 → Ω) i‖ ≤ 1 := fun i => by fin_cases i; simpa using hs _
    obtain ⟨h1, h2⟩ := hA₁ l P ![s ⟨0, he'⟩] (preservesValuation_of_isIsometricPoint hP) hs'
    exact ⟨fun f => by rw [act_liftOneParameter]; exact h1 f, fun i f hf => by rw [act_liftOneParameter]; exact h2 i f hf⟩
  · intro b t P s j hj hjP f
    exact hφ' b t P s j hj hjP f

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart
