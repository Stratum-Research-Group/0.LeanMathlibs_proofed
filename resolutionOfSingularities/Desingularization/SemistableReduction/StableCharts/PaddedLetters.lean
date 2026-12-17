import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.HenselianFunctionUniqueness
import Desingularization.SemistableReduction.StableCharts.WordRelations
import Desingularization.SemistableReduction.EquivariantFamilies.ActionGaussExtension
import Desingularization.SemistableReduction.EquivariantFamilies.AutomorphismAction
open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.TowerOverChart
open Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap Desingularization.SemistableReduction.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0} [CompleteSpace Ω] [IsAlgClosed Ω]

noncomputable def padLetter {e : ℕ} (i₀ : Fin e) (A : HenselianPointAction k v Ω 1) : HenselianPointAction k v Ω e where
  act P s := A.act P ![s i₀]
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
    · have := isHenselianFunctionWithResidue_comp_ringHom ρ hρ hg
      simpa [ρ, rename_C] using this
    · have e1 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp ρ = Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) ![s i₀] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
        · intro l; fin_cases l; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
      simp only
      rw [e1]
      exact hact P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)

theorem pad_act {e : ℕ} (i₀ : Fin e) (A : HenselianPointAction k v Ω 1) (P : L →ₐ[k] Ω) (s : Fin e → Ω) :
    (padLetter i₀ A).act P s = A.act P ![s i₀] := rfl

end

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem over_of_isPointOverValuation {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsPointOverValuation (Desingularization.restrict (normValuation Ω) L) P) : IsOverValuation (normValuation Ω) P :=
  fun f => hP f

theorem isPointOverValuation_of_over {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) : IsPointOverValuation (Desingularization.restrict (normValuation Ω) L) P :=
  fun f => hP f

theorem nonempty_extendedLetters [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω)
    (hK : Algebra.EssFiniteType k K) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ} (FF : Fin n → IsometricFamily K a)
    {nA : ℕ} (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1) (hLet : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {e : ℕ} (he : 1 ≤ e) (Θ Θi : HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hgr : Desingularization.SemistableReduction.FormalFlows.IsGradedTrivial k Ω Θ ∧ Desingularization.SemistableReduction.FormalFlows.IsGradedTrivial k Ω Θi) : Nonempty (ExtendedLetters K a FF ℓA Θ Θi) := by
  have hLE := Desingularization.SemistableReduction.EquivariantActions.actionsExtendToGaussExtension k Ω hB K N a hK hG
  have hFL := Desingularization.SemistableReduction.EquivariantActions.existsActionOfFamily k Ω hB K N a hK
  have hΘ : ∀ b : Bool, ∃ ℓ' : HenselianPointAction k (adjoinValuation K a) Ω e, ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (inclusionAdjoin K a f) = (if b then Θ else Θi).act (P.comp (inclusionAdjoin K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro b
    refine hLE e (if b then Θ else Θi) fun P s hP hs f hf => ?_
    cases b
    · exact hgr.2 P s (isPointOverValuation_of_over hP) hs f hf
    · exact hgr.1 P s (isPointOverValuation_of_over hP) hs f hf
  have hA : ∀ l, ∃ ℓ' : HenselianPointAction k (adjoinValuation K a) Ω 1, ∀ P s, IsOverValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (inclusionAdjoin K a f) = (ℓA l).act (P.comp (inclusionAdjoin K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro l
    obtain ⟨t, j, hl⟩ := hLet l
    exact hLE 1 (ℓA l) hl.2.1
  choose Θ' hΘ' using hΘ
  choose A₁ hA₁ using hA
  choose φ' hφ' using fun (b : Bool) (t : Fin n) => hFL (FF t) e b
  have he' : 0 < e := he
  refine ⟨{ he := he', Θ' := Θ', φ' := φ', A' := fun l => padLetter ⟨0, he'⟩ (A₁ l), hΘ := ?_, hA := ?_, hφ := ?_ }⟩
  · intro b P s hP hs
    exact hΘ' b P s (over_of_isPointOverValuation hP) hs
  · intro l P s hP hs
    have hs' : ∀ i, ‖(![s ⟨0, he'⟩] : Fin 1 → Ω) i‖ ≤ 1 := fun i => by fin_cases i; simpa using hs _
    obtain ⟨h1, h2⟩ := hA₁ l P ![s ⟨0, he'⟩] (over_of_isPointOverValuation hP) hs'
    exact ⟨fun f => by rw [pad_act]; exact h1 f, fun i f hf => by rw [pad_act]; exact h2 i f hf⟩
  · intro b t P s j hj hjP f
    exact hφ' b t P s j hj hjP f

end Desingularization.SemistableReduction.FormalFlows.TowerOverChart
