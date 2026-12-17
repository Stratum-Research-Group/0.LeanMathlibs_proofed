import Desingularization.LogResolution.FormalFlows.ChartDataOfEmbeddings
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace FieldRangeComposition
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem exists_lt_one_norm_sub_le_of_isInUnitBall {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (hπ : IsInUnitBall (normValuation Ω) S x π) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ f : S, ‖π f - f‖ ≤ θ := by
  obtain ⟨θ, hθ1, hθ2⟩ := hπ.1
  exact ⟨θ, by exact_mod_cast hθ1, fun f => by exact_mod_cast hθ2 f⟩

theorem exists_subalgebra_hasIdentityPrinciple_isAdmissible [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (Qb ϑ : L →ₐ[k] Ω) (H₀ : Set L)
    (B₀ : Subalgebra k Ω) (hB₀ : B₀ = Algebra.adjoin k ((fun f => Qb f) '' H₀))
    (hle : ∀ y ∈ Algebra.adjoin k H₀, ‖ϑ y‖ ≤ 1)
    (hlt : ∀ y ∈ Algebra.adjoin k H₀, ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
    (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (hR₁ : (R₁.R : Set Ω) = centerLocalization (normValuation Ω) B₀)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange)
    (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' H₀)))
    {κ : Subfield Ω} (hκ : IsFFiniteSubfield κ) (hκB : ∀ c ∈ κ, c ∈ B₀) (hG₁ : R₁.IsCenterOfFiniteType κ) (hF : IsFull (normValuation Ω) Qb.fieldRange)
    {M : ℕ} (d d0 : Fin M → Ω) (hGd : IsGaussTuple (normValuation Ω) Qb.fieldRange.val d 1)
    (hGd0 : IsGaussTuple (normValuation Ω) ϑ.fieldRange.val d0 1) (S : Subalgebra k Ω) (hS : C'.R ≤ S) (U : Finset Ω)
    (hU : ∀ u ∈ U, ∃ p q : MvPolynomial (Fin M) B₀, ‖aevalOverSubalgebra B₀ d q‖ = 1 ∧ u = aevalOverSubalgebra B₀ d p / aevalOverSubalgebra B₀ d q ∧
      ∀ α, (∃ h : L, Qb h = ((p.coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) ∧ (∃ h : L, Qb h = ((q.coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖)) :
    ∃ (A : Subalgebra k Ω) (ψ : A →ₐ[k] Ω), A ≤ centerSubalgebraSupAdjoin R₁ d ∧
    IdentityPrinciple.HasIdentityPrinciple κ A ∧ (↑U : Set Ω) ⊆ A ∧ (∀ i, d i ∈ A) ∧ (∀ h ∈ H₀, Qb h ∈ A) ∧
    (∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) ∧ (∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) ∧
    Desingularization.HenselianFunctions.IsAdmissible (IdentityPrinciple.normLtOneIdeal A) (ψ : A →+* Ω) ∧
    (∀ (f : L) (f' : A), (f' : Ω) = Qb f → ψ f' = ϑ f ∧ ϑ f ∈ C'.R) ∧
    (∀ i (f' : A), (f' : Ω) = d i → ψ f' = d0 i) ∧
    ∀ (π : S →ₐ[k] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ d' : Fin M → Ω, (∀ i, ‖d' i - d0 i‖ < 1) →
      ∃ χ : A →ₐ[k] Ω, (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖χ f - ψ f‖ ≤ θu) ∧
        (∀ (f : L) (f' : A) (z : S), (f' : Ω) = Qb f → (z : Ω) = ϑ f → χ f' = π z) ∧
        ∀ i (f' : A), (f' : Ω) = d i → χ f' = d' i := by
  have hBR : ∀ x ∈ B₀, x ∈ R₁.R := fun x hx => by
    have : x ∈ (R₁.R : Set Ω) := by rw [hR₁]; exact mem_centerLocalization_of_mem hx
    exact this
  have hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1 := fun x hx => norm_le_one_of_mem_centerRing R₁ x (hBR x hx)
  let D := chartDataOfEmbeddings Qb ϑ H₀ B₀ hB₀ hB1 hle hlt C' hC' d d0 hGd hGd0
  have hmem : ∀ f : L, Qb f ∈ D.L₁ := fun f => (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩ : Qb f ∈ Qb.fieldRange)
  have hσ : ∀ (x : D.L₁) (y : L), (x : Ω) = Qb y → D.σ x = ϑ y := fun x y h => compSymmFieldRange_apply Qb ϑ x y h
  have hpres : ∀ (b : D.B₀) (h : L), Qb h = (b : Ω) → ‖ϑ h‖ = ‖Qb h‖ → ‖D.embeddingOnBase b‖ = ‖(b : Ω)‖ := by
    intro b h hb hn
    rw [ExtensionData.embeddingOnBase_apply, hσ _ h hb.symm, hn, hb]
  have hUA : ∀ u ∈ U, u ∈ D.pullbackSubalgebra ∧ ∀ f : D.pullbackSubalgebra, (f : Ω) = u → ‖(f : Ω)‖ = 1 → ‖D.embeddingOnPullback f‖ = 1 := by
    intro u hu
    obtain ⟨p, q, hq, hpq, hc⟩ := hU u hu
    have hq' : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖ := fun α => by
      obtain ⟨h, h1, h2⟩ := (hc α).2; exact hpres _ h h1 h2
    have hp' : ∀ α, ‖D.embeddingOnBase (p.coeff α)‖ = ‖((p.coeff α : D.B₀) : Ω)‖ := fun α => by
      obtain ⟨h, h1, h2⟩ := (hc α).1; exact hpres _ h h1 h2
    refine ⟨hpq ▸ D.div_mem_pullbackSubalgebra p q hq hq', fun f hf h1 => ?_⟩
    exact D.norm_embeddingOnPullback_eq_one_of_eq_div p q hq (fun α => ⟨hq' α, hp' α⟩) f (hf.trans hpq) h1
  refine ⟨D.pullbackSubalgebra, D.embeddingOnPullback, D.pullbackSubalgebra_le_centerSubalgebra R₁.R hBR, D.hasIdentityPrinciple hκ (fun c hc => D.mem_pullbackSubalgebra_of_mem_baseSubalgebra ⟨c, D.hB₀L c (hκB c hc)⟩ (hκB c hc))
      (fun x hx => norm_le_one_of_mem_centerSubalgebra_sup_adjoin D.norm_gaussVars (norm_le_one_of_mem_centerRing R₁) (D.pullbackSubalgebra_le_centerSubalgebra R₁.R hBR hx)) (isFull_adjoinTuple ⟨_, hG₁.choose_spec.1⟩ hF hGd), fun u hu => (hUA u hu).1, D.gaussVars_mem_pullbackSubalgebra,
    fun h hh => D.mem_pullbackSubalgebra_of_mem_baseSubalgebra ⟨Qb h, hmem h⟩
      (show Qb h ∈ B₀ by rw [hB₀]; exact Algebra.subset_adjoin ⟨h, hh, rfl⟩),
    fun f hf h1 => (hUA _ hf).2 f rfl h1, D.inv_mem_pullbackSubalgebra, D.isAdmissible_normLtOneIdeal, fun f f' hf => ⟨?_, ?_⟩, D.embeddingOnPullback_apply_of_eq_gaussVars, ?_⟩
  · rw [D.embeddingOnPullback_apply_of_eq_coe ⟨Qb f, hmem f⟩ f' hf]
    exact hσ _ f rfl
  · have hm := D.embedding_mem_centerRing_of_coe_eq ⟨Qb f, hmem f⟩ f' hf
    have e : D.σ ⟨Qb f, hmem f⟩ = ϑ f := hσ _ f rfl
    rw [e] at hm; exact hm
  · intro π hπ d' hd'
    obtain ⟨χ, h1, h2, h3⟩ := D.exists_algHom_near_embeddingOnPullback S hS π (exists_lt_one_norm_sub_le_of_isInUnitBall hπ) d' hd'
    refine ⟨χ, h1, fun f f' z hf hz => h2 ⟨Qb f, hmem f⟩ f' z hf ?_, h3⟩
    rw [hz]; exact (hσ _ f rfl).symm

end
end FieldRangeComposition
end Desingularization.LogResolution.AdditiveWords
