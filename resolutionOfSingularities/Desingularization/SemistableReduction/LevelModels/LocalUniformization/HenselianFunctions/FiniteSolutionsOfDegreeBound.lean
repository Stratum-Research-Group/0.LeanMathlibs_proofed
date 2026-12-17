import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LowerTermsDegreeBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FreeQuotientByMonicPowers
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

section
variable {R : Type*} [CommRing R] {F : Type u} [Field F] {e M : ℕ}

theorem totalDegree_map_lt_of_lowerTermsDegreeBound {q : ℕ} (hq : 0 < q) {P : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)} (h : LowerTermsDegreeBound q P)
    (π : MvPolynomial (Fin M) R →+* F) : (MvPolynomial.map π P).totalDegree < q := by
  rw [totalDegree, Finset.sup_lt_iff (by simpa using hq)]
  intro d hd
  have := (h d (support_map_subset _ _ hd)).1
  rw [Finsupp.degree_apply] at this
  exact this

theorem finite_solutions_of_lowerTermsDegreeBound {q : ℕ} (hq : 0 < q) (Lo : Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin M) R))
    (hLo : ∀ l, LowerTermsDegreeBound q (Lo l)) (π : MvPolynomial (Fin M) R →+* F) :
    {z' : Fin e → F | ∀ l, z' l ^ q + eval₂ π z' (Lo l) = 0}.Finite := by
  classical
  set P : Fin e → MvPolynomial (Fin e) F := fun l => MvPolynomial.map π (Lo l) with hPdef
  set I : Ideal (MvPolynomial (Fin e) F) := Ideal.span (Set.range fun i => X i ^ q + P i) with hI
  obtain ⟨h1, h2⟩ := quotientByMonicPowersFree F e q P hq (fun i => Or.inr (totalDegree_map_lt_of_lowerTermsDegreeBound hq (hLo i) π))
  haveI := h1
  haveI := h2
  set S := {z' : Fin e → F | ∀ l, z' l ^ q + eval₂ π z' (Lo l) = 0}
  have hker : ∀ z' ∈ S, ∀ x ∈ I, (aeval z' : MvPolynomial (Fin e) F →ₐ[F] F) x = 0 := by
    intro z' hz x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      simp only [map_add, map_pow, aeval_X, P]
      rw [MvPolynomial.aeval_def, eval₂_map]
      simpa using hz i
    · simp
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro c x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let f : S → (MvPolynomial (Fin e) F ⧸ I →ₐ[F] F) := fun z =>
    Ideal.Quotient.liftₐ I (aeval z.1) (hker z.1 z.2)
  have hf : Function.Injective f := by
    intro z₁ z₂ h
    apply Subtype.ext
    funext i
    have := congrArg (fun g => g (Ideal.Quotient.mk I (X i))) h
    simpa [f, Ideal.Quotient.liftₐ_apply] using this
  haveI : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

end

theorem exists_uniform_lt_one_of_finite {X : Type*} (s : Set X) (hs : s.Finite) (Pr : X → ℝ → Prop)
    (hmono : ∀ x θ θ', θ ≤ θ' → Pr x θ → Pr x θ') (h : ∀ x ∈ s, ∃ θ, θ < 1 ∧ Pr x θ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ s, Pr x θ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, fun x hx => absurd hx (Set.notMem_empty x)⟩
  | @insert x s hx hsf ih =>
    obtain ⟨θ₁, h01, h11, h21⟩ := ih fun y hy => h y (Set.mem_insert_of_mem _ hy)
    obtain ⟨θ₂, h12, h22⟩ := h x (Set.mem_insert _ _)
    refine ⟨max θ₁ θ₂, le_max_of_le_left h01, max_lt h11 h12, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact hmono _ _ _ (le_max_right _ _) h22
    · exact hmono _ _ _ (le_max_left _ _) (h21 y hy)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions
