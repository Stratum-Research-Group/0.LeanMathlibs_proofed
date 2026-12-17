import Desingularization.LogResolution.AdditivePolynomials.LiftedTaylorSubstitution
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

theorem norm_apply_of_trivialOnGraded (g : Q ≃ₐ[k] Q) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) (x : Q) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem norm_symm_apply_of_norm_apply (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem hasBoundedCoeffs_sum_smul {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries σ Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ l, c l • f l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf l)

variable [CompleteSpace Q]

theorem evalTsum_sum_smul {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {ι : Type*} (s : Finset ι) (c : ι → Q)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ l ∈ s, c l • f l) = ∑ l ∈ s, c l * Desingularization.NonarchimedeanAnalysis.evalTsum a (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf b)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf l)), ih,
      smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hf b), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

end

section
variable {P : Type u} [Field P]

theorem ringHom_eval_comm_of_fixes_coeffs (AA : Subring P) (K' : Subfield P) (hK : ∀ c ∈ K', c ∈ AA) (ψ : AA →+* P)
    (hψ : ∀ c (hc : c ∈ K'), ψ ⟨c, hK c hc⟩ = c) {M : ℕ} (xs : Fin M → AA)
    (G : MvPolynomial (Fin M) P) (hG : ∀ I, G.coeff I ∈ K') :
    ∃ hm : MvPolynomial.eval (fun l => (xs l : P)) G ∈ AA,
      ψ ⟨_, hm⟩ = MvPolynomial.eval (fun l => ψ (xs l)) G := by
  classical
  let w : AA := ∑ d ∈ G.support, ⟨G.coeff d, hK _ (hG d)⟩ * ∏ i, xs i ^ d i
  have hw : (w : P) = MvPolynomial.eval (fun l => (xs l : P)) G := by
    rw [MvPolynomial.eval_eq']
    simp [w]
  refine ⟨hw ▸ w.2, ?_⟩
  have e : (⟨_, hw ▸ w.2⟩ : AA) = w := Subtype.ext hw.symm
  rw [e, MvPolynomial.eval_eq']
  simp only [w, map_sum, map_mul, map_prod, map_pow]
  exact Finset.sum_congr rfl fun d _ => by rw [hψ _ (hG d)]

end

end Desingularization.LogResolution.AnalyticFrames.LiftedTaylorSubstitution
