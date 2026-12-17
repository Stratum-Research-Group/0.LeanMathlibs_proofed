import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LambdaSeries
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

theorem isometry_of_mem_group (g : Q ≃ₐ[k] Q) (hg : MemValueGroup g) (x : Q) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_norm_sub_lt (hg x hx)

theorem isometry_symm (g : Q ≃ₐ[k] Q) (hg : ∀ x, ‖g x‖ = ‖x‖) (x : Q) : ‖g.symm x‖ = ‖x‖ := by
  have h := hg (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem hasBoundedCoeffs_sum_smul {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries σ Q) (hf : ∀ l, IsBounded (f l)) :
    IsBounded (∑ l, c l • f l) :=
  hasBoundedCoeffs_sum _ _ fun l _ => hasBoundedCoeffs_smul _ (hf l)

variable [CompleteSpace Q]

theorem eval_sum_smul {a : σ → Q} (ha : ∀ m, ‖a m‖ < 1) {ι : Type*} (s : Finset ι) (c : ι → Q)
    (f : ι → MvPowerSeries σ Q) (hf : ∀ l, IsBounded (f l)) :
    evalAt a (∑ l ∈ s, c l • f l) = ∑ l ∈ s, c l * evalAt a (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      eval_add ha (hasBoundedCoeffs_smul _ (hf b)) (hasBoundedCoeffs_sum _ _ fun l _ => hasBoundedCoeffs_smul _ (hf l)), ih,
      smul_eq_C_mul, eval_mul ha (hasBoundedCoeffs_C _) (hf b), eval_C]

end

section
variable {P : Type u} [Field P]

theorem eval_ringHom (AA : Subring P) (K' : Subfield P) (hK : ∀ c ∈ K', c ∈ AA) (ψ : AA →+* P)
    (hψ : ∀ c (hc : c ∈ K'), ψ ⟨c, hK c hc⟩ = c) {M : ℕ} (xs : Fin M → AA)
    (G : MvPolynomial (Fin M) P) (hG : ∀ I, G.coeff I ∈ K') :
    ∃ hm : MvPolynomial.eval (fun l => (xs l : P)) G ∈ AA,
      ψ ⟨_, hm⟩ = MvPolynomial.eval (fun l => ψ (xs l)) G := by
  classical
  let w : AA := ∑ d ∈ G.support, ⟨G.coeff d, hK _ (hG d)⟩ * ∏ i, xs i ^ d i
  have hw : (w : P) = MvPolynomial.eval (fun l => (xs l : P)) G := by
    rw [MvPolynomial.eval_eq']; simp [w]
  refine ⟨hw ▸ w.2, ?_⟩
  have e : (⟨_, hw ▸ w.2⟩ : AA) = w := Subtype.ext hw.symm
  rw [e, MvPolynomial.eval_eq']
  simp only [w, map_sum, map_mul, map_prod, map_pow]
  exact Finset.sum_congr rfl fun d _ => by rw [hψ _ (hG d)]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LambdaSeries
