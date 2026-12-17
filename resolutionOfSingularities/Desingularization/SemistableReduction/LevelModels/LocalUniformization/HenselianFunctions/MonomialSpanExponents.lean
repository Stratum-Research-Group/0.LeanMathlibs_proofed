import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BallNormStability
namespace FamilyConjugation
namespace AdditiveSystemSolutions
variable {F : Type u} [Field F] {e q : ℕ}

noncomputable def xPowAdd (q : ℕ) (g : Fin e → MvPolynomial (Fin e) F) (l : Fin e) : MvPolynomial (Fin e) F :=
  X l ^ q + g l

def monomialsExponentsLt (F : Type u) [Field F] (e q : ℕ) : Set (MvPolynomial (Fin e) F) :=
  {m | ∃ α : Fin e →₀ ℕ, (∀ l, α l < q) ∧ m = monomial α 1}

theorem monomialsExponentsLt_finite : (monomialsExponentsLt F e q).Finite := by
  refine (Set.finite_range fun β : Fin e → Fin q =>
    (monomial (Finsupp.equivFunOnFinite.symm fun l => (β l : ℕ)) (1 : F))).subset ?_
  rintro _ ⟨α, hα, rfl⟩
  refine ⟨fun l => ⟨α l, hα l⟩, ?_⟩
  congr 1
  ext l; simp

theorem monomial_mem_span_monomialsExponentsLt (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    ∀ n (α : Fin e →₀ ℕ), α.degree < n →
      monomial α (1 : F) ∈ Submodule.span (Algebra.adjoin F (Set.range (xPowAdd q g))) (monomialsExponentsLt F e q) := by
  intro n
  induction n with
  | zero => intro α h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro α hα
    by_cases hlow : ∀ l, α l < q
    · exact Submodule.subset_span ⟨α, hlow, rfl⟩
    push Not at hlow
    obtain ⟨l, hl⟩ := hlow
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg l)
    set β := α - Finsupp.single l q with hβ
    have hαβ : α = β + Finsupp.single l q := by
      ext i
      simp only [hβ, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases h : i = l
      · subst h; simp only [Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne h]
    have hdeg : β.degree + q = α.degree := by
      rw [hαβ, map_add, Finsupp.degree_single]
    have hβn : β.degree < n := by omega
    have e0 : monomial (β + Finsupp.single l q) (1 : F) = monomial β 1 * X l ^ q := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
    have e1 : monomial α (1 : F) = xPowAdd q g l * monomial β 1 - monomial β 1 * g l := by
      rw [hαβ, e0, xPowAdd]; ring
    rw [e1]
    refine Submodule.sub_mem _ ?_ ?_
    · have e2 : xPowAdd q g l * monomial β 1 = (⟨xPowAdd q g l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ :
          Algebra.adjoin F (Set.range (xPowAdd q g))) • monomial β (1 : F) := rfl
      rw [e2]; exact Submodule.smul_mem _ _ (ih β hβn)
    · rw [(g l).as_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      rw [monomial_mul, one_mul]
      have e3 : monomial (β + m) (coeff m (g l)) = coeff m (g l) • monomial (β + m) (1 : F) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [e3]
      refine Submodule.smul_of_tower_mem _ _ (ih _ ?_)
      have hm' : m.degree ≤ (g l).totalDegree := le_totalDegree hm
      have := hg l
      rw [map_add]; omega

theorem span_monomialsExponentsLt_eq_top (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    Submodule.span (Algebra.adjoin F (Set.range (xPowAdd q g))) (monomialsExponentsLt F e q) = ⊤ := by
  rw [eq_top_iff]; intro p _
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [show monomial m (coeff m p) = coeff m p • monomial m (1 : F) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_of_tower_mem _ _ (monomial_mem_span_monomialsExponentsLt g hg _ m (Nat.lt_succ_self _))

theorem module_finite_adjoin_xPowAdd (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ l, (g l).totalDegree < q) :
    Module.Finite (Algebra.adjoin F (Set.range (xPowAdd q g))) (MvPolynomial (Fin e) F) :=
  ⟨⟨monomialsExponentsLt_finite.toFinset, by rw [Set.Finite.coe_toFinset]; exact span_monomialsExponentsLt_eq_top g hg⟩⟩

end AdditiveSystemSolutions
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
