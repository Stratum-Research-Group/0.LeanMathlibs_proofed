import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharHahnFields
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.LevelIdeals

theorem eq_parameters_p_of_charP (kk κ : Type u) [Field kk] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] (p : ℕ) [CharP kk p] : p = TeichmullerSeries.Parameters.p κ := by
  have hκ : CharP κ p := charP_of_injective_algebraMap (algebraMap kk κ).injective p
  exact CharP.eq κ hκ TeichmullerSeries.Parameters.char

theorem normValuation_natCast_p_lt_one (kk : Type u) {κ : Type u} [Field kk] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] (p : ℕ) [CharP kk p] :
    normValuation (OfResidueField κ) ((p : ℕ) : OfResidueField κ) < 1 := by
  rw [eq_parameters_p_of_charP kk κ p]
  exact TeichmullerSeries.norm_natCast_p_lt_one

theorem prime_eq_of_normValuation_lt_one {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : normValuation Ω ((p : ℕ) : Ω) < 1) (h2 : normValuation Ω ((q : ℕ) : Ω) < 1) : p = q := by
  by_contra hne
  have hp1 : ‖((p : ℕ) : Ω)‖ < 1 := h1
  have hq1 : ‖((q : ℕ) : Ω)‖ < 1 := h2
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  have hsum : ((a : ℤ) : Ω) * ((p : ℕ) : Ω) + ((b : ℤ) : Ω) * ((q : ℕ) : Ω) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
  have hone : ‖(1 : Ω)‖ < 1 := by
    rw [← hsum]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one Ω a)) hp1
    · rw [norm_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one Ω b)) hq1
  simp at hone

end Desingularization.SemistableReduction.MixedCharHahnFields
