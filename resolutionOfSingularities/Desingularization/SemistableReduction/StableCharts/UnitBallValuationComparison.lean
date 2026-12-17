import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitBallValuationBetween
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
  (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hP : ExistsUniquePointOfCoordinates k Ω w) (hRg : ChartIsRegularLocalRing k Ω w)
include hw hP hRg

theorem valuation_eq_one_of_inUnitBall_valuation_eq (C : MonomialChart w K) (g : C.R) (α₀ : Fin C.r → ℕ) (h : C.R)
    (L : List ((Fin C.r → ℕ) × C.R)) (hh : h ∉ Ideal.span (Set.range (boundaryParam C)))
    (hL : ∀ p ∈ L, w ((evalMonomial (boundaryParam C) p.1 : C.R) : Ω) < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω))
    (he : g = h * evalMonomial (boundaryParam C) α₀ + listEval L (boundaryParam C))
    (hc : ∀ π, InUnitBall w C.R C.x π → w (π g) = w (g : Ω)) : w (h : Ω) = 1 := by
  by_contra hne
  have hh1 : w (h : Ω) < 1 := lt_of_le_of_ne (valuation_le_one C h) hne
  set M := w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω)
  have hM : 0 < M := valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) α₀
  have hB : listMaxNorm w L (boundaryParam C) < M := listMaxNorm_lt w (boundaryParam C) hM L hL
  obtain ⟨Q₁, Q₂, hQ₁b, hQ₁x, hQ₂b, hQ₂x, h1, h12⟩ :=
    exists_inUnitBall_lt_valuation_apply_lt hw hP hRg C h hh hh1 (L₀ := listMaxNorm w L (boundaryParam C) / M) ((div_lt_one hM).2 hB)
  have hlt1 : listMaxNorm w L (boundaryParam C) < w (Q₁ h) * M := (div_lt_iff₀ hM).1 h1
  have hlt2 : listMaxNorm w L (boundaryParam C) < w (Q₂ h) * M :=
    (div_lt_iff₀ hM).1 (h1.trans h12)
  have e1 := valuation_apply_mul_evalMonomial_add_listEval C Q₁ hQ₁b.1 hQ₁x α₀ h L hlt1
  have e2 := valuation_apply_mul_evalMonomial_add_listEval C Q₂ hQ₂b.1 hQ₂x α₀ h L hlt2
  rw [← he, hc Q₁ hQ₁b] at e1
  rw [← he, hc Q₂ hQ₂b] at e2
  have hmul : w (Q₁ h) * M < w (Q₂ h) * M := mul_lt_mul_of_pos_right h12 hM
  rw [← e1, ← e2] at hmul
  exact lt_irrefl _ hmul

theorem valuation_evalMonomial_le_of_inUnitBall_le (C : MonomialChart w K) (f : C.R) (α₀ : Fin C.r → ℕ) (h : C.R)
    (L : List ((Fin C.r → ℕ) × C.R)) (hh : h ∉ Ideal.span (Set.range (boundaryParam C)))
    (hL : ∀ p ∈ L, w ((evalMonomial (boundaryParam C) p.1 : C.R) : Ω) < w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω))
    (he : f = h * evalMonomial (boundaryParam C) α₀ + listEval L (boundaryParam C)) (a : Fin C.r → ℤ)
    (hb : ∀ π, InUnitBall w C.R C.x π → w (π f) ≤ w (laurentMonomial C.x a)) :
    w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω) ≤ w (laurentMonomial C.x a) := by
  by_contra hlt
  push Not at hlt
  set M := w ((evalMonomial (boundaryParam C) α₀ : C.R) : Ω)
  have hM : 0 < M := valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) α₀
  have hB : listMaxNorm w L (boundaryParam C) < M := listMaxNorm_lt w (boundaryParam C) hM L hL
  obtain ⟨Q, hQb, hQx, h1⟩ := exists_inUnitBall_lt_valuation_apply hw hP hRg C h hh
    (L₀ := max (listMaxNorm w L (boundaryParam C) / M) (w (laurentMonomial C.x a) / M))
    (max_lt ((div_lt_one hM).2 hB) ((div_lt_one hM).2 hlt))
  have hlt1 : listMaxNorm w L (boundaryParam C) < w (Q h) * M :=
    (div_lt_iff₀ hM).1 (lt_of_le_of_lt (le_max_left _ _) h1)
  have hlt2 : w (laurentMonomial C.x a) < w (Q h) * M :=
    (div_lt_iff₀ hM).1 (lt_of_le_of_lt (le_max_right _ _) h1)
  have e1 := valuation_apply_mul_evalMonomial_add_listEval C Q hQb.1 hQx α₀ h L hlt1
  rw [← he] at e1
  have hle := hb Q hQb
  rw [e1] at hle
  exact absurd hlt2 (not_lt.2 hle)

end Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials
