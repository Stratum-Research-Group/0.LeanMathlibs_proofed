import Desingularization.SemistableReduction.StableCharts.AdjoinRootCenterSubalgebra
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r : ℕ} {κ : Type} [Fintype κ]

theorem lt_one_of_mem_comap_evalZeroFirst (x : Fin r → Ω) (u : κ → Ω) (hx : ∀ i, w (x i) < 1)
    (hP : ∀ f ∈ Algebra.adjoin k (Set.range (Sum.elim x u)), w f ≤ 1)
    (hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1) (F : MvPolynomial (Fin r ⊕ κ) k)
    (hF : F ∈ (smallValueIdeal w u hS).comap (evalZeroFirst k r κ)) : w (MvPolynomial.aeval (Sum.elim x u) F) < 1 := by
  rw [Ideal.mem_comap, mem_smallValueIdeal_iff] at hF
  have hD := (memIdealSpan_aeval_sub_aeval_evalZeroFirst x u F).valuation_lt_one hP hx
  have e : MvPolynomial.aeval (Sum.elim x u) F = (MvPolynomial.aeval (Sum.elim x u) F -
      MvPolynomial.aeval u (evalZeroFirst k r κ F)) + MvPolynomial.aeval u (evalZeroFirst k r κ F) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hD hF)

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
