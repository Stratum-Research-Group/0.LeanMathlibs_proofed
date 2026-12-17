import Foliation.Curves.Local.Derivations.LogDerivationsBasisExpansion
import Foliation.Curves.Local.Derivations.TaylorMapKrullDivisibility

universe u

namespace Foliation.Curves.Local.Derivations

theorem eq_zero_of_forall_mem_pow_of_isLocalRing {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Ideal R) (hM : M ≠ ⊤) {x : R} (h : ∀ n, x ∈ M ^ n) : x = 0 := by
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing M hM
  have hx : x ∈ ⨅ i, M ^ i := Submodule.mem_iInf _ |>.2 h
  rw [this] at hx
  exact hx

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T} (H : c.DerivationLatticeBasisHypotheses)
include H

theorem DerivationLatticeBasisHypotheses.eq_zero_of_leibniz_of_polyEvalInChartRing_eq_zero (δ : c.stageRing T.numBlocks → c.stageRing T.numBlocks)
    (hadd : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a)
    (hS : ∀ Q, δ (polyEvalInChartRing H.powerSeriesEmbeddingHypotheses Q) = 0) (h : c.stageRing T.numBlocks) : δ h = 0 := by
  have := R_isNoetherianRing H.chartRingsRegularHenselisation H.isTower H.isChart (le_refl T.numBlocks)
  have := R_isLocalRing H.chartRingsRegularHenselisation H.isTower H.isChart (le_refl T.numBlocks)
  have hpow : ∀ n, ∀ x ∈ regularParameterIdeal c ^ (n + 1), δ x ∈ regularParameterIdeal c ^ n := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on (C := fun x => δ x ∈ regularParameterIdeal c ^ (n + 1)) hx ?_ ?_
      · intro a ha b hb
        rw [hmul]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        rw [pow_succ']
        exact Ideal.mul_mem_mul hb (ih a ha)
      · intro x y hx hy; rw [hadd]; exact Ideal.add_mem _ hx hy
  refine eq_zero_of_forall_mem_pow_of_isLocalRing (regularParameterIdeal c) (regularParameterIdeal_ne_top H.powerSeriesEmbeddingHypotheses) fun n => ?_
  obtain ⟨Q, hQ⟩ := exists_sub_polyEvalInChartRing_mem_regularParameterIdeal_pow H.powerSeriesEmbeddingHypotheses (n + 1) h
  have e : h = (h - polyEvalInChartRing H.powerSeriesEmbeddingHypotheses Q) + polyEvalInChartRing H.powerSeriesEmbeddingHypotheses Q := by ring
  rw [e, hadd, hS, add_zero]
  exact hpow n _ hQ

end TowerChart

end Foliation.Curves.Local.Derivations
