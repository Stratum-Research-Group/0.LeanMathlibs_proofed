import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialChartNormality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.Torification
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']
variable {p : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : HomogeneousChartData (K' := K') p T E r f)
variable {r' f' : ℕ} (ψ : ExponentLattice H.s H.cc ≃+ (Fin r' → ℤ) × (Fin f' → ℤ)) (Q'' : AddSubmonoid (Fin r' → ℤ))
  (g : Fin r → ExponentLattice H.s H.cc)

def TorificMonoidEqProdNat : Prop := ∀ x, x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j

theorem character_mem_monomialChart {x : ExponentLattice H.s H.cc} (hx : x ∈ torificChartMonoid (positiveOrthant H.s) H.wt g) : H.χ x ∈ monomialChart H g :=
  Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem symm_fst_mem_torificChartMonoid (hmem : TorificMonoidEqProdNat H ψ Q'' g) {q : Fin r' → ℤ} (hq : q ∈ Q'') : ψ.symm (q, 0) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp [hq]

theorem symm_single_mem_torificChartMonoid (hmem : TorificMonoidEqProdNat H ψ Q'' g) (j : Fin f') : ψ.symm (0, Pi.single j 1) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g := by
  rw [hmem]; simp only [AddEquiv.apply_symm_apply]
  refine ⟨Q''.zero_mem, fun i => ?_⟩
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
