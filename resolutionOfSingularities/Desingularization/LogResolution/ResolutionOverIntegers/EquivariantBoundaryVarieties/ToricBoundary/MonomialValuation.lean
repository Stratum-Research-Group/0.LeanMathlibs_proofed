import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitFace
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {p : ℕ} {A : Subalgebra k K}
  {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}

structure IsMonomialValuation (R : Subalgebra k K) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (lam : (Fin r → ℤ) →+ ℤ)
    (v : K → WithTop ℤ) : Prop where
  mul : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g
  add : ∀ f ∈ R, ∀ g ∈ R, min (v f) (v g) ≤ v (f + g)
  top : ∀ f ∈ R, v f = ⊤ ↔ f = 0
  nonneg : ∀ f ∈ R, 0 ≤ v f
  mono : ∀ m ∈ Q, v (unitMonomial e m) = lam m
  exp : ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))

variable {R : Subalgebra k K} {lam : (Fin r → ℤ) →+ ℤ} {v : K → WithTop ℤ}

theorem IsMonomialValuation.le_apply_and_mem_of_mem_spanIn (hv : IsMonomialValuation R e Q lam v) {S : Set K} (hS : S ⊆ R) {N : WithTop ℤ} (hN0 : 0 ≤ N)
    (hSN : ∀ y ∈ S, N ≤ v y) {x : K} (hx : x ∈ spanIn R S) : N ≤ v x ∧ x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hSN y hy, hS hy⟩
  | zero => exact ⟨by rw [(hv.top 0 R.zero_mem).2 rfl]; exact le_top, R.zero_mem⟩
  | add y z _ _ hy hz =>
    exact ⟨le_trans (le_min hy.1 hz.1) (hv.add y hy.2 z hz.2), R.add_mem hy.2 hz.2⟩
  | smul c y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨?_, R.mul_mem c.2 hy.2⟩
    rw [hv.mul _ c.2 y hy.2]
    calc N = 0 + N := (zero_add N).symm
      _ ≤ v c + v y := add_le_add (hv.nonneg _ c.2) hy.1

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace
