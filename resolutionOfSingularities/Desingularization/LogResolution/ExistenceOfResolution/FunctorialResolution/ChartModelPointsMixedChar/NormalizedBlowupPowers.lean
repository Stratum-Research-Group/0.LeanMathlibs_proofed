import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.ModelTransport
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupPowers
open scoped Pointwise

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pow_div_pow_mem {R : Subalgebra k K} {G : Set K} {j : K} (B : Subalgebra k K)
    (hB : ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G, y / j ∈ B) : ∀ n : ℕ, ∀ x ∈ G ^ n, x / j ^ n ∈ B
  | 0 => by
    intro x hx
    rw [pow_zero, Set.mem_one] at hx
    rw [hx, pow_zero, div_one]
    exact one_mem _
  | n + 1 => by
    intro x hx
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [pow_succ, mul_div_mul_comm]
    exact mul_mem (pow_div_pow_mem B hB n a ha) (hB b (Submodule.subset_span hb))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pow_mem_spanIn_pow {R : Subalgebra k K} {G : Set K} {y : K} (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G) (e : ℕ) :
    y ^ e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (G ^ e) := by
  have h := Submodule.pow_mem_pow (Submodule.span R G) hy e
  rw [Submodule.span_pow] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.normalizedBlowupSet_subset_of_pow (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (G Tf : Set K) (e : ℕ) (he : 0 < e)
    (hT : ∀ R ∈ W, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R Tf = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (G ^ e)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G) ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup W (fun R => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R Tf) := by
  rintro R' ⟨R, hR, j, hj, hj0, A, rfl, hR', hdom⟩
  refine ⟨R, hR, j ^ e, ?_, pow_ne_zero _ hj0, _, rfl, ?_, hdom⟩
  · show j ^ e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R Tf
    rw [hT R hR]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pow_mem_spanIn_pow hj e
  · set B1 := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G)
    set B2 := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j ^ e) '' _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R Tf)
    have hB1 : ∀ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R G, y / j ∈ B1 := fun y hy =>
      Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    have hle : B2 ≤ B1 := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨t, ht, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [hT R hR] at ht
        change t ∈ Submodule.span R (G ^ e) at ht
        induction ht using Submodule.span_induction with
        | mem x hx => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pow_div_pow_mem B1 hB1 e x hx
        | zero => dsimp only; rw [zero_div]; exact zero_mem _
        | add x y _ _ hx hy => dsimp only at hx hy ⊢; rw [add_div]; exact add_mem hx hy
        | smul r x _ hx =>
          dsimp only at hx ⊢
          rw [show (r • x : K) = (r : K) * x from rfl, mul_div_assoc]
          exact mul_mem (Algebra.subset_adjoin (Or.inl r.2)) hx
    have hint : ∀ x ∈ B2, IsIntegral B2 x := fun x hx => by
      have := isIntegral_algebraMap (R := B2) (A := K) (x := ⟨x, hx⟩)
      exact this
    have hle' : B1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B2 := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact Algebra.subset_adjoin (hint x (Algebra.subset_adjoin (Or.inl hx)))
      · apply Algebra.subset_adjoin
        apply IsIntegral.of_pow he
        apply hint
        rw [div_pow]
        have hy' : y ^ e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R Tf := by
          rw [hT R hR]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.pow_mem_spanIn_pow hy e
        exact Algebra.subset_adjoin (Or.inr ⟨_, hy', rfl⟩)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.normalization_eq_of_le_of_le_normalization hle hle'] at hR'
    exact hR'

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.NormalizedBlowupPowers
