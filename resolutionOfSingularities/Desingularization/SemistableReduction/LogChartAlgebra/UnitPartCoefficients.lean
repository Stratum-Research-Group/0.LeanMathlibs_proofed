import Desingularization.SemistableReduction.LogChartAlgebra.UnitPart
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoordinateChange
open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_apply_of_mem (hTP : ExistsUniqueTaylorMapAtPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem y_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ Desingularization.LogRegularModels.spanIn R ({f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} ∪ Set.range c.y) :=
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  rw [← c.maxl] at h
  exact h.1

theorem W_mem {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i : Fin c.d) : c.W i ∈ R := by
  have h := c.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  rw [MvPolynomial.aeval_X] at h
  exact h.1

theorem unitPart_hasCoeffsIn (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (c : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) (a : Fin c.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c.e a) := by
  refine hasCoeffsIn_unitPart_of_closure_eq_top R τ h0 c.e _ (closure_range_single_eq_top c.r) ?_ a
  rintro _ ⟨i, rfl⟩
  have hU : unitPart τ c.e (Pi.single i 1) = 1 + X (Sum.inl i) := by
    unfold unitPart
    rw [laurentMonomial_single, hT.1 i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp
  rw [hU]
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  exact R.add_mem (by split_ifs <;> simp [R.one_mem, R.zero_mem]) (by split_ifs <;> simp [R.one_mem, R.zero_mem])

theorem unitPart_monomial_hasCoeffsIn_of_isLogTranslation (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) (hTaylorPreservesMonomialDivisor : TaylorPreservesMonomialDivisor k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : Desingularization.LogRegularModels.LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c1 1 τ) (a : Fin c2.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c2.e a) := by
  have hk := hasCoeffsIn_apply_of_mem hTP π R hR c1 τ h0 hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c1.bdry
  have hg := hMonoidMonomialsAreMonomial K π R hR hπ c1 a₀ ha₀
  have hgR : laurentMonomial c1.e a₀ ∈ R := hg.1.1
  have hgC : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R {laurentMonomial c1.e a₀}) (τ (laurentMonomial c1.e a₀)) := by
    rw [map_laurentMonomial_eq_C_mul_unitPart]; exact hasCoeffsIn_C_mul R _ (unitPart_hasCoeffsIn π R c1 τ h0 hT a₀)
  refine hasCoeffsIn_unitPart_of_closure_eq_top R τ h0 c2.e c2.Q c2.gen ?_ a
  intro b hb
  have hm := (hMonoidMonomialsAreMonomial K π R hR hπ c2 b hb).1
  have hgrad : laurentMonomial c1.e a₀ ∈ Desingularization.LogRegularModels.radical R {laurentMonomial c2.e b} := by
    have h1 : laurentMonomial c1.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
      rw [hrad]; exact ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := h1
    have h2 : laurentMonomial c1.e a₀ ^ n ∈ Desingularization.LogRegularModels.radical R {laurentMonomial c2.e b} := by
      apply MonomialSpanIdeals.spanIn_radical_subset
      exact (Submodule.span_mono hm.2.2) hn
    obtain ⟨-, N, hN⟩ := h2
    exact ⟨hgR, n * N, by rw [pow_mul]; exact hN⟩
  have := hTaylorPreservesMonomialDivisor K R hR τ (laurentMonomial c1.e a₀) (laurentMonomial c2.e b) h0 hk hgR (laurentMonomial_ne_zero _ _) hgC hm.1 hm.2.1 hgrad
  exact hasCoeffsIn_C_inv_mul R (laurentMonomial_ne_zero _ _) this

end TaylorCoordinateChange
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
