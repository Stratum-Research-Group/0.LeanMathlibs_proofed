import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.UnitPartLaurentMonomial
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoordinateChange
open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.UnitParts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_apply_of_mem_of_isPoint (hTP : TaylorMapExistsUniqueAtPoint k) (π : IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem freeParams_mem {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R)) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ spanIn R ({f | ∃ a ∈ c.Q, a ≠ 0 ∧ f = ((∏ i, c.e i ^ a i : Kˣ) : K)} ∪ Set.range c.y) :=
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  rw [← c.maxl] at h
  exact h.1

theorem residueBasisLift_mem {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R)) (i : Fin c.d) : c.W i ∈ R :=
  c.res.1 i

theorem hasCoeffsIn_unitPart_baseUnits (π : IdealSheaf k K) (R : Subalgebra k K) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) (a : Fin c.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c.e a) := by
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

theorem hasCoeffsIn_unitPart_baseUnits_of_isPoint (hTP : TaylorMapExistsUniqueAtPoint k) (hMonomialsMemMono : MonomialsMemMono k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k) (π : IdealSheaf k K) (R : Subalgebra k K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c1 1 τ) (a : Fin c2.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c2.e a) := by
  have hk := hasCoeffsIn_apply_of_mem_of_isPoint hTP π R hR c1 τ h0 hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c1.bdry
  have hg := hMonomialsMemMono K π R hR hπ c1 a₀ ha₀
  have hgR : laurentMonomial c1.e a₀ ∈ R := hg.1.1
  have hgC : HasCoeffsIn (spanIn R {laurentMonomial c1.e a₀}) (τ (laurentMonomial c1.e a₀)) := by
    rw [map_laurentMonomial]; exact hasCoeffsIn_C_mul R _ (hasCoeffsIn_unitPart_baseUnits π R c1 τ h0 hT a₀)
  refine hasCoeffsIn_unitPart_of_closure_eq_top R τ h0 c2.e c2.Q c2.gen ?_ a
  intro b hb
  have hm := (hMonomialsMemMono K π R hR hπ c2 b hb).1
  have hgrad : laurentMonomial c1.e a₀ ∈ radicalIn R {laurentMonomial c2.e b} := by
    have h1 : laurentMonomial c1.e a₀ ∈ radicalIn R (π R) := by
      rw [hrad]; exact ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := h1
    have h2 : laurentMonomial c1.e a₀ ^ n ∈ radicalIn R {laurentMonomial c2.e b} := by
      apply MonomialPrincipalIdeals.spanIn_radicalIn_singleton_subset
      exact (Submodule.span_mono hm.2.2) hn
    obtain ⟨-, N, hN⟩ := h2
    exact ⟨hgR, n * N, by rw [pow_mul]; exact hN⟩
  have := hTaylorPreservesMonomialDiv K R hR τ (laurentMonomial c1.e a₀) (laurentMonomial c2.e b) h0 hk hgR (laurentMonomial_ne_zero _ _) hgC hm.1 hm.2.1 hgrad
  exact hasCoeffsIn_C_inv_mul R (laurentMonomial_ne_zero _ _) this

end TaylorCoordinateChange
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
