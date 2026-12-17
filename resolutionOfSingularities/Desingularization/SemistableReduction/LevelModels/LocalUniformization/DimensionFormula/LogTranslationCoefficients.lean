import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitPartOfMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace TaylorCoordinateChanges
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.UnitParts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCoeffsIn_of_isLogTranslation_one (hTP : TaylorMapExistsUnique vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem freeParameters_mem {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ span R ({f | ∃ q ∈ polytopeMonoid vk c.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk c.t ∧ f = monomialTerm c.e q} ∪ Set.range c.y) :=
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  rw [← c.maxl] at h
  exact h.1

theorem residueLifts_mem {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (c : LogCoordinates R (π R)) (i : Fin c.d) : c.W i ∈ R := by
  have hp : IsPrimitive vk (MvPolynomial.X i : MvPolynomial (Fin c.d) k) := by
    classical
    refine ⟨fun m => ?_, ⟨Finsupp.single i 1, by rw [MvPolynomial.coeff_X', if_pos rfl, map_one]⟩⟩
    rw [MvPolynomial.coeff_X']
    split_ifs <;> simp
  have h := c.res.1 _ hp
  rw [MvPolynomial.aeval_X] at h
  exact h.1

theorem hasCoeffsIn_unitPart_of_isPoint (hTP : TaylorMapExistsUnique vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K)
    (hR : IsPoint R) (hπ : π R ⊆ R) (c1 c2 : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c1.r ⊕ Fin c1.c ⊕ Fin c1.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c1 1 τ) (a : Fin c2.r → ℤ) : HasCoeffsIn (R : Set K) (unitPart τ c2.e a) := by
  have hk := hasCoeffsIn_of_isLogTranslation_one hTP π R hR c1 τ h0 hT
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := c1.bdry
  have hτk : ∀ x : k, τ (algebraMap k K x) = C (algebraMap k K x) := fun x => by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  have hgR : algebraMap k K ϖ ∈ R := by
    have e : algebraMap k K ϖ = algebraMap vk.integer K ⟨ϖ, (Valuation.mem_integer_iff _ _).2 hϖ1.le⟩ := by
      rw [IsScalarTower.algebraMap_apply vk.integer k K]; rfl
    rw [e]; exact R.algebraMap_mem _
  have hg0 : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hgC : HasCoeffsIn (span R {algebraMap k K ϖ}) (τ (algebraMap k K ϖ)) := by
    rw [hτk, ← mul_one (C (algebraMap k K ϖ))]; exact hasCoeffsIn_C_mul R _ (hasCoeffsIn_one R)
  let P : Fin c2.m → k := fun s => ((∏ i, c2.t s i ^ a i : kˣ) : k)
  let u : Fin c2.m → k := fun s => if vk (P s) ≤ 1 then 1 else (P s)⁻¹
  have hP0 : ∀ s, P s ≠ 0 := fun s => Units.ne_zero _
  have hu1 : ∀ s, vk (u s) ≤ 1 := fun s => by
    simp only [u]; split_ifs with h
    · rw [map_one]
    · rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  have huP : ∀ s, vk (u s * P s) ≤ 1 := fun s => by
    simp only [u]; split_ifs with h
    · rw [one_mul]; exact h
    · rw [inv_mul_cancel₀ (hP0 s), map_one]
  have hu0 : ∀ s, u s ≠ 0 := fun s => by
    simp only [u]; split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero (hP0 s)
  let q : k × (Fin c2.r → ℤ) := (∏ s, u s, a)
  have hq1 : q.1 ≠ 0 := by
    show (∏ s, u s) ≠ 0
    exact Finset.prod_ne_zero_iff.2 fun s _ => hu0 s
  have hq : q ∈ c2.monoid := by
    show ∀ s, vk (q.1 * ((∏ i, c2.t s i ^ q.2 i : kˣ) : k)) ≤ 1
    intro s
    show vk ((∏ s', u s') * P s) ≤ 1
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ s), mul_comm (u s), mul_assoc, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' (by rw [map_prod]; exact Finset.prod_le_one' fun s' _ => hu1 s') (huP s)
      _ = 1 := one_mul 1
  have hm := (hTermMemMonomialsAndNonUnitIff K π R hR hπ c2 q hq hq1).1
  have hgrad : algebraMap k K ϖ ∈ radical R {monomialTerm c2.e q} := by
    have h1 : algebraMap k K ϖ ∈ radical R (π R) := by
      rw [hrad]; exact ⟨hgR, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := h1
    have h2 : algebraMap k K ϖ ^ n ∈ radical R {monomialTerm c2.e q} := by
      apply MonomialRadicals.span_radical_singleton_subset
      exact (Submodule.span_mono hm.2.2) hn
    obtain ⟨-, N, hN⟩ := h2
    exact ⟨hgR, n * N, by rw [pow_mul]; exact hN⟩
  have := hTaylorCoeffSpanOfMemRadical K R hR τ (algebraMap k K ϖ) (monomialTerm c2.e q) h0 hk hgR hg0 hgC hm.1 hm.2.1 hgrad
  have hU : C (monomialTerm c2.e q)⁻¹ * τ (monomialTerm c2.e q) = unitPart τ c2.e a := by
    have hc : algebraMap k K q.1 ≠ 0 := (map_ne_zero _).2 hq1
    rw [show monomialTerm c2.e q = algebraMap k K q.1 * laurentMonomial c2.e a from rfl, map_mul, hτk, ← mul_assoc, ← map_mul,
      mul_inv, mul_comm (algebraMap k K q.1)⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rfl
  rw [← hU]; exact hasCoeffsIn_C_inv_mul R hm.2.1 this

end TaylorCoordinateChanges
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
