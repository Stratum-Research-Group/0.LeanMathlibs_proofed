import Desingularization.SemistableReduction.StableCharts.AlgebraicIndependenceOfGaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω}

theorem norm_le_one_of_mem_sup_adjoin {B : Subalgebra k Ω} (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) {f : Ω}
    (hf : f ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) : ‖f‖ ≤ 1 := by
  obtain ⟨pg, ph, hh, rfl⟩ := exists_eq_evalAt_div_evalAt hf
  rw [norm_div, hh, div_one]
  exact norm_evalAt_le_one ha1 hB1 pg

theorem norm_le_one_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) : ∀ f ∈ C.R, ‖f‖ ≤ 1 :=
  fun f hf => by
    have h := UnitBallMonomials.valuation_le_one C ⟨f, hf⟩
    exact normValuation_le_one_iff.1 h

theorem norm_apply_eq_one_of_norm_eq_one {T : Subalgebra k Ω} (ψ : T →ₐ[k] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1) (e : T)
    (he : ‖(e : Ω)‖ = 1) : ‖ψ e‖ = 1 := by
  rw [← he]
  exact norm_eq_of_norm_sub_lt (by rw [he]; exact h1 e)

theorem norm_apply_monomial_eq {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (T : Subalgebra k Ω) (hCT : C.R ≤ T)
    (ψ : T →ₐ[k] Ω) (h1 : ∀ f : T, ‖ψ f - f‖ < 1)
    (hx : ∀ j, ‖ψ ⟨C.x j, hCT (C.x_mem j).1⟩ - C.x j‖ < ‖C.x j‖)
    {μ : Ω} (hμ : C.IsMonomial μ) (hμT : μ ∈ C.R) : ‖ψ ⟨μ, hCT hμT⟩‖ = ‖μ‖ := by
  classical
  obtain ⟨e, heR, he1, c, rfl⟩ := hμ
  have he : ‖e‖ = 1 := congrArg NNReal.toReal he1
  let xT : Fin C.r → T := fun j => ⟨C.x j, hCT (C.x_mem j).1⟩
  have hxn : ∀ j, ‖ψ (xT j)‖ = ‖C.x j‖ := fun j => norm_eq_of_norm_sub_lt (hx j)
  have hx0 : ∀ j, C.x j ≠ 0 := fun j => C.valIndep.1 j
  let cp : Fin C.r → ℕ := fun j => (c j).toNat
  let cm : Fin C.r → ℕ := fun j => (-c j).toNat
  have hc : ∀ j, C.x j ^ c j = C.x j ^ cp j / C.x j ^ cm j := fun j => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx0 j)]
    congr 1
    simp only [cp, cm]
    omega
  have hprod : ∏ j, C.x j ^ c j = (∏ j, C.x j ^ cp j) / ∏ j, C.x j ^ cm j := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => hc j
  have hBm0 : ∏ j, C.x j ^ cm j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  let A : T := ∏ j, xT j ^ cp j
  let Bm : T := ∏ j, xT j ^ cm j
  have hA : (A : Ω) = ∏ j, C.x j ^ cp j := by simp [A, xT]
  have hBm : (Bm : Ω) = ∏ j, C.x j ^ cm j := by simp [Bm, xT]
  let eT : T := ⟨e, hCT heR⟩
  have key : (⟨e * ∏ j, C.x j ^ c j, hCT hμT⟩ : T) * Bm = eT * A := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, hA, hBm, eT]
    rw [hprod, mul_assoc, div_mul_cancel₀ _ hBm0]
  have hk := congrArg (fun t => ‖ψ t‖) key
  simp only [map_mul, norm_mul, A, Bm, map_prod, map_pow, norm_prod, norm_pow, hxn] at hk
  rw [norm_apply_eq_one_of_norm_eq_one ψ h1 eT he] at hk
  have hBn0 : ∏ j, ‖C.x j‖ ^ cm j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 j))
  have hR : ‖e * ∏ j, C.x j ^ c j‖ = (∏ j, ‖C.x j‖ ^ cp j) / ∏ j, ‖C.x j‖ ^ cm j := by
    rw [norm_mul, he, one_mul, hprod, norm_div, norm_prod, norm_prod]
    simp only [norm_pow]
  rw [hR, eq_div_iff hBn0, hk, one_mul]

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
