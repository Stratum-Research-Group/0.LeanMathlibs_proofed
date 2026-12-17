import Desingularization.SemistableReduction.StableCharts.MonomialUnits
import Desingularization.SemistableReduction.StableCharts.CenteredPoints
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace MonomialElements

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_apply_eq_one_of_nnnorm_eq_one {B : Subalgebra k Ω} {C : MonomialChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : ∀ f : B, ‖π f‖ ≤ 1) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : ‖π ⟨e, hB he⟩‖ = 1 := by
  have hi := inv_mem_localRing_of_nnnorm_eq_one C he h1
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at h1
  have hm : (⟨e, hB he⟩ : B) * ⟨e⁻¹, hB hi⟩ = 1 := Subtype.ext (by simp [he0])
  have h := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h2 := hπ ⟨e⁻¹, hB hi⟩
  have h3 := hπ ⟨e, hB he⟩
  nlinarith [norm_nonneg (π ⟨e, hB he⟩), norm_nonneg (π ⟨e⁻¹, hB hi⟩)]

theorem norm_apply_eq_of_isMonomial {B : Subalgebra k Ω} {C : MonomialChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : IsCentredPoint B C.x π) (f : B) (hf : C.IsMonomial (f : Ω)) : ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, a, hfe⟩ := hf
  let xB : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let D : B := ∏ i, xB i ^ (-a i).toNat
  let Nn : B := ⟨e, hB he⟩ * ∏ i, xB i ^ (a i).toNat
  have hx : ∀ i, ‖π (xB i)‖ = ‖C.x i‖ := fun i => (hπ.2 i (xB i) rfl)
  have hDc : (D : Ω) = ∏ i, C.x i ^ (-a i).toNat := by simp [D, xB]
  have hNc : (Nn : Ω) = e * ∏ i, C.x i ^ (a i).toNat := by simp [Nn, xB]
  have he' : ‖e‖ = 1 := by
    rw [← coe_nnnorm, show ‖e‖₊ = 1 from he1]
    rfl
  have hFD : f * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, hfe, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (monomialCoordinates_ne_zero C i)]
    congr 1
    omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]
    simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]
    simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx,
      norm_apply_eq_one_of_nnnorm_eq_one hB π (fun g => (hπ.1 g).1) he he1, he']
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [norm_pow]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (monomialCoordinates_ne_zero C i))
  have h1 : ‖π f‖ * ‖(D : Ω)‖ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π f‖ * ‖(D : Ω)‖ = ‖π f‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hFD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by rw [← hFD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

end MonomialElements

end Desingularization.SemistableReduction.FormalFlows
