import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.NormalizedCoefficients
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω)

theorem hasNormalizedCoeffsInChart_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (g : L) (hg : C.IsMonomial (g : Ω)) : HasNormalizedCoeffsInChart A z C g := by
  obtain ⟨e, he, hw, a, hga⟩ := hg
  let eL : L := ⟨e, mem_of_mem_centerRing C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hgL : g = eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have he0 : e ≠ 0 := by
    intro h; rw [h, map_zero] at hw; exact zero_ne_one hw
  have hE : HasNormalizedCoeffsInChart A z C eL := by
    refine ⟨he0, fun n => ?_⟩
    have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
    have h2 : e⁻¹ ∈ C.R := by
      refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_centerRing_of_valuation_eq_one ?_
      rw [map_inv₀, hw, inv_one]
    show z ^ n * A.coeff n eL / e ∈ C.R
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ h1 h2
  have hX : ∀ i, HasNormalizedCoeffsInChart A z C (xL i) := fun i => ⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩
  rw [hgL]
  exact hE.mul A z C (HasNormalizedCoeffsInChart.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem norm_apply_eq_of_isMonomial {π : C.R →ₐ[k] Ω} (hπ : IsInUnitBall C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, hw, a, hga⟩ := hf
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hkey : (f : Ω) * ∏ i, C.x i ^ neg i = e * ∏ i, C.x i ^ pos i := by
    rw [hga, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]; omega
  have hkeyR : f * ∏ i, X i ^ neg i = E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  have hXn : ∀ i, ‖π (X i)‖ = ‖C.x i‖ := fun i => (norm_sub_lt_and_norm_eq_of_monomialCoords C hπ i (X i) rfl).2
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hπE : ‖π E‖ = 1 := by
    have h1 : ‖π E - E‖ < 1 := norm_sub_lt_one_of_isInUnitBall hπ E
    have : π E = (π E - E) + E := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact ne_of_lt h1)]
    rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact max_eq_right h1.le
  have n1 := congrArg norm hπk
  have n2 := congrArg norm hkey
  simp only [norm_mul, norm_prod, norm_pow, hXn, hπE, hE1] at n1 n2
  have hP : ∏ i, ‖C.x i‖ ^ neg i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 i)))
  exact mul_right_cancel₀ hP (n1.trans n2.symm)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
