import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedCoeffsMemRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω)

theorem normalizedCoeffsMemRing_algebraMap (γ : k) (hγ : γ ≠ 0) : NormalizedCoeffsMemRing A z C (algebraMap k L γ) := by
  refine ⟨(map_ne_zero _).2 hγ, fun n => ?_⟩
  show z ^ n * A.coeff n (algebraMap k L γ) / ((algebraMap k L γ : L) : Ω) ∈ C.R
  rw [coeff_algebraMap A n γ]
  split_ifs with hn
  · subst hn
    rw [pow_zero, one_mul, show ((algebraMap k L γ : L) : Ω) = algebraMap k Ω γ from rfl,
      div_self ((map_ne_zero _).2 hγ)]
    exact one_mem _
  · rw [mul_zero, zero_div]
    exact zero_mem _

theorem normalizedCoeffsMemRing_of_isMonomial (hα : FlowCoeffsIntegral A C z) (g : L) (hg : C.IsMonomial (g : Ω)) : NormalizedCoeffsMemRing A z C g := by
  obtain ⟨γ, hγ, e, he, hw, a, hga⟩ := hg
  let γL : L := algebraMap k L γ
  let eL : L := ⟨e, mem_of_mem_ring C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_ring C (C.x_mem i).1⟩
  have hgL : g = γL * eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (γL * eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have hΓ : NormalizedCoeffsMemRing A z C γL := normalizedCoeffsMemRing_algebraMap A C z γ hγ
  have he0 : e ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact zero_ne_one hw
  have hE : NormalizedCoeffsMemRing A z C eL := by
    refine ⟨he0, fun n => ?_⟩
    have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
    have h2 : e⁻¹ ∈ C.R := by
      refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_ring_of_valuation_eq_one ?_
      rw [map_inv₀, hw, inv_one]
    show z ^ n * A.coeff n eL / e ∈ C.R
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ h1 h2
  have hX : ∀ i, NormalizedCoeffsMemRing A z C (xL i) := fun i => ⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩
  rw [hgL]
  exact (hΓ.mul A z C hE).mul A z C (NormalizedCoeffsMemRing.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

theorem norm_apply_of_isMonomial {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) :
    ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨γ, hγ, e, he, hw, a, hga⟩ := hf
  obtain ⟨gn, gd, hgd, hg⟩ : ∃ gn gd : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω), algebraMap k Ω gd.1 ≠ 0 ∧
      algebraMap k Ω gd.1 * algebraMap k Ω γ = algebraMap k Ω gn.1 := by
    by_cases h : normValuation Ω (algebraMap k Ω γ) ≤ 1
    · exact ⟨⟨γ, h⟩, ⟨1, by simp⟩, by simp, by simp⟩
    · have h' : normValuation Ω (algebraMap k Ω γ⁻¹) ≤ 1 := by
        rw [map_inv₀, map_inv₀]
        exact inv_le_one_of_one_le₀ (not_le.1 h).le
      exact ⟨⟨1, by simp⟩, ⟨γ⁻¹, h'⟩, by simpa using hγ, by simp [hγ]⟩
  let cn : C.R := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R gn
  let cd : C.R := algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) C.R gd
  have pcn : π cn = algebraMap k Ω gn.1 := π.commutes gn
  have pcd : π cd = algebraMap k Ω gd.1 := π.commutes gd
  let pos : Fin C.r → ℕ := fun i => (a i).toNat
  let neg : Fin C.r → ℕ := fun i => (-a i).toNat
  let X : Fin C.r → C.R := fun i => ⟨C.x i, (C.x_mem i).1⟩
  let E : C.R := ⟨e, he⟩
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  have hprod : (∏ i, C.x i ^ a i) * ∏ i, C.x i ^ neg i = ∏ i, C.x i ^ pos i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1
    have := Int.toNat_sub_toNat_neg (a i)
    simp only [pos, neg]
    omega
  have hkey : algebraMap k Ω gd.1 * (f : Ω) * ∏ i, C.x i ^ neg i = algebraMap k Ω gn.1 * e * ∏ i, C.x i ^ pos i := by
    rw [hga, ← hg, ← hprod]
    ring
  have hkeyR : cd * f * ∏ i, X i ^ neg i = cn * E * ∏ i, X i ^ pos i := by
    apply Subtype.ext
    push_cast
    exact hkey
  have hπk := congrArg π hkeyR
  simp only [map_mul, map_prod, map_pow] at hπk
  rw [pcd, pcn] at hπk
  have hXn : ∀ i, ‖π (X i)‖ = ‖C.x i‖ := fun i => (norm_sub_lt_and_norm_apply_eq_boundaryCoord C hπ i (X i) rfl).2
  have hE1 : ‖(e : Ω)‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have hπE : ‖π E‖ = 1 := by
    have h1 : ‖π E - E‖ < 1 := (normValuation_lt_one_iff _).1 (hπ.1 E)
    have : π E = (π E - E) + E := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [show ((E : C.R) : Ω) = e from rfl, hE1]; exact ne_of_lt h1)]
    rw [show ((E : C.R) : Ω) = e from rfl, hE1]
    exact max_eq_right h1.le
  have n1 := congrArg norm hπk
  have n2 := congrArg norm hkey
  simp only [norm_mul, norm_prod, norm_pow, hXn, hπE, hE1] at n1 n2
  have hP : ∏ i, ‖C.x i‖ ^ neg i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.2 (hx0 i)))
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 hgd) (mul_right_cancel₀ hP (n1.trans n2.symm))

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
