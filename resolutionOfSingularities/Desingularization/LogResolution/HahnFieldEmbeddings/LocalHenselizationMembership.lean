import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendedPointGaussVariable
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints
namespace LocalHenselizationCharts
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem inv_mem_of_coe_eq_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  intro f hf h1
  have h : f ∈ (S : Set Ω) := hf
  rw [hS] at h
  have h2 := inv_mem_localHenselization_of_norm_eq_one C' h h1
  rw [← hS] at h2
  exact h2

theorem mem_of_coe_eq_localHenselization {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) C'.R) : f ∈ S := by
  rw [← hS] at hf
  exact hf

theorem centerRing_le_of_coe_eq_localHenselization {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R) : C'.R ≤ S := fun f hf => mem_of_coe_eq_localHenselization C' S hS
      (LocalHenselization.mem_localHenselization_of_mem_centerLocalization (LocalHenselization.ground_subset_centerLocalization_of_mem (hS ▸ S.one_mem : (1 : Ω) ∈ localHenselization κg (normValuation Ω) C'.R)) (le_centerSubalgebra _ hf))

theorem secondScale_div_gaussVariable_mem [CompleteSpace Ω] [IsAlgClosed Ω] {κ' : Subfield Ω} (hM : Desingularization.LogResolution.LocalUniformizationCharts.ChartMonomialProperties k Ω (normValuation Ω)) (Z : GaussExtension Y) {L : IntermediateField k Ω}
    (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R)
    (hr : C'.r = Z.R₁.r) (hxn : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization κ' (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1)
    (hvm : ∀ i, ∃ e : Fin C'.r → ℤ, allGaussVars Z i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖allGaussVars Z i / ∏ l, C'.x l ^ e l‖ = 1) :
    ((X.ν₂ : K) : Ω) / Y.u ∈ S := by
  have hinv := inv_mem_of_coe_eq_localHenselization C' S hS
  have hx0 : ∀ l, C'.x l ≠ 0 := MonomialElements.monomialCoords_ne_zero C'
  have hX2 : ∀ j, IsUnitMulLaurentMonomial S C'.x (X.C₂.x j) := fun j => by
    obtain ⟨e, he, he1⟩ := hx2 j
    exact isUnitMulLaurentMonomial_of_div_monomial_mem hx0 e (mem_of_coe_eq_localHenselization C' S hS he) he1
  have hU : IsUnitMulLaurentMonomial S C'.x Y.u := by
    obtain ⟨e, he, he1⟩ := hvm 0
    have hv : allGaussVars Z 0 = Y.u := rfl
    rw [hv] at he he1
    exact isUnitMulLaurentMonomial_of_div_monomial_mem hx0 e (mem_of_coe_eq_localHenselization C' S hS he) he1
  have hN : IsUnitMulLaurentMonomial S C'.x ((X.ν₂ : K) : Ω) := by
    obtain ⟨e, he, he1, α, hα⟩ := (X.h₂ true).mono
    rw [hα]
    have he1' : ‖e‖ = 1 := by
      have h : ‖e‖₊ = 1 := he1
      rw [← coe_nnnorm, h]
      rfl
    refine isUnitMulLaurentMonomial_mul hx0 (isUnitMulLaurentMonomial_of_norm_eq_one (mem_of_coe_eq_localHenselization C' S hS (hC2 e he)) he1') ?_
    exact isUnitMulLaurentMonomial_prod hx0 _ _ fun j _ => isUnitMulLaurentMonomial_zpow hx0 hinv (hX2 j) _
  obtain ⟨E, hE, hE1, γ, hγ⟩ : IsUnitMulLaurentMonomial S C'.x (((X.ν₂ : K) : Ω) / Y.u) := by
    rw [div_eq_mul_inv]
    exact isUnitMulLaurentMonomial_mul hx0 hN (isUnitMulLaurentMonomial_inv hinv hU)
  obtain ⟨γ', hpos, hn⟩ := exists_norm_secondScale_div_eq_norm_monomial hM Z
  set γ'' : Fin C'.r → ℤ := fun i => γ' (Fin.cast hr i) with hγ''
  have hnn : ∀ i, ‖C'.x i‖₊ ≠ 0 := fun i => nnnorm_ne_zero_iff.2 (hx0 i)
  have e1 : ‖∏ i, C'.x i ^ γ i‖ = ‖∏ i, C'.x i ^ γ'' i‖ := by
    have h1 : ‖∏ i, C'.x i ^ γ i‖ = ‖((X.ν₂ : K) : Ω) / Y.u‖ := by
      rw [hγ, norm_mul, hE1, one_mul]
    rw [h1, hn, norm_prod, norm_prod]
    refine (Fintype.prod_equiv (finCongr hr) _ _ fun i => ?_).symm
    simp only [norm_zpow, γ'', finCongr_apply, hxn]
  have e2 : ∏ i, ‖C'.x i‖₊ ^ γ i = ∏ i, ‖C'.x i‖₊ ^ γ'' i := by
    have h' : ‖∏ i, C'.x i ^ γ i‖₊ = ‖∏ i, C'.x i ^ γ'' i‖₊ := by
      ext
      exact e1
    simpa [nnnorm_prod, nnnorm_zpow] using h'
  have hγeq : γ = γ'' := by
    have h0 := C'.valIndep.2 (γ - γ'') (by
      simp only [MonomialElements.normValuation_eq_nnnorm, Pi.sub_apply]
      rw [Finset.prod_congr rfl fun i _ => zpow_sub₀ (hnn i) (γ i) (γ'' i), Finset.prod_div_distrib, e2]
      exact div_self (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hnn i)))
    exact sub_eq_zero.1 h0
  have hP : ∏ i, C'.x i ^ γ i ∈ C'.R := by
    refine prod_mem fun i _ => ?_
    have h0 : 0 ≤ γ i := by
      rw [hγeq]
      exact hpos _
    rw [← Int.toNat_of_nonneg h0, zpow_natCast]
    exact pow_mem (C'.x_mem i).1 _
  rw [hγ]
  exact mul_mem hE (centerRing_le_of_coe_eq_localHenselization C' S hS hP)

end LocalHenselizationCharts
end Desingularization.LogResolution.AdditiveWords
