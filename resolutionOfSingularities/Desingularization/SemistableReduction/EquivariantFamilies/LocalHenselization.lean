import Desingularization.SemistableReduction.EquivariantFamilies.ExtendedEmbeddingParameter
open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.EquivariantActions

open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

namespace LocalHenselizationBoundary

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem inv_mem_of_coe_eq_localHenselization {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  intro f hf h1
  have h : f ∈ (S : Set Ω) := hf
  rw [hS] at h
  have h2 := inv_mem_localHenselization_of_norm_eq_one h h1
  rw [← hS] at h2
  exact h2

theorem mem_of_coe_eq_localHenselization {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) {f : Ω} (hf : f ∈ localHenselization (normValuation Ω) C'.R) : f ∈ S := by
  rw [← hS] at hf
  exact hf

theorem localRing_le_of_coe_eq_localHenselization {L : IntermediateField k Ω} (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) : C'.R ≤ S :=
  fun f hf => mem_of_coe_eq_localHenselization C' S hS (LocalHenselizationToricRefinement.mem_localHenselization_of_mem hf)

theorem secondNormalizer_div_parameter_mem [CompleteSpace Ω] (hM : Desingularization.SemistableReduction.Charts.ChartMonomialProperties k Ω (normValuation Ω)) (Z : LaterGaussExtension Y) {L : IntermediateField k Ω}
    (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (hr : C'.r = Z.R₁.r) (hxn : ∀ i, ‖C'.x i‖ = ‖Z.R₁.x (Fin.cast hr i)‖)
    (hC2 : ∀ f ∈ X.C₂.R, f ∈ localHenselization (normValuation Ω) C'.R)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1)
    (hvm : ∀ i, ∃ e : Fin C'.r → ℤ, parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖parameterAndGaussVariables Z i / ∏ l, C'.x l ^ e l‖ = 1) :
    ((X.ν₂ : K) : Ω) / Y.u ∈ S := by
  have hinv := inv_mem_of_coe_eq_localHenselization C' S hS
  have hx0 : ∀ l, C'.x l ≠ 0 := MonomialElements.monomialCoordinates_ne_zero C'
  have hX2 : ∀ j, IsUnitTimesLaurentMonomial S C'.x (X.C₂.x j) := fun j => by
    obtain ⟨e, he, he1⟩ := hx2 j
    exact isUnitTimesLaurentMonomial_of_div_prod_zpow hx0 e (mem_of_coe_eq_localHenselization C' S hS he) he1
  have hU : IsUnitTimesLaurentMonomial S C'.x Y.u := by
    obtain ⟨e, he, he1⟩ := hvm 0
    have hv : parameterAndGaussVariables Z 0 = Y.u := rfl
    rw [hv] at he he1
    exact isUnitTimesLaurentMonomial_of_div_prod_zpow hx0 e (mem_of_coe_eq_localHenselization C' S hS he) he1
  have hN : IsUnitTimesLaurentMonomial S C'.x ((X.ν₂ : K) : Ω) := by
    obtain ⟨e, he, he1, α, hα⟩ := (X.h₂ true).mono
    rw [hα]
    have he1' : ‖e‖ = 1 := by
      have h : ‖e‖₊ = 1 := he1
      rw [← coe_nnnorm, h]
      rfl
    refine isUnitTimesLaurentMonomial_mul hx0 (isUnitTimesLaurentMonomial_of_norm_eq_one (mem_of_coe_eq_localHenselization C' S hS (hC2 e he)) he1') ?_
    exact isUnitTimesLaurentMonomial_prod hx0 _ _ fun j _ => isUnitTimesLaurentMonomial_zpow hx0 hinv (hX2 j) _
  obtain ⟨E, hE, hE1, γ, hγ⟩ : IsUnitTimesLaurentMonomial S C'.x (((X.ν₂ : K) : Ω) / Y.u) := by
    rw [div_eq_mul_inv]
    exact isUnitTimesLaurentMonomial_mul hx0 hN (isUnitTimesLaurentMonomial_inv hinv hU)
  obtain ⟨γ', hpos, hn⟩ := exists_nonneg_exponents_norm_secondNormalizer_div_parameter hM Z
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
      rw [Finset.prod_congr rfl fun i _ => zpow_sub₀ (hnn i) (γ i) (γ'' i),
        Finset.prod_div_distrib, e2]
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
  exact mul_mem hE (localRing_le_of_coe_eq_localHenselization C' S hS hP)

end LocalHenselizationBoundary

end Desingularization.SemistableReduction.EquivariantActions
