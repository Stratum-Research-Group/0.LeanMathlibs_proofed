import Desingularization.LogResolution.StableChartRefinement.UnitTimesMonomial
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

section
variable {Z : GaussExtension Y} {L : IntermediateField k Ω} {C' : ValuationChart (normValuation Ω) L} {S : Subalgebra k Ω}

theorem isUnitTimesMonomial_laurentMonomial (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j))
    (hvMU : ∀ l, IsUnitTimesMonomial C' S (allGaussVars Z l)) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) : IsUnitTimesMonomial C' S (laurentMonomial Z α β) :=
  IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.prod C' S _ _ fun j _ => IsUnitTimesMonomial.zpow C' S hSinv (hx2MU j) (α j))
    (IsUnitTimesMonomial.prod C' S _ _ fun l _ => IsUnitTimesMonomial.zpow C' S hSinv (hvMU l) (β l))

theorem mem_of_mem_normOneMonomials (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j))
    (hvMU : ∀ l, IsUnitTimesMonomial C' S (allGaussVars Z l)) {z : Ω} (hz : z ∈ normOneMonomials Z) : z ∈ S := by
  obtain ⟨h1, α, β, rfl⟩ := hz
  exact IsUnitTimesMonomial.mem_of_norm_eq_one C' S (isUnitTimesMonomial_laurentMonomial hSinv hx2MU hvMU α β) h1

theorem productChart_mem_localHenselization_of_isProductChart {κ' : Subfield Ω} {A₂ : Subalgebra k Ω} {C₂' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {A₂' : Subalgebra k Ω}
    (hS : (S : Set Ω) = localHenselization κ' (normValuation Ω) C'.R) (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1)
    (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S)
    (hA2S : ∀ x ∈ A₂, x ∈ S) (hA2m : ∀ x ∈ A₂, ‖x‖ < 1 → x / ∏ i, C'.x i ∈ S) (hA2K : ∀ x ∈ A₂, x ∈ K)
    (hvar : ∀ l, allGaussVars Z l ∈ S ∧ allGaussVars Z l / ∏ i, C'.x i ∈ S)
    (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j)) (hvMU : ∀ l, IsUnitTimesMonomial C' S (allGaussVars Z l))
    (he : ∀ e ∈ X.C₂.R, ‖e‖ = 1 → e ∈ S)
    (hC2x : ∀ i, C₂'.x i ∈ S ∧ C₂'.x i / ∏ l, C'.x l ∈ S)
    (hP : IsProductChart Z A₂ C₂' A₂')
    (hH1 : ∀ i, ∃ (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l)
    (hH2 : ∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ),
        z = (∏ j, X.C₂.x j ^ α j) * ∏ l, allGaussVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁))) :
    (∀ f ∈ A₂', f ∈ localHenselization κ' (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → f / ∏ i, C'.x i ∈ localHenselization κ' (normValuation Ω) C'.R) ∧
    (∀ i, ∃ e : Fin C'.r → ℤ, C₂'.x i / ∏ l, C'.x l ^ e l ∈ localHenselization κ' (normValuation Ω) C'.R ∧
      ‖C₂'.x i / ∏ l, C'.x l ^ e l‖ = 1) := by
  obtain ⟨Z₁, hZ₁, hC2R⟩ := hH2
  have hZ₁M : ((Z₁ : Set Ω)) ⊆ normOneMonomials Z := fun z hz => by
    obtain ⟨h1, α, β, h⟩ := hZ₁ z hz; exact ⟨h1, α, β, h⟩
  have hMS : ∀ z ∈ normOneMonomials Z, z ∈ S := fun z hz => mem_of_mem_normOneMonomials hSinv hx2MU hvMU hz
  set G : Set Ω := (A₂ : Set Ω) ∪ Set.range (allGaussVars Z) ∪ Set.range C₂'.x ∪ Z₁ with hGdef
  have hGS : Algebra.adjoin k G ≤ S := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with ((hx | ⟨l, rfl⟩) | ⟨i, rfl⟩) | hx
    · exact hA2S x hx
    · exact (hvar l).1
    · exact (hC2x i).1
    · exact hMS x (hZ₁M hx)
  have hCS : ∀ f ∈ C₂'.R, f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hC2R] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_eq_nnnorm, h1]; rfl
    rw [div_eq_mul_inv]; exact mul_mem (hGS hg) (hSinv h (hGS hh) hn)
  have toL' : ∀ x, x ∈ S → x ∈ localHenselization κ' (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  refine ⟨fun f hf => toL' _ (hCS f ?_), fun f hf hf1 => ?_, fun i => ?_⟩
  · rw [← SetLike.mem_coe, hP.2.1]; exact ⟨f, hf, 1, one_mem _, map_one _, (div_one f).symm⟩
  · rw [← SetLike.mem_coe, hC2R] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_eq_nnnorm, h1]; rfl
    have hg1 : ‖g‖ < 1 := by rw [norm_div, hn, div_one] at hf1; exact hf1
    have hAZ : Algebra.adjoin k ((A₂ : Set Ω) ∪ Z₁) ≤ S :=
      Algebra.adjoin_le fun x hx => hx.elim (hA2S x) (fun hx => hMS x (hZ₁M hx))
    obtain ⟨-, g₀, hg₀, hd, hd1⟩ := exists_sub_div_mem_of_mem_adjoin A₂ Z₁ G S hS1 (∏ i, C'.x i) hAZ (fun x hx => by
      rcases hx with ((hx | ⟨l, rfl⟩) | ⟨j, rfl⟩) | hx
      · exact Or.inl (Or.inl hx)
      · refine Or.inr ⟨(hvar l).1, (hvar l).2, ?_⟩
        have := normValuation_variables_lt_one Z l; rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
      · refine Or.inr ⟨(hC2x j).1, (hC2x j).2, ?_⟩
        have := (C₂'.x_mem j).2; rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
      · exact Or.inl (Or.inr hx)) g hg
    have hg₀1 : ‖g₀‖ < 1 := by
      have e : g₀ = g + -(g - g₀) := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hg1 (by rw [norm_neg]; exact hd1))
    obtain ⟨F, hF, hFv, hFe⟩ := exists_finsupp_sum_normOneMonomials_of_mem_adjoin Z A₂ Z₁ hZ₁M g₀ hg₀
    have hco := norm_coeff_lt_one_of_norm_sum_lt_one Z A₂ hA2K F hF hFv (by rw [← hFe]; exact hg₀1)
    have hg₀S : g₀ / ∏ i, C'.x i ∈ S := by
      rw [hFe, Finsupp.sum, Finset.sum_div]
      refine Subalgebra.sum_mem _ fun z hz => ?_
      rw [mul_comm, mul_div_assoc]
      exact mul_mem (hMS z (hF z (Finsupp.mem_support_iff.1 hz))) (hA2m _ (hFv z) (hco z))
    have e : g / h / ∏ i, C'.x i = ((g - g₀) / ∏ i, C'.x i + g₀ / ∏ i, C'.x i) * h⁻¹ := by ring
    rw [e]
    exact toL' _ (mul_mem (add_mem hd hg₀S) (hSinv h (hGS hh) hn))
  · obtain ⟨e, α, β, heR, he1, hx⟩ := hH1 i
    have hUnitTimesMonomial : IsUnitTimesMonomial C' S (C₂'.x i) := by
      rw [hx, mul_assoc]
      refine IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.of_mem_of_norm_eq_one C' S (he e heR he1) he1) ?_
      have := isUnitTimesMonomial_laurentMonomial hSinv hx2MU hvMU α β
      exact this
    obtain ⟨U, hU, hU1, γ, hxU⟩ := hUnitTimesMonomial
    refine ⟨γ, ?_, ?_⟩
    · have hne : ∏ l, C'.x l ^ γ l ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l))
      rw [hxU, mul_div_cancel_right₀ _ hne]; exact toL' _ hU
    · have hne : ∏ l, C'.x l ^ γ l ≠ 0 :=
        Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l))
      rw [hxU, mul_div_cancel_right₀ _ hne, hU1]

end

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
