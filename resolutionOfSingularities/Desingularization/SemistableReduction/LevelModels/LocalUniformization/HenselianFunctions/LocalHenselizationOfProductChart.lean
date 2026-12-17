import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitTimesMonomialClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

section
variable {Z : LaterGaussExtension Y} {L : IntermediateField k Ω} {C' : ValuationChart (normValuation Ω) L} {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem isUnitTimesMonomial_laurentMonomial (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j))
    (hvMU : ∀ l, IsUnitTimesMonomial C' S (allVars Z l)) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ) : IsUnitTimesMonomial C' S (laurentMonomial Z α β) :=
  IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.prod C' S _ _ fun j _ => IsUnitTimesMonomial.zpow C' S hSinv (hx2MU j) (α j))
    (IsUnitTimesMonomial.prod C' S _ _ fun l _ => IsUnitTimesMonomial.zpow C' S hSinv (hvMU l) (β l))

theorem mem_of_mem_normOneMonomials (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j))
    (hvMU : ∀ l, IsUnitTimesMonomial C' S (allVars Z l)) {z : Ω} (hz : z ∈ normOneMonomials Z) : z ∈ S := by
  obtain ⟨β, h1, γ, α, hγ, rfl⟩ := hz
  exact IsUnitTimesMonomial.mem_of_norm_eq_one C' S (IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.algebraMap C' S hγ) (isUnitTimesMonomial_laurentMonomial hSinv hx2MU hvMU α β)) h1

theorem localHenselization_conditions_of_isProductChart {A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {C₂' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)} {A₂' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (hS1 : ∀ f ∈ S, ‖f‖ ≤ 1)
    (hSinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S)
    (hA2S : ∀ x ∈ A₂, x ∈ S) (hA2m : ∀ x ∈ A₂, ‖x‖ < 1 → IsFullIn S x) (hA2K : ∀ x ∈ A₂, x ∈ K)
    (hvar : ∀ l, IsFullIn S (allVars Z l))
    (hx2MU : ∀ j, IsUnitTimesMonomial C' S (X.C₂.x j)) (hvMU : ∀ l, IsUnitTimesMonomial C' S (allVars Z l))
    (he : ∀ e ∈ X.C₂.R, ‖e‖ = 1 → e ∈ S)
    (hC2x0 : IsFullIn S C₂'.x0) (hC2x : ∀ i, IsFullIn S (C₂'.x i))
    (hP : IsProductChart Z A₂ C₂' A₂')
    (hH1 : ∀ i, ∃ (γ : k) (e : Ω) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧ e ∈ X.C₂.R ∧ ‖e‖ = 1 ∧
      C₂'.x i = algebraMap k Ω γ * e * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l)
    (hH2 : ∃ Z₁ : Finset Ω, (∀ z ∈ Z₁, ‖z‖ = 1 ∧ ∃ (γ : k) (α : Fin X.C₂.r → ℤ) (β : Fin (Z.m + 1) → ℤ), γ ≠ 0 ∧
        z = algebraMap k Ω γ * (∏ j, X.C₂.x j ^ α j) * ∏ l, allVars Z l ^ β l) ∧
      (C₂'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁))) :
    (∀ f ∈ A₂', f ∈ localHenselization (normValuation Ω) C'.R) ∧ (∀ f ∈ C₂'.R, ‖f‖ < 1 → IsFullIn S f) ∧
    (∀ i, ∃ γ : k, γ ≠ 0 ∧ ∃ e : Fin C'.r → ℤ, C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖C₂'.x i / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l)‖ = 1) := by
  obtain ⟨Z₁, hZ₁, hC2R⟩ := hH2
  have hZ₁M : ((Z₁ : Set Ω)) ⊆ normOneMonomials Z := fun z hz => by
    obtain ⟨h1, γ, α, β, hγ, h⟩ := hZ₁ z hz
    exact ⟨β, h1, γ, α, hγ, by rw [h, laurentMonomial, mul_assoc]⟩
  have hMS : ∀ z ∈ normOneMonomials Z, z ∈ S := fun z hz => mem_of_mem_normOneMonomials hSinv hx2MU hvMU hz
  set G : Set Ω := (A₂ : Set Ω) ∪ Set.range (allVars Z) ∪ insert C₂'.x0 (Set.range C₂'.x) ∪ Z₁ with hGdef
  have hGS : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) G ≤ S := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with ((hx | ⟨l, rfl⟩) | (rfl | ⟨i, rfl⟩)) | hx
    · exact hA2S x hx
    · exact (hvar l).mem
    · exact hC2x0.mem
    · exact (hC2x i).mem
    · exact hMS x (hZ₁M hx)
  have hCS : ∀ f ∈ C₂'.R, f ∈ S := fun f hf => by
    rw [← SetLike.mem_coe, hC2R] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_apply, h1]; rfl
    rw [div_eq_mul_inv]; exact mul_mem (hGS hg) (hSinv h (hGS hh) hn)
  have toL' : ∀ x, x ∈ S → x ∈ localHenselization (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  refine ⟨fun f hf => toL' _ (hCS f ?_), fun f hf hf1 => ?_, fun i => ?_⟩
  · rw [← SetLike.mem_coe, hP.2.1]; exact ⟨f, hf, 1, one_mem _, map_one _, (div_one f).symm⟩
  · rw [← SetLike.mem_coe, hC2R] at hf
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_apply, h1]; rfl
    have hg1 : ‖g‖ < 1 := by rw [norm_div, hn, div_one] at hf1; exact hf1
    have hAZ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((A₂ : Set Ω) ∪ Z₁) ≤ S :=
      Algebra.adjoin_le fun x hx => hx.elim (hA2S x) (fun hx => hMS x (hZ₁M hx))
    obtain ⟨-, g₀, hg₀, hd⟩ := exists_isFullIn_sub_of_mem_adjoin A₂ Z₁ G S hAZ (fun x hx => by
      rcases hx with ((hx | ⟨l, rfl⟩) | (rfl | ⟨j, rfl⟩)) | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (hvar l)
      · exact Or.inr hC2x0
      · exact Or.inr (hC2x j)
      · exact Or.inl (Or.inr hx)) g hg
    have hg₀1 : ‖g₀‖ < 1 := by
      have e : g₀ = g + -(g - g₀) := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt hg1 (by rw [norm_neg]; exact hd.norm_lt_one hS1))
    have hg₀S : IsFullIn S g₀ := isFullIn_of_mem_adjoin_of_norm_lt_one Z A₂ hA2K Z₁ hZ₁M S hMS hA2m g₀ hg₀ hg₀1
    have e : g / h = ((g - g₀) + g₀) * h⁻¹ := by ring
    rw [e]
    exact (hd.add hg₀S).mul_right (hSinv h (hGS hh) hn)
  · obtain ⟨γ, e, α, β, hγ, heR, he1, hx⟩ := hH1 i
    have hUnitTimesMonomial : IsUnitTimesMonomial C' S (C₂'.x i) := by
      rw [hx, mul_assoc]
      refine IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.mul C' S (IsUnitTimesMonomial.algebraMap C' S hγ) (IsUnitTimesMonomial.of_mem_of_norm_eq_one C' S (he e heR he1) he1)) ?_
      have := isUnitTimesMonomial_laurentMonomial hSinv hx2MU hvMU α β
      exact this
    obtain ⟨δ, hδ, U, hU, hU1, ε, hxU⟩ := hUnitTimesMonomial
    have hne : algebraMap k Ω δ * ∏ l, C'.x l ^ ε l ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hδ)
      (Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l)))
    have hq : C₂'.x i / (algebraMap k Ω δ * ∏ l, C'.x l ^ ε l) = U := by
      rw [hxU, mul_right_comm, mul_div_cancel_left₀ _ hne]
    exact ⟨δ, hδ, ε, by rw [hq]; exact toL' _ hU, by rw [hq, hU1]⟩

end

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
