import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.CommonDenominator
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
  (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)

abbrev AllMonomials (m : Ω) : Prop := IsPureMonomial w C x W θ m

def EventuallyUnit (e : Ω) : Prop :=
  ∃ M : Finset Ω, (∀ m ∈ M, AllMonomials w C x W θ m) ∧ ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' →
    (∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m) → e ∈ LocalizedCoordinateRing w C π x' W θ ∧ w e = 1

def EventuallyVisible (ψ : Ω) : Prop :=
  ∃ M : Finset Ω, (∀ m ∈ M, AllMonomials w C x W θ m) ∧ ∀ (π : C) (x' : Fin r → Ω), IsAdmissible w C x π x' →
    (∀ m ∈ M, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' m) → DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' ψ

def Decomposition (ψ : Ω) : Prop :=
  ∃ γ : C, γ ≠ 0 ∧ ∃ a : Fin r → ℤ, ∃ e : Ω, ψ = algebraMap C Ω γ * (∏ i, x i ^ a i) * e ∧ EventuallyUnit w C x W θ e

def PolynomialDecomposition (p : ℕ) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → IsSemistableShape w C x W θ → OrthogonalTheta w C x W θ →
    ∀ f ∈ Algebra.adjoin C (Set.range x ∪ Set.range W), f ≠ 0 → Decomposition w C x W θ f

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}

theorem EventuallyUnit.mul {e₁ e₂ : Ω} (h₁ : EventuallyUnit w C x W θ e₁) (h₂ : EventuallyUnit w C x W θ e₂) :
    EventuallyUnit w C x W θ (e₁ * e₂) := by
  classical
  obtain ⟨M₁, hM₁, k₁⟩ := h₁
  obtain ⟨M₂, hM₂, k₂⟩ := h₂
  refine ⟨M₁ ∪ M₂, fun m hm => ?_, fun π x' hadm hs => ?_⟩
  · rcases Finset.mem_union.1 hm with h | h
    exacts [hM₁ m h, hM₂ m h]
  · obtain ⟨a₁, b₁⟩ := k₁ π x' hadm fun m hm => hs m (Finset.mem_union_left _ hm)
    obtain ⟨a₂, b₂⟩ := k₂ π x' hadm fun m hm => hs m (Finset.mem_union_right _ hm)
    exact ⟨center_mul a₁ a₂, by rw [map_mul, b₁, b₂, one_mul]⟩

theorem EventuallyUnit.inv {e : Ω} (h : EventuallyUnit w C x W θ e) : EventuallyUnit w C x W θ e⁻¹ := by
  obtain ⟨M, hM, k⟩ := h
  refine ⟨M, hM, fun π x' hadm hs => ?_⟩
  obtain ⟨a, b⟩ := k π x' hadm hs
  exact ⟨center_inv a b, by rw [map_inv₀, b, inv_one]⟩

theorem Decomposition.mul (hx : ∀ i, x i ≠ 0) {ψ₁ ψ₂ : Ω} (h₁ : Decomposition w C x W θ ψ₁) (h₂ : Decomposition w C x W θ ψ₂) :
    Decomposition w C x W θ (ψ₁ * ψ₂) := by
  obtain ⟨γ₁, hγ₁, a₁, e₁, rfl, u₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, a₂, e₂, rfl, u₂⟩ := h₂
  refine ⟨γ₁ * γ₂, mul_ne_zero hγ₁ hγ₂, a₁ + a₂, e₁ * e₂, ?_, u₁.mul u₂⟩
  rw [prod_zpow_add hx, map_mul]
  ring

theorem Decomposition.inv {ψ : Ω} (h : Decomposition w C x W θ ψ) : Decomposition w C x W θ ψ⁻¹ := by
  obtain ⟨γ, hγ, a, e, rfl, u⟩ := h
  refine ⟨γ⁻¹, inv_ne_zero hγ, -a, e⁻¹, ?_, u.inv⟩
  rw [prod_zpow_neg, map_inv₀, mul_inv, mul_inv]

theorem Decomposition.isUnit_eval {ψ : Ω} (h : Decomposition w C x W θ ψ) : EventuallyVisible w C x W θ ψ := by
  classical
  obtain ⟨γ, hγ, a, e, rfl, M, hM, k⟩ := h
  refine ⟨insert (algebraMap C Ω γ * ∏ i, x i ^ a i) M, fun m hm => ?_, fun π x' hadm hs => ?_⟩
  · rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact ⟨γ, hγ, a, 1, (mul_one _).symm, fun _ _ _ => ⟨one_mem_center, map_one w⟩⟩
    · exact hM m h
  obtain ⟨he, we⟩ := k π x' hadm fun m hm => hs m (Finset.mem_insert_of_mem hm)
  obtain ⟨l1, l2, l3⟩ := hs _ (Finset.mem_insert_self _ _)
  have hw : w (algebraMap C Ω γ * (∏ i, x i ^ a i) * e) = w (algebraMap C Ω γ * ∏ i, x i ^ a i) := by
    rw [map_mul _ _ e, we, mul_one]
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_⟩
  · rw [mul_comm]; exact l1.unit_mul he we
  · rw [hw] at h1
    exact center_mul (l2 h1) he
  · rw [hw] at h1
    obtain ⟨ϖ, hϖ, g, hg, e'⟩ := l3 h1
    exact ⟨ϖ, hϖ, g * e, center_mul hg he, by rw [e', mul_assoc]⟩

theorem generator_mem_localRing {π : C} {x' : Fin r → Ω} : θ ∈ LocalizedCoordinateRing w C π x' W θ :=
  mem_center_of_mem (Algebra.subset_adjoin (Or.inr rfl))

theorem exists_decomposition_of_orthogonal (ho : OrthogonalTheta w C x W θ)
    (hE : ∀ c ∈ InitialDivisor C x W, c ≠ 0 → Decomposition w C x W θ c) (hx : ∀ i, x i ≠ 0) :
    ∀ ψ ∈ grothendieckGroup C x W θ, ψ ≠ 0 → Decomposition w C x W θ ψ := by
  classical
  intro ψ hψ hψ0
  obtain ⟨m, horth, hspan⟩ := ho
  obtain ⟨c, hc, rfl⟩ := hspan ψ hψ
  have hex : ∃ i, c i ≠ 0 := by
    by_contra hn
    simp only [not_exists, not_not] at hn
    exact hψ0 (Finset.sum_eq_zero fun i _ => by rw [hn i, zero_mul])
  obtain ⟨i₁, hi₁⟩ := hex
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => w (c i)) ⟨i₁, Finset.mem_univ _⟩
  have hc0 : c i₀ ≠ 0 := by
    intro h0
    have := hi₀ i₁ (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hi₁ ((Valuation.zero_iff w).1 (le_antisymm this zero_le))
  set ρ : Fin m → Ω := fun i => c i / c i₀ with hρ
  have hρE : ∀ i, ρ i ∈ InitialDivisor C x W := fun i => div_mem (hc i) (hc i₀)
  have hρle : ∀ i, w (ρ i) ≤ 1 := fun i => by
    simp only [hρ, map_div₀]
    exact div_le_one_of_le₀ (hi₀ i (Finset.mem_univ _)) zero_le
  have hρ1 : ρ i₀ = 1 := div_self hc0
  have hsum : ∑ i, c i * θ ^ (i : ℕ) = c i₀ * ∑ i, ρ i * θ ^ (i : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hρ]; field_simp
  have hw1 : w (∑ i, ρ i * θ ^ (i : ℕ)) = 1 := by
    rw [horth ρ hρE]
    refine le_antisymm (Finset.sup_le fun i _ => hρle i) ?_
    have := Finset.le_sup (f := fun i => w (ρ i)) (Finset.mem_univ i₀)
    simpa [hρ1] using this
  choose! Mf hMf using fun i (h : ρ i ≠ 0) => (hE (ρ i) (hρE i) h).isUnit_eval
  have hu : EventuallyUnit w C x W θ (∑ i, ρ i * θ ^ (i : ℕ)) := by
    refine ⟨(Finset.univ.filter fun i => ρ i ≠ 0).biUnion Mf, fun m hm => ?_, fun π x' hadm hs => ⟨?_, hw1⟩⟩
    · obtain ⟨i, hi, hm'⟩ := Finset.mem_biUnion.1 hm
      exact (hMf i (Finset.mem_filter.1 hi).2).1 m hm'
    · refine (valuationCenterSubset (BlowupChartRing w C π x' W θ)).sum_mem fun i _ => (valuationCenterSubset (BlowupChartRing w C π x' W θ)).mul_mem ?_
        ((valuationCenterSubset (BlowupChartRing w C π x' W θ)).pow_mem generator_mem_localRing _)
      by_cases h0 : ρ i = 0
      · rw [h0]; exact (valuationCenterSubset (BlowupChartRing w C π x' W θ)).zero_mem
      · exact ((hMf i h0).2 π x' hadm fun m hm => hs m (Finset.mem_biUnion.2
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩, hm⟩)).2.1 (hρle i)
  obtain ⟨γ, hγ, a, e, he, hue⟩ := hE (c i₀) (hc i₀) hc0
  exact ⟨γ, hγ, a, e * ∑ i, ρ i * θ ^ (i : ℕ), by rw [hsum, he]; ring, hue.mul hu⟩

end

theorem isMonomial_of {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}
    (hP : ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω), PolynomialDecomposition w C x W θ p) : LocalUniformizationOfMonomialization p w C := by
  intro hp hS r s x W θ hsh ho ψ hψ hψ0
  have hx : ∀ i, x i ≠ 0 := hsh.1.1
  have hE : ∀ c ∈ InitialDivisor C x W, c ≠ 0 → Decomposition w C x W θ c := by
    intro c hc hc0
    obtain ⟨f, hf, g, hg, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    have hg0 : g ≠ 0 := fun h0 => hc0 (by rw [h0, div_zero])
    have hf0 : f ≠ 0 := fun h0 => hc0 (by rw [h0, zero_div])
    rw [div_eq_mul_inv]
    exact (hP r s x W θ hp hS hsh ho f hf hf0).mul hx (hP r s x W θ hp hS hsh ho g hg hg0).inv
  exact (exists_decomposition_of_orthogonal ho hE hx ψ hψ hψ0).isUnit_eval

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
