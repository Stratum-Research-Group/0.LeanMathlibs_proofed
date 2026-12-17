import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionChartPropositions
open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuationClosure_mono {X Y : Set Ω} (h : X ⊆ Y) : valuationClosure w X ⊆ valuationClosure w Y := by
  intro a ha ε hε
  obtain ⟨x, hx, hax⟩ := ha ε hε
  exact ⟨x, h hx, hax⟩

theorem valuationClosure_valuationClosure_subset {X : Set Ω} : valuationClosure w (valuationClosure w X) ⊆ valuationClosure w X := by
  intro a ha ε hε
  obtain ⟨y, hy, hay⟩ := ha ε hε
  obtain ⟨x, hx, hyx⟩ := hy ε hε
  refine ⟨x, hx, ?_⟩
  have : a - x = (a - y) + (y - x) := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hay hyx)

theorem valuationClosure_subset_of_inValuationClosure {X Y : Set Ω} (h : InValuationClosure w X Y) : valuationClosure w X ⊆ valuationClosure w Y :=
  fun _ ha => valuationClosure_valuationClosure_subset w (fun ε hε => by
    obtain ⟨x, hx, hax⟩ := ha ε hε
    exact ⟨x, fun δ hδ => h x hx δ hδ, hax⟩)

theorem valuation_le_one_of_mem_valuationClosure_of_le_one {X : Set Ω} (hX : ∀ x ∈ X, w x ≤ 1) {a : Ω} (ha : a ∈ valuationClosure w X) : w a ≤ 1 := by
  obtain ⟨x, hx, hax⟩ := ha 1 one_pos
  have : a = (a - x) + x := by ring
  rw [this]
  exact le_trans (w.map_add _ _) (max_le hax.le (hX x hx))

theorem exists_pow_lt_of_lt_one {q : ℝ≥0} (hq : q < 1) {ε : ℝ≥0} (hε : 0 < ε) : ∃ n : ℕ, q ^ n < ε :=
  _root_.exists_pow_lt_of_lt_one hε hq

theorem mem_valuationClosure_of_forall_pow_approx {X : Set Ω} {a ζ : Ω} (hζ : w ζ < 1) (h : ∀ n : ℕ, ∃ c ∈ X, w (a - c) ≤ w ζ ^ n) :
    a ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hζ hε
  obtain ⟨c, hc, hac⟩ := h n
  exact ⟨c, hc, lt_of_le_of_lt hac hn⟩

theorem centerLocalization_subset {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) (T : Subring Ω)
    (hAT : ∀ a ∈ A, a ∈ T) (hinv : ∀ a ∈ T, w a = 1 → a⁻¹ ∈ T) : Desingularization.LogResolution.LocalMonomialization.centerLocalization w A ⊆ T := by
  rintro f ⟨g, hg, h, hh, hw, rfl⟩
  rw [div_eq_mul_inv]
  exact T.mul_mem (hAT g hg) (hinv h (hAT h hh) hw)

theorem mem_centerLocalization_of_mem {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) {a : Ω} (ha : a ∈ A) :
    a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A :=
  ⟨a, ha, 1, A.one_mem, by simp, by simp⟩

theorem add_mem_centerLocalization_of_mem {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) {a b : Ω}
    (ha : a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) (hb : b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) : a + b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := ha
  obtain ⟨g', hg', h', hh', hw', rfl⟩ := hb
  have h0 : h ≠ 0 := fun e => by simp [e] at hw
  have h0' : h' ≠ 0 := fun e => by simp [e] at hw'
  refine ⟨g * h' + g' * h, A.add_mem (A.mul_mem hg hh') (A.mul_mem hg' hh), h * h', A.mul_mem hh hh',
    by rw [map_mul, hw, hw', one_mul], ?_⟩
  field_simp

theorem mul_mem_centerLocalization_of_mem {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) {a b : Ω}
    (ha : a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) (hb : b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) : a * b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := ha
  obtain ⟨g', hg', h', hh', hw', rfl⟩ := hb
  refine ⟨g * g', A.mul_mem hg hg', h * h', A.mul_mem hh hh', by rw [map_mul, hw, hw', one_mul], ?_⟩
  rw [div_mul_div_comm]

theorem div_mem_centerLocalization_of_valuation_eq_one {k : Type u} [Field k] [Algebra k Ω] (A : Subalgebra k Ω) {a b : Ω}
    (ha : a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) (hb : b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A) (hb1 : w b = 1) : a / b ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A := by
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := ha
  obtain ⟨g', hg', h', hh', hw', rfl⟩ := hb
  have h0 : h ≠ 0 := fun e => by simp [e] at hw
  have h0' : h' ≠ 0 := fun e => by simp [e] at hw'
  have hg0 : g' ≠ 0 := fun e => by simp [e] at hb1
  have hwg : w g' = 1 := by rw [map_div₀, hw', div_one] at hb1; exact hb1
  refine ⟨g * h', A.mul_mem hg hh', h * g', A.mul_mem hh hg', by rw [map_mul, hw, hwg, one_mul], ?_⟩
  field_simp

theorem centerLocalization_subset_of_le {k : Type u} [Field k] [Algebra k Ω] {A B : Subalgebra k Ω} (h : A ≤ B) :
    Desingularization.LogResolution.LocalMonomialization.centerLocalization w A ⊆ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := by
  rintro f ⟨g, hg, h', hh, hw, rfl⟩
  exact ⟨g, h hg, h', h hh, hw, rfl⟩

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem inv_mem_of_valuation_eq_one {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω) [IsLocalRing S]
    (hmax : ∀ s : S, s ∈ maximalIdeal S ↔ w (s : Ω) < 1) (hS1 : ∀ s : S, w (s : Ω) ≤ 1) :
    ∀ a ∈ S, w a = 1 → a⁻¹ ∈ S := by
  intro a ha h1
  have hn : (⟨a, ha⟩ : S) ∉ maximalIdeal S := by
    rw [hmax]; simp [h1]
  obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.mp hn)
  have h1 : ((u : S) : Ω) * ((u⁻¹ : Sˣ) : S) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
  have : (u : S) = ⟨a, ha⟩ := hu
  have ha' : ((u : S) : Ω) = a := by rw [this]
  rw [ha'] at h1
  have : a⁻¹ = (((u⁻¹ : Sˣ) : S) : Ω) := (eq_inv_of_mul_eq_one_right h1).symm
  rw [this]; exact (((u⁻¹ : Sˣ) : S)).2

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
