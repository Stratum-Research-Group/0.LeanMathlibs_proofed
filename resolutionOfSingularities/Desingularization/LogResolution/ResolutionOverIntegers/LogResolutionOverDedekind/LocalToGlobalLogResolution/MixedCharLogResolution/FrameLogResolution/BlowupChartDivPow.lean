import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_span_of_le {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) {y : K} (hy : y ∈ Submodule.span A S) :
    y ∈ Submodule.span R S := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨a, h a.2⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem mem_span_pow_of_le {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) : ∀ e : ℕ,
    ∀ y ∈ ((Submodule.span A S) ^ e : Submodule A K), y ∈ ((Submodule.span R S) ^ e : Submodule R K)
  | 0, y, hy => by
    rw [pow_zero] at hy ⊢
    exact mem_one_of_mem (h (mem_of_mem_one hy))
  | e + 1, y, hy => by
    rw [pow_succ] at hy ⊢
    exact Submodule.mul_induction_on (C := fun y => y ∈ (Submodule.span R S) ^ e * Submodule.span R S) hy
      (fun a ha b hb => Submodule.mul_mem_mul (mem_span_pow_of_le h S e a ha) (mem_span_of_le h S hb))
      (fun x y hx hy => add_mem hx hy)

theorem idealIntegralClosure_span_pow_subset_of_le (hIc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms k) {A R : Subalgebra k K} (h : A ≤ R) (S : Set K) (e : ℕ) :
    idealIntegralClosure A (((Submodule.span A S) ^ e : Submodule A K) : Set K) ⊆
      idealIntegralClosure R (((Submodule.span R S) ^ e : Submodule R K) : Set K) :=
  hIc.mono h (fun y hy => (hIc.span (R := R)).2.2.1 (Submodule.subset_span (mem_span_pow_of_le h S e y hy)))

theorem mul_mem_idealIntegralClosure_span_pow_add (hIc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms k) {R : Subalgebra k K} {S : Set K} {e f : ℕ} {b c : K}
    (hb : b ∈ idealIntegralClosure R (((Submodule.span R S) ^ e : Submodule R K) : Set K))
    (hc : c ∈ ((Submodule.span R S) ^ f : Submodule R K)) :
    b * c ∈ idealIntegralClosure R (((Submodule.span R S) ^ (e + f) : Submodule R K) : Set K) := by
  have hc' : c ∈ idealIntegralClosure R (((Submodule.span R S) ^ f : Submodule R K) : Set K) :=
    (hIc.span (R := R)).2.2.1 (Submodule.subset_span hc)
  have := hIc.mul hb hc'
  rwa [Submodule.span_eq, Submodule.span_eq, ← pow_add] at this

theorem div_pow_mem_of_mem_span_pow {R O : Subalgebra k K} {S : Set K} {s : K} (hRO : R ≤ O) (hS : ∀ f ∈ S, f / s ∈ O) :
    ∀ e : ℕ, ∀ y ∈ ((Submodule.span R S) ^ e : Submodule R K), y / s ^ e ∈ O
  | 0, y, hy => by
    rw [pow_zero, div_one]
    rw [pow_zero] at hy
    exact hRO (mem_of_mem_one hy)
  | e + 1, y, hy => by
    have hb : ∀ b ∈ Submodule.span R S, b / s ∈ O := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem x hx => exact hS x hx
      | zero => rw [zero_div]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
      | smul a x _ hx =>
        show (a : K) * x / s ∈ O
        rw [mul_div_assoc]
        exact O.mul_mem (hRO a.2) hx
    rw [pow_succ] at hy
    exact Submodule.mul_induction_on (C := fun y => y / s ^ (e + 1) ∈ O) hy
      (fun a ha b hb' => by
        show a * b / s ^ (e + 1) ∈ O
        rw [pow_succ, mul_div_mul_comm]
        exact O.mul_mem (div_pow_mem_of_mem_span_pow hRO hS e a ha) (hb b hb'))
      (fun x y hx hy => by
        show (x + y) / s ^ (e + 1) ∈ O
        rw [add_div]
        exact add_mem hx hy)

theorem div_pow_mem_normalization_blowupChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {R : Subalgebra k K} {S : Set K} {s m : K} {e : ℕ}
    (hm : m ∈ idealIntegralClosure R (((Submodule.span R S) ^ e : Submodule R K) : Set K)) :
    m / s ^ e ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (blowupChart R S s) := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationLocalization.mem_normalization_iff_isIntegral]
  refine hB.normal_val.2 fun O hO hAO => ?_
  have hR : R ≤ O := fun y hy => hAO (Algebra.subset_adjoin (Or.inl hy))
  have hS : ∀ f ∈ S, f / s ∈ O := fun f hf => hAO (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
  have hm' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IntegralClosureAxioms.mem_spanIn_of_mem_idealIntegralClosure hm hO hR
  have key : ∀ y ∈ Submodule.span O (((Submodule.span R S) ^ e : Submodule R K) : Set K),
      y / s ^ e ∈ O := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact div_pow_mem_of_mem_span_pow hR hS e x hx
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      show (a : K) * x / s ^ e ∈ O
      rw [mul_div_assoc]
      exact O.mul_mem a.2 hx
  exact key m hm'

theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : ∀ n : ℕ, IsUnitIn R (a ^ n)
  | 0 => by rw [pow_zero]; exact isUnitIn_one
  | n + 1 => by rw [pow_succ]; exact isUnitIn_mul (isUnitIn_pow ha n) ha

theorem exists_unit_mul_mem_blowupChart_of_isLocalizationOf {A R : Subalgebra k K} (hl : IsLocalizationOf A R) (S : Set K) (s : K) {y : K} (hy : y ∈ blowupChart R S s) :
    ∃ d, (d ∈ A ∧ IsUnitIn R d) ∧ d * y ∈ blowupChart A S s := by
  have hA : ∀ a ∈ A, a ∈ blowupChart A S s := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl.2 x hx
      exact ⟨b, ⟨hb, hbu⟩, by rw [mul_comm, div_mul_cancel₀ a hbu.2.1]; exact hA a ha⟩
    · exact ⟨1, ⟨A.one_mem, isUnitIn_one⟩, by
        rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)⟩
  | algebraMap r =>
    exact ⟨1, ⟨A.one_mem, isUnitIn_one⟩, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, ⟨h₁, u₁⟩, hx⟩ := hx
    obtain ⟨d₂, ⟨h₂, u₂⟩, hy⟩ := hy
    refine ⟨d₁ * d₂, ⟨A.mul_mem h₁ h₂, isUnitIn_mul u₁ u₂⟩, ?_⟩
    have e : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
    rw [e]
    exact add_mem (Subalgebra.mul_mem _ (hA _ h₂) hx) (Subalgebra.mul_mem _ (hA _ h₁) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, ⟨h₁, u₁⟩, hx⟩ := hx
    obtain ⟨d₂, ⟨h₂, u₂⟩, hy⟩ := hy
    refine ⟨d₁ * d₂, ⟨A.mul_mem h₁ h₂, isUnitIn_mul u₁ u₂⟩, ?_⟩
    have e : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ hx hy

theorem exists_mul_div_pow_mem_blowupChart {R : Subalgebra k K} {M : Set K} {m g : K} (hm0 : m ≠ 0) (hmM : m ∈ M) {y : K}
    (hy : y ∈ blowupChart R M m) : ∃ N : ℕ, y * (m / g) ^ N ∈ blowupChart R M g := by
  have hv : m / g ∈ blowupChart R M g := Algebra.subset_adjoin (Or.inr ⟨m, hmM, rfl⟩)
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, by rw [pow_zero, mul_one]; exact Algebra.subset_adjoin (Or.inl hx)⟩
    · refine ⟨1, ?_⟩
      rw [pow_one, div_mul_div_cancel₀ hm0]
      exact Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨N + N', ?_⟩
    have e : (x + y) * (m / g) ^ (N + N') =
        (x * (m / g) ^ N) * (m / g) ^ N' + (y * (m / g) ^ N') * (m / g) ^ N := by
      ring
    rw [e]
    exact add_mem (Subalgebra.mul_mem _ hN (Subalgebra.pow_mem _ hv _))
      (Subalgebra.mul_mem _ hN' (Subalgebra.pow_mem _ hv _))
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨N + N', ?_⟩
    have e : (x * y) * (m / g) ^ (N + N') = (x * (m / g) ^ N) * (y * (m / g) ^ N') := by ring
    rw [e]
    exact Subalgebra.mul_mem _ hN hN'

theorem mem_spec_of_mem_spec_of_isUnitIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) {C C₂ R' : Subalgebra k K} {v : K} (hv : IsUnitIn R' v) (hv₂ : v ∈ C₂)
    (hC₂ : C₂ ≤ R') (hL : ∀ y ∈ C, ∃ N : ℕ, y * v ^ N ∈ C₂) (h : R' ∈ spec C) : R' ∈ spec C₂ := by
  obtain ⟨hloc, hlo⟩ := hB.spec_iff.1 h
  refine hB.spec_iff.2 ⟨hloc, hC₂, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlo.2 x hx
  obtain ⟨N₁, h₁⟩ := hL a ha
  obtain ⟨N₂, h₂⟩ := hL b hb
  refine ⟨a * v ^ N₁ * v ^ N₂, C₂.mul_mem h₁ (C₂.pow_mem hv₂ _), b * v ^ N₂ * v ^ N₁,
    C₂.mul_mem h₂ (C₂.pow_mem hv₂ _), isUnitIn_mul (isUnitIn_mul hbu (isUnitIn_pow hv _)) (isUnitIn_pow hv _), ?_⟩
  have hw : v ^ N₁ * v ^ N₂ ≠ 0 := mul_ne_zero (pow_ne_zero _ hv.2.1) (pow_ne_zero _ hv.2.1)
  rw [show a * v ^ N₁ * v ^ N₂ = a * (v ^ N₁ * v ^ N₂) by ring,
    show b * v ^ N₂ * v ^ N₁ = b * (v ^ N₁ * v ^ N₂) by ring, mul_div_mul_right _ _ hw]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupIntegralClosure
