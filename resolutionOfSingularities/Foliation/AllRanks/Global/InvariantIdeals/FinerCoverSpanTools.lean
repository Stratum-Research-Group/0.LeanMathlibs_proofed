import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverPreserved
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverProof

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.CompleteModels
open Statement.RationalCharts

section Tools

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem spanIn_mono_subalgebra {C D : Subalgebra k E} (h : C ≤ D) (S : Set E) : spanIn C S ⊆ spanIn D S := by
  intro z hz
  change z ∈ Submodule.span C S at hz
  change z ∈ Submodule.span D S
  induction hz using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    have : c • x = (Subalgebra.inclusion h c) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem derivationSpan_mono_coeff {O O' : Set E} (h : O ⊆ O') (S : Set (Derivation k E E)) : derivationSpan O S ⊆ derivationSpan O' S := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, fun i => h (hc i), hδ, rfl⟩

theorem subalgebra_mul_mem (C : Subalgebra k E) : ∀ a ∈ (C : Set E), ∀ b ∈ (C : Set E), a * b ∈ (C : Set E) :=
  fun _ ha _ hb => C.mul_mem ha hb

theorem mem_foliationLogDerivationExtensions_of_le_of_mapsTo (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {A₁ A₂ : Subalgebra k E}
    (hA₁₂ : A₁ ≤ A₂) {P : Set E} (hPA₁ : P ⊆ A₁) (θ : Derivation k E E) (hθ : θ ∈ foliationLogDerivationExtensions K F A₁ P)
    (hpres : ∀ x ∈ A₂, θ x ∈ A₂) : θ ∈ foliationLogDerivationExtensions K F A₂ P := by
  obtain ⟨hFE, hθ1, hθP⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ
  refine (mem_foliationLogDerivationExtensions_iff K F A₂ P θ).2 ⟨hFE, hpres, fun x _ hx => ?_⟩
  exact derivation_mapsTo_spanIn A₂ P θ hpres
    (fun b hb => spanIn_mono_subalgebra hA₁₂ P (hθP b (hPA₁ hb) (Submodule.subset_span hb))) x hx

theorem awayIn_fg (C : Subalgebra k E) (hfg : C.FG) (f : E) : (awayIn C f).FG := by
  classical
  obtain ⟨s, hs⟩ := hfg
  refine ⟨insert f⁻¹ s, ?_⟩
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro z hz
    rw [Finset.coe_insert] at hz
    rcases hz with rfl | hz
    · exact Algebra.subset_adjoin (Or.inr rfl)
    · exact Algebra.subset_adjoin (Or.inl (by rw [← hs]; exact Algebra.subset_adjoin hz))
  · apply Algebra.adjoin_le
    rintro z (hz | hz)
    · have : C ≤ Algebra.adjoin k (↑(insert f⁻¹ s) : Set E) := by
        rw [← hs]
        apply Algebra.adjoin_mono
        rw [Finset.coe_insert]
        exact Set.subset_insert _ _
      exact this hz
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact Algebra.subset_adjoin (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)

theorem exists_pow_mul_mem_of_mem_awayIn (C : Subalgebra k E) {f : E} (hfC : f ∈ C) : ∀ x ∈ awayIn C f, ∃ m : ℕ, f ^ m * x ∈ C := by
  intro x hx
  unfold awayIn at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, ?_⟩
      by_cases hf0 : f = 0
      · rw [hf0]; simp
      · rw [pow_one, mul_inv_cancel₀ hf0]; exact C.one_mem
  | algebraMap c => exact ⟨0, by simpa using C.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    have e : f ^ (m₁ + m₂) * (x + y) = f ^ m₂ * (f ^ m₁ * x) + f ^ m₁ * (f ^ m₂ * y) := by ring
    rw [e]
    exact C.add_mem (C.mul_mem (C.pow_mem hfC _) h₁) (C.mul_mem (C.pow_mem hfC _) h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨m₁, h₁⟩ := hx
    obtain ⟨m₂, h₂⟩ := hy
    refine ⟨m₁ + m₂, ?_⟩
    have e : f ^ (m₁ + m₂) * (x * y) = (f ^ m₁ * x) * (f ^ m₂ * y) := by ring
    rw [e]
    exact C.mul_mem h₁ h₂

theorem exists_pow_smul_mem_foliationLogDerivationExtensions [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (hfg : C.FG) (P : Set E) {f : E} (hfP : f ∈ P) (hfC : f ∈ C) (η : Derivation k E E)
    (hη : η ∈ foliationLogDerivationExtensions K F (awayIn C f) P) : ∃ M : ℕ, f ^ M • η ∈ foliationLogDerivationExtensions K F C P := by
  classical
  obtain ⟨hFE, hηA, -⟩ := (mem_foliationLogDerivationExtensions_iff K F (awayIn C f) P η).1 hη
  obtain ⟨s, hs⟩ := hfg
  have hCA : ∀ c ∈ C, c ∈ awayIn C f := fun c hc => Algebra.subset_adjoin (Or.inl hc)
  have hsC : ∀ x ∈ s, x ∈ C := fun x hx => by rw [← hs]; exact Algebra.subset_adjoin hx
  have hm : ∀ x ∈ s, ∃ m : ℕ, f ^ m * η x ∈ C := fun x hx => exists_pow_mul_mem_of_mem_awayIn C hfC _ (hηA x (hCA x (hsC x hx)))
  choose! m hm' using hm
  set M₀ := ∑ x ∈ s, m x with hM₀
  have hgen : ∀ x ∈ s, f ^ M₀ * η x ∈ C := by
    intro x hx
    have hle : m x ≤ M₀ := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hx
    have e : f ^ M₀ * η x = f ^ (M₀ - m x) * (f ^ m x * η x) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]
    exact C.mul_mem (C.pow_mem hfC _) (hm' x hx)
  have hpres0 : ∀ c ∈ C, (f ^ M₀ • η) c ∈ C := by
    refine derivation_mapsTo_of_generators C (fun x : s => (x : E)) ?_ (f ^ M₀ • η) ?_
    · rw [← hs]
      congr 1
      ext z
      simp
    · intro x
      rw [Derivation.smul_apply, smul_eq_mul]
      exact hgen x x.2
  refine ⟨M₀ + 1, (mem_foliationLogDerivationExtensions_iff K F C P _).2 ⟨(extendedFoliation K F).smul_mem _ hFE, ?_, ?_⟩⟩
  · intro c hc
    rw [Derivation.smul_apply, smul_eq_mul, pow_succ, mul_comm (f ^ M₀) f, mul_assoc]
    have := hpres0 c hc
    rw [Derivation.smul_apply, smul_eq_mul] at this
    exact C.mul_mem hfC this
  · intro c hc _
    have h0 := hpres0 c hc
    rw [Derivation.smul_apply, smul_eq_mul] at h0
    have e : (f ^ (M₀ + 1) • η) c = ((⟨f ^ M₀ * η c, h0⟩ : C) • f : E) := by
      rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, pow_succ]
      show f ^ M₀ * f * η c = f ^ M₀ * η c * f
      ring
    rw [e]
    exact Submodule.smul_mem (Submodule.span C P) _ (Submodule.subset_span hfP)

end Tools

end Foliation.AllRanks.Global.InvariantIdeals
