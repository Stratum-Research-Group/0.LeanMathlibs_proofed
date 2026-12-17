import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PullbackIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m₁ m₂ : K} (h1 : m₁ ∈ monomials π R) (h2 : m₂ ∈ monomials π R) :
    m₁ * m₂ ∈ monomials π R := by
  refine ⟨mul_mem h1.1 h2.1, mul_ne_zero h1.2.1 h2.2.1, fun f hf => ⟨(h1.2.2 hf).1, ?_⟩⟩
  obtain ⟨a, ha⟩ := (h1.2.2 hf).2
  obtain ⟨b, hb⟩ := (h2.2.2 hf).2
  obtain ⟨r, hr, e1⟩ := mem_span_singleton_iff.1 ha
  obtain ⟨s, hs, e2⟩ := mem_span_singleton_iff.1 hb
  exact ⟨a + b, mem_span_singleton_iff.2 ⟨r * s, mul_mem hr hs, by rw [pow_add, e1, e2]; ring⟩⟩

theorem one_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨one_mem _, one_ne_zero, fun f hf => ⟨h hf, 1, mem_span_singleton_iff.2 ⟨f, h hf, by simp⟩⟩⟩

theorem prod_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h1 : (1 : K) ∈ monomials π R) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ l ∈ s, f l ∈ monomials π R) : ∏ l ∈ s, f l ∈ monomials π R :=
  Finset.prod_induction _ _ (fun _ _ => mul_mem_monomials) h1 h

theorem pow_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h1 : (1 : K) ∈ monomials π R) {m : K} (hm : m ∈ monomials π R) (n : ℕ) :
    m ^ n ∈ monomials π R := by
  induction n with
  | zero => simpa using h1
  | succ n ih => rw [pow_succ]; exact mul_mem_monomials ih hm

theorem pullback_subset {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf F.X J) (R : Subalgebra vk.integer K) : pullback F.X J R ⊆ R := by
  unfold pullback Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  exact mem_of_mem_span_of_subset (fun f ⟨R₀, h0, hd, hf⟩ => hd.1 (apply_subset_of_isCoherentIdealSheaf F.inv hJ h0 hf))

theorem prod_mem_span {S : Subalgebra vk.integer K} {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → K) (T : ι → Set K)
    (h : ∀ l ∈ s, a l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (T l)) :
    ∏ l ∈ s, a l ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {x | ∃ t : ι → K, (∀ l ∈ s, t l ∈ T l) ∧ x = ∏ l ∈ s, t l} := by
  induction s using Finset.induction_on with
  | empty => exact subset_span ⟨fun _ => 0, by simp, by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have h1 : a j ∈ Submodule.span S (T j) := h j (Finset.mem_insert_self _ _)
    have h2 : ∏ l ∈ s, a l ∈ Submodule.span S _ := ih (fun l hl => h l (Finset.mem_insert_of_mem hl))
    have := mul_mem_mul h1 h2
    rw [span_mul_span] at this
    refine span_mono ?_ this
    rintro _ ⟨x, hx, y, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨Function.update t j x, fun l hl => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl'
      · simpa using hx
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hl' hj)]; exact ht l hl'
    · rw [Finset.prod_insert hj, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hj)]

theorem integralClosureIdeal_eq_of_le (L : AlgebraicLemmas vk) {R S : Subalgebra vk.integer K} (h : R ≤ S) {P Q : Set K} (e : integralClosureIdeal R P = integralClosureIdeal R Q) :
    integralClosureIdeal S P = integralClosureIdeal S Q := by
  have sub : ∀ {T : Subalgebra vk.integer K} {X : Set K}, X ⊆ integralClosureIdeal T X := fun {T X} x hx => L.icl.span.2.2.1 (subset_span hx)
  have a : ∀ {X Y : Set K}, integralClosureIdeal R X = integralClosureIdeal R Y → X ⊆ integralClosureIdeal S Y := fun {X Y} e' =>
    (sub.trans e'.le).trans (L.icl.mono h sub)
  exact Set.Subset.antisymm (L.icl.mono le_rfl (a e)) (L.icl.mono le_rfl (a e.symm))

theorem integralClosureIdeal_span (L : AlgebraicLemmas vk) {S : Subalgebra vk.integer K} (P : Set K) : integralClosureIdeal S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S P) = integralClosureIdeal S P := L.icl.span.2.1

theorem exists_span_singleton_iff_of_integralClosureIdeal_eq (L : AlgebraicLemmas vk) {S : Subalgebra vk.integer K} (hN : CommutativeAlgebra.IsNormal S) (hL : CommutativeAlgebra.IsLocalSubalgebra S) {P T : Set K} {g : K}
    (hg : g ≠ 0) (d : ℕ) (hPQ : integralClosureIdeal S P = integralClosureIdeal S ((Submodule.span S {g ^ d} * Submodule.span S T : Submodule S K) : Set K)) :
    (∃ h, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S P = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h}) ↔ (∃ n, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {n}) := by
  constructor
  · rintro ⟨h, eh⟩
    have e1 : integralClosureIdeal S ((Submodule.span S {g ^ d} * Submodule.span S T : Submodule S K) : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {h} := by
      rw [← hPQ, ← integralClosureIdeal_span L P, eh, integralClosureIdeal_span L, L.icl.princ hN]
    have e2 := span_eq_of_integralClosureIdeal_eq_span L hN e1
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at e2; rw [Submodule.span_eq] at e2
    have e3 := SetLike.coe_injective e2
    by_cases h0 : h = 0
    · subst h0
      refine ⟨0, ?_⟩
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; congr 1
      rw [span_singleton_eq_bot.2 rfl, span_eq_bot]
      intro t ht
      have : g ^ d * t ∈ Submodule.span S {g ^ d} * Submodule.span S T := mul_mem_mul (mem_span_singleton_self _) (subset_span ht)
      rw [e3, span_singleton_eq_bot.2 rfl, mem_bot] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hg)
    · rw [mul_comm] at e3
      obtain ⟨a, -, ea⟩ := L.base.princ_factor hL h0 e3
      exact ⟨a, by unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [ea]⟩
  · rintro ⟨n, en⟩
    have e0 : Submodule.span S T = Submodule.span S {n} := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at en; exact SetLike.coe_injective en
    rw [e0, span_mul_span, Set.singleton_mul_singleton] at hPQ
    have e1 : integralClosureIdeal S P = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S {g ^ d * n} := by rw [hPQ]; exact (integralClosureIdeal_span L _).trans (L.icl.princ hN)
    exact ⟨_, span_eq_of_integralClosureIdeal_eq_span L hN e1⟩
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsSimultaneousSlices
