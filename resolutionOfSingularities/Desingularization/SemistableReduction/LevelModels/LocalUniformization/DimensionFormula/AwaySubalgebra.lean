import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_of_mem {A : Subalgebra vk.integer K} {N : Submodule A K} {c y : K} (hc : c ∈ A) (hy : y ∈ N) : c * y ∈ N :=
  N.smul_mem (⟨c, hc⟩ : A) hy

theorem le_away (A : Subalgebra vk.integer K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (A : Subalgebra vk.integer K) (f : K) : f⁻¹ ∈ away A f := Algebra.subset_adjoin (Or.inr rfl)

theorem away_le {A C : Subalgebra vk.integer K} {f : K} (h : A ≤ C) (hf : f⁻¹ ∈ C) : away A f ≤ C :=
  Algebra.adjoin_le (Set.union_subset h (Set.singleton_subset_iff.2 hf))

theorem mem_away {A : Subalgebra vk.integer K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ away A f ↔ ∃ n : ℕ, f ^ n * x ∈ A := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
      · rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact one_mem _⟩
    | algebraMap r => exact ⟨0, by simpa using A.algebraMap_mem r⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [this]; exact add_mem (mul_mem (pow_mem hf _) hn) (mul_mem (pow_mem hf _) hm)
    | mul x y _ _ a b =>
      obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have : f ^ (n + m) * (x * y) = (f ^ n * x) * (f ^ m * y) := by ring
      rw [this]; exact mul_mem hn hm
  · rintro ⟨n, hn⟩
    have : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [this]; exact mul_mem (pow_mem (inv_mem_away A f) _) (le_away A f hn)

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (T : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T := by
  intro x hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem_of_mem (h r.2) a

theorem mem_span_away_iff {A : Subalgebra vk.integer K} {S : Set K} {f x : K} (hf : f ∈ A) (h0 : f ≠ 0) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (away A f) S ↔ ∃ n : ℕ, f ^ n * x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A S := by
  constructor
  · intro hx
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨0, by simpa using subset_span hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, hn⟩ := a; obtain ⟨m, hm⟩ := b
      refine ⟨n + m, ?_⟩
      have : f ^ (n + m) * (x + y) = f ^ m * (f ^ n * x) + f ^ n * (f ^ m * y) := by ring
      rw [this]; exact add_mem (mul_mem_of_mem (pow_mem hf _) hn) (mul_mem_of_mem (pow_mem hf _) hm)
    | smul r x _ a =>
      obtain ⟨n, hn⟩ := a
      obtain ⟨l, hl⟩ := (mem_away hf h0).1 r.2
      refine ⟨l + n, ?_⟩
      show f ^ (l + n) * ((r : K) * x) ∈ _
      have : f ^ (l + n) * ((r : K) * x) = (f ^ l * r) * (f ^ n * x) := by ring
      rw [this]; exact mul_mem_of_mem hl hn
  · rintro ⟨n, hn⟩
    have : x = (f⁻¹) ^ n * (f ^ n * x) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]
    rw [this]
    exact mul_mem_of_mem (pow_mem (inv_mem_away A f) _) (span_subset_span_of_le (le_away A f) S hn)

theorem not_isUnitIn_localizationAt_of_mem {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) {a : A} (ha : a ∈ p) :
    ¬ IsUnitIn (localizationAt A p) (a : K) := by
  rintro ⟨-, h0, hi⟩
  obtain ⟨c, s, hs, e⟩ := (mem_localizationAt_iff hp).1 hi
  apply hs
  have h1 : (c : K) = (a : K)⁻¹ * s := by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hs)]
  have : s = a * c := Subtype.ext (by
    show (s : K) = a * c
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h0, one_mul])
  rw [this]; exact p.mul_mem_right _ ha

theorem isUnitIn_localizationAt_iff {A : Subalgebra vk.integer K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    IsUnitIn (localizationAt A p) (a : K) ↔ a ∉ p :=
  ⟨fun h ha => not_isUnitIn_localizationAt_of_mem hp ha h, fun h => isUnitIn_localizationAt h⟩

theorem exists_subset_away_of_finite {A R : Subalgebra vk.integer K} {T : Set K} (hR : R ∈ spec A) (hT : T.Finite) (hTR : T ⊆ R) :
    ∃ f ∈ A, IsUnitIn R f ∧ T ⊆ away A f := by
  obtain ⟨p, hp, rfl⟩ := hR
  classical
  obtain ⟨F, rfl⟩ := hT.exists_finset_coe
  clear hT
  have key : ∃ f : A, f ∉ p ∧ ∀ t ∈ (F : Set K), (f : K) * t ∈ A := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
    | insert a F ha ih =>
      obtain ⟨f, hf, hF⟩ := ih (fun x hx => hTR (by simp [hx]))
      obtain ⟨b, s, hs, e⟩ := (mem_localizationAt_iff hp).1 (hTR (Finset.mem_coe.2 (Finset.mem_insert_self a F)))
      refine ⟨f * s, fun h => (hp.mem_or_mem h).elim hf hs, ?_⟩
      intro t ht
      rw [Finset.coe_insert] at ht
      rcases ht with rfl | ht
      · have : ((f * s : A) : K) * t = f * b := by
          rw [e]; push_cast; field_simp [coe_ne_zero_of_not_mem hs]
        rw [this]; exact mul_mem f.2 b.2
      · have : ((f * s : A) : K) * t = s * (f * t) := by push_cast; ring
        rw [this]; exact mul_mem s.2 (hF t ht)
  obtain ⟨f, hf, hF⟩ := key
  refine ⟨f, f.2, isUnitIn_localizationAt hf, fun t ht => (mem_away f.2 (coe_ne_zero_of_not_mem hf)).2 ⟨1, by rw [pow_one]; exact hF t ht⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers
