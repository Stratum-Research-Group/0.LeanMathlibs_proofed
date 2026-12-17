import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialRadicalSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem exists_mem_of_forall₂ {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons (b := b) h t, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', hr⟩ := exists_mem_of_forall₂ t a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hr⟩

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R' R : Subalgebra vk.integer K} (hw : w.HasCenter R') (hd : Dominates R' R) :
    w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ?_⟩
  have hf' : f ∈ R' := hd.1 hf
  refine ⟨(hw.2 f hf').1, ?_⟩
  rw [(hw.2 f hf').2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h
    have : f ∈ nonunitsIn R' := hd.2 (show f ∈ nonunitsIn R from ⟨hf, h⟩)
    exact this.2

theorem subset_span {R : Subalgebra vk.integer K} {S : Set K} : S ⊆ span R S := Submodule.subset_span

theorem span_subset_span {R R' : Subalgebra vk.integer K} {S T : Set K} (h : R ≤ R') (hS : S ⊆ span R' T) :
    span R S ⊆ span R' T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (Submodule.span R' T).zero_mem
  | add x y _ _ hx hy => exact (Submodule.span R' T).add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]; exact (Submodule.span R' T).smul_mem _ hx

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {g x : K} : x ∈ span R {g} ↔ ∃ r ∈ R, x = r * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mul_mem_span {R : Subalgebra vk.integer K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ span R S) :
    r * x ∈ span R S := by
  have : r * x = (⟨r, hr⟩ : R) • x := rfl
  rw [this]; exact (Submodule.span R S).smul_mem _ hx

theorem mul_mem_span_image_mul {R : Subalgebra vk.integer K} {S : Set K} (c : K) {x : K} (hx : x ∈ span R S) :
    c * x ∈ span R ((fun y => c * y) '' S) := by
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span ⟨x, hx, rfl⟩
  | zero => rw [mul_zero]; exact (Submodule.span R _).zero_mem
  | add _ _ _ _ hx hy => rw [mul_add]; exact (Submodule.span R _).add_mem hx hy
  | smul a x _ hx =>
    have e : c * (a • x) = a • (c * x) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact (Submodule.span R _).smul_mem _ hx

theorem span_span_eq {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R' (span R S) = span R' S :=
  Set.Subset.antisymm (span_subset_span le_rfl (span_subset_span h subset_span))
    (span_subset_span le_rfl (fun x hx => subset_span (subset_span hx)))

theorem radical_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {S : Set K} : radical R S ⊆ radical R' S :=
  fun _ hf => ⟨h hf.1, hf.2.choose, span_subset_span h subset_span hf.2.choose_spec⟩

theorem mul_mem_radical_singleton {R : Subalgebra vk.integer K} {m x r : K} (hx : x ∈ radical R {m}) (hr : r ∈ R) : r * x ∈ radical R {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨R.mul_mem hr hxR, n, ?_⟩
  obtain ⟨a, ha, e⟩ := mem_span_singleton_iff.1 hn
  exact mem_span_singleton_iff.2 ⟨r ^ n * a, R.mul_mem (R.pow_mem hr n) ha, by rw [mul_pow, e]; ring⟩

theorem mem_radical_singleton_iff {R : Subalgebra vk.integer K} {m z : K} (hm : m ∈ R) (hz : z ∈ R) :
    z ∈ radical R {m} ↔ (⟨z, hz⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  rw [Ideal.mem_radical_iff]
  constructor
  · rintro ⟨-, n, hn⟩
    obtain ⟨a, ha, e⟩ := mem_span_singleton_iff.1 hn
    refine ⟨n, Ideal.mem_span_singleton'.2 ⟨⟨a, ha⟩, ?_⟩⟩
    apply Subtype.ext
    simp [e]
  · rintro ⟨n, hn⟩
    obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨hz, n, mem_span_singleton_iff.2 ⟨a, a.2, ?_⟩⟩
    have := congrArg Subtype.val e
    simpa using this.symm

theorem add_mem_radical_singleton {R : Subalgebra vk.integer K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radical R {m}) (hy : y ∈ radical R {m}) :
    x + y ∈ radical R {m} := by
  have hx' := (mem_radical_singleton_iff hm hx.1).1 hx
  have hy' := (mem_radical_singleton_iff hm hy.1).1 hy
  rw [mem_radical_singleton_iff hm (R.add_mem hx.1 hy.1)]
  exact add_mem hx' hy'

theorem zero_mem_radical_singleton {R : Subalgebra vk.integer K} {m : K} : (0 : K) ∈ radical R {m} :=
  ⟨R.zero_mem, 1, by rw [pow_one]; exact (Submodule.span R _).zero_mem⟩

theorem span_subset_radical_singleton {R : Subalgebra vk.integer K} {m : K} {S : Set K} (hm : m ∈ R) (hS : ∀ y ∈ S, y ∈ radical R {m}) :
    span R S ⊆ radical R {m} := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => exact zero_mem_radical_singleton
  | add y z _ _ hy hz => exact add_mem_radical_singleton hm hy hz
  | smul a y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_radical_singleton hy a.2

theorem radical_span_singleton {R : Subalgebra vk.integer K} {m : K} : radical R (span R {m}) = radical R {m} := by
  unfold radical
  have : span R (span R {m}) = span R {m} := by
    simp only [span, Submodule.span_eq]
  rw [this]

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {a b : K} (ha : a ∈ monomials π R) (hb : b ∈ monomials π R) :
    a * b ∈ monomials π R := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := ha.2.2 hf
  obtain ⟨-, n', hn'⟩ := hb.2.2 hf
  obtain ⟨r, hr, e⟩ := mem_span_singleton_iff.1 hn
  obtain ⟨r', hr', e'⟩ := mem_span_singleton_iff.1 hn'
  exact ⟨hfR, n + n', mem_span_singleton_iff.2 ⟨r * r', R.mul_mem hr hr', by rw [pow_add, e, e']; ring⟩⟩

theorem pow_mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {g m : K} (hg : g ∈ monomials π R) (hm : m ∈ monomials π R) :
    ∀ d : ℕ, g ^ d * m ∈ monomials π R
  | 0 => by rw [pow_zero, one_mul]; exact hm
  | d + 1 => by
    have := mul_mem_monomials hg (pow_mul_mem_monomials hg hm d)
    rw [pow_succ]; convert this using 1; ring

theorem span_singleton_pow_le {R : Subalgebra vk.integer K} (g : K) :
    ∀ d : ℕ, (Submodule.span R {g} ^ d : Submodule R K) ≤ Submodule.span R {g ^ d}
  | 0 => by
    rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | d + 1 => by
    rw [pow_succ, pow_succ]
    calc (Submodule.span R {g} ^ d * Submodule.span R {g} : Submodule R K)
        ≤ Submodule.span R {g ^ d} * Submodule.span R {g} := mul_le_mul' (span_singleton_pow_le g d) le_rfl
      _ = Submodule.span R {g ^ d * g} := by rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem subset_of_isLogDerivativeClosure {π I MI : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    (h : IsLogDerivativeClosure π I MI R) : I R ⊆ MI R := by
  obtain ⟨c, τ, h0, -, hM⟩ := h
  intro f hf
  rw [hM]
  apply Submodule.subset_span
  refine ⟨f, hf, 0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, h0]

theorem hasLogTaylorExpansion_mono {π : IdealSheaf vk K} {R : Subalgebra vk.integer K}
    {P Q : ∀ σ : Type, (K → MvPowerSeries σ K) → Prop} (h : HasLogTaylorExpansion π R P)
    (hPQ : ∀ σ τ, P σ τ → Q σ τ) : HasLogTaylorExpansion π R Q := by
  obtain ⟨c, τ, h0, hT, hP⟩ := h
  exact ⟨c, τ, h0, hT, hPQ _ _ hP⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MonomialRadicalSpan
