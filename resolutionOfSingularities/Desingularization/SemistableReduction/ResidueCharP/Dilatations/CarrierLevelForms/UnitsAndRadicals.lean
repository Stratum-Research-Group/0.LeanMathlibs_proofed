import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mul_mem_nonunitsIn {ξ : Subalgebra vk.integer K} {r x : K} (hr : r ∈ ξ) (hx : x ∈ nonunitsIn ξ) : r * x ∈ nonunitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨ξ.mul_mem hr hx1, fun ⟨_, h0, hi⟩ => hx2 ⟨hx1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : x⁻¹ = r * (r * x)⁻¹ := by rw [mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul h0)]
  rw [this]; exact ξ.mul_mem hr hi

theorem zero_mem_nonunitsIn (ξ : Subalgebra vk.integer K) : (0 : K) ∈ nonunitsIn ξ := ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonunitsIn {ξ : Subalgebra vk.integer K} (hξ : IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ nonunitsIn ξ) (hy : y ∈ nonunitsIn ξ) :
    x + y ∈ nonunitsIn ξ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  refine ⟨ξ.add_mem hx1 hy1, fun ⟨_, h0, hi⟩ => ?_⟩
  rcases hξ (x * (x + y)⁻¹) (ξ.mul_mem hx1 hi) with h | h
  · rw [mul_comm] at h; exact (mul_mem_nonunitsIn hi ⟨hx1, hx2⟩).2 h
  · have e : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by field_simp; ring
    rw [e] at h; exact (mul_mem_nonunitsIn hi ⟨hy1, hy2⟩).2 h

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isUnitIn_of_le {B ξ : Subalgebra vk.integer K} (h : B ≤ ξ) {a : K} (ha : IsUnitIn B a) : IsUnitIn ξ a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_sub {B ξ : Subalgebra vk.integer K} (hB : IsLocalSubalgebra B) (hBξ : B ≤ ξ) {t p : K} (ht : IsUnitIn B t)
    (hp : p ∈ nonunitsIn ξ) (hpB : p ∈ B) : IsUnitIn B (t - p) := by
  rcases hB (p * t⁻¹) (B.mul_mem hpB ht.2.2) with h | h
  · rw [mul_comm] at h; exact absurd (isUnitIn_of_le hBξ h) (mul_mem_nonunitsIn (hBξ ht.2.2) hp).2
  · have e : t - p = (1 - p * t⁻¹) * t := by field_simp [ht.2.1]
    rw [e]; exact isUnitIn_mul h ht

theorem mem_closureIdeal_iff {ξ B : Subalgebra vk.integer K} (h : B ≤ ξ) {x : K} : x ∈ closureIdeal ξ B ↔ x ∈ B ∧ x ∈ nonunitsIn ξ :=
  ⟨fun ⟨a, b⟩ => ⟨a, b h⟩, fun ⟨a, b⟩ => ⟨a, fun _ => b⟩⟩

theorem pow_le_one_of_le_one {O : Subalgebra vk.integer K} {J : Submodule O K} (hJ : J ≤ 1) (n : ℕ) : J ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact (mul_le_mul' ih hJ).trans (by simp)

theorem mem_of_mem_one_submodule {O : Subalgebra vk.integer K} {x : K} (h : x ∈ (1 : Submodule O K)) : x ∈ O := by
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 h; exact y.2

theorem mem_one_submodule_of_mem {O : Subalgebra vk.integer K} {x : K} (h : x ∈ O) : x ∈ (1 : Submodule O K) :=
  Submodule.mem_one.2 ⟨⟨x, h⟩, rfl⟩

theorem exists_eq_div_pow_of_mem_adjoin {O : Subalgebra vk.integer K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) :
    ∀ z ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)),
      ∃ n, ∃ g ∈ J ^ n, z = g / j ^ n := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · exact ⟨0, x, by rw [pow_zero]; exact mem_one_submodule_of_mem hx, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | algebraMap r => exact ⟨0, algebraMap vk.integer K r, by rw [pow_zero]; exact mem_one_submodule_of_mem (O.algebraMap_mem r), by simp⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * j ^ m + g' * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj m)
    · rw [add_comm, pow_add]; exact Submodule.mul_mem_mul hg' (Submodule.pow_mem_pow _ hj n)
    · field_simp; ring
  | mul x y _ _ a b =>
    obtain ⟨n, g, hg, rfl⟩ := a
    obtain ⟨m, g', hg', rfl⟩ := b
    refine ⟨n + m, g * g', ?_, ?_⟩
    · rw [pow_add]; exact Submodule.mul_mem_mul hg hg'
    · rw [pow_add, div_mul_div_comm]

theorem div_pow_mem_adjoin_of_mem_pow {O : Subalgebra vk.integer K} {J : Submodule O K} {j : K} :
    ∀ n, ∀ g ∈ J ^ n, g / j ^ n ∈ Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / j) '' (J : Set K)) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    simp only [pow_zero, div_one] at hg ⊢
    exact Algebra.subset_adjoin (Or.inl (mem_of_mem_one_submodule hg))
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun m hm f hf => ?_) (fun x y a b => ?_)
    · have e : m * f / j ^ (n + 1) = m / j ^ n * (f / j) := by rw [pow_succ, div_mul_div_comm]
      rw [e]; exact Subalgebra.mul_mem _ (ih m hm) (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    · rw [add_div]; exact add_mem a b

theorem le_of_mem_spec {S ξ' : Subalgebra vk.integer K} (h : ξ' ∈ spec S) : S ≤ ξ' := by
  obtain ⟨p, _, rfl⟩ := h; intro x hx; exact Algebra.subset_adjoin (Or.inl hx)

theorem mem_span_singleton_iff {R : Subalgebra vk.integer K} {p x : K} :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {p} ↔ ∃ a ∈ R, x = a * p := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem exists_pow_mem_span_of_forall_isUnitIn (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hO : GlobalPrincipalization.IsAffineChart O) {φ : K} (hφ : φ ∈ O)
    (hφ0 : φ ≠ 0) {S : Set K} (h : ∀ R ∈ spec O, IsUnitIn R φ → ∃ b ∈ S, IsUnitIn R b) :
    ∃ n : ℕ, φ ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O S := by
  have hsp := (hB.away_chart hO hφ hφ0).2
  have h1 : (1 : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (away O φ) S := by
    rw [hB.span_local]
    intro R hR
    rw [hsp] at hR
    obtain ⟨b, hbS, hb⟩ := h R hR.1 hR.2
    have e : (1 : K) = b⁻¹ * b := by rw [inv_mul_cancel₀ hb.2.1]
    rw [e]
    exact (Submodule.span R S).smul_mem (⟨b⁻¹, hb.2.2⟩ : R) (Submodule.subset_span hbS)
  obtain ⟨n, hn⟩ := (hB.span_away hφ hφ0).1 h1
  exact ⟨n, by simpa using hn⟩

theorem le_of_forall_not_isUnitIn (hB : SpecLocalizationProperties vk) {O R ξ : Subalgebra vk.integer K} (hR : R ∈ spec O) (hOξ : O ≤ ξ)
    (h : ∀ i ∈ O, ¬ IsUnitIn ξ i → ¬ IsUnitIn R i) : R ≤ ξ := by
  obtain ⟨p, _, hp, hRe, _⟩ := hB.atPrime (le_of_mem_spec hR) hR
  rw [hRe]; unfold localizationAt
  refine Algebra.adjoin_le (Set.union_subset (fun x hx => hOξ hx) ?_)
  rintro x ⟨b, hb, rfl⟩
  have hU : IsUnitIn R b := by by_contra hc; exact hb ((hp b).2 hc)
  by_contra hc
  exact h b b.2 (fun hU' => hc hU'.2.2) hU
end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
