import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h₁ : Dominates a b) (h₂ : Dominates b c) : Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isUnitIn_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) {f : K} (hf : IsUnitIn R f) : IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem center_of_dominates {w : SeminormPoint vk K} {x R : Subalgebra vk.integer K} (hw : w.HasCenter x) (hd : Dominates x R) : w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro hx hR
    exact hx (isUnitIn_of_le hd.1 hR)
  · intro hR
    exact (hd.2 ⟨hf, hR⟩).2

theorem subset_spanIn (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S := Submodule.subset_span

theorem spanIn_subset_spanIn {R R' : Subalgebra vk.integer K} {S S' : Set K} (h : R ≤ R') (hS : S ⊆ span R' S') :
    span R S ⊆ span R' S' := by
  intro f hf
  unfold span at hf hS ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_idem (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S := by
  unfold span
  rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra vk.integer K} {f g : K} : f ∈ span R {g} ↔ ∃ a ∈ R, f = a * g := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset_of_subset {R : Subalgebra vk.integer K} {S : Set K} (h : S ⊆ R) : span R S ⊆ R := by
  intro f hf
  unfold span at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    show (a : K) * x ∈ R
    exact mul_mem a.2 hx

theorem mem_of_mem_spanIn_singleton {R : Subalgebra vk.integer K} {f g : K} (hg : g ∈ R) (hf : f ∈ span R {g}) : f ∈ R :=
  spanIn_subset_of_subset (by simpa using hg) hf

theorem subset_rad_of_eq_spanIn_singleton {R : Subalgebra vk.integer K} {πR : Set K} {p m : K} (hπ : πR = span R {p}) (hp : p ∈ radical R {m}) :
    πR ⊆ radical R {m} := by
  intro f hf
  rw [hπ, mem_spanIn_singleton] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨hpR, n, hn⟩ := hp
  refine ⟨mul_mem ha hpR, n, ?_⟩
  rw [mem_spanIn_singleton] at hn ⊢
  obtain ⟨b, hb, hb'⟩ := hn
  exact ⟨a ^ n * b, mul_mem (pow_mem ha n) hb, by rw [mul_pow, hb']; ring⟩

theorem self_mem_rad {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ R) : m ∈ radical R {m} :=
  ⟨hm, 1, by rw [pow_one]; exact subset_spanIn R {m} rfl⟩

theorem rad_mono {R R' : Subalgebra vk.integer K} (h : R ≤ R') {f m : K} (hf : f ∈ radical R {m}) : f ∈ radical R' {m} :=
  ⟨h hf.1, hf.2.choose, spanIn_subset_spanIn h (subset_spanIn R' {m}) hf.2.choose_spec⟩

theorem mem_rad_mul {R : Subalgebra vk.integer K} {p m m' : K} (h : p ∈ radical R {m}) (h' : p ∈ radical R {m'}) :
    p ∈ radical R {m * m'} := by
  obtain ⟨hp, n, hn⟩ := h
  obtain ⟨_, n', hn'⟩ := h'
  refine ⟨hp, n + n', ?_⟩
  rw [mem_spanIn_singleton] at hn hn' ⊢
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := hn'
  exact ⟨a * b, mul_mem ha hb, by rw [pow_add, ha', hb']; ring⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
