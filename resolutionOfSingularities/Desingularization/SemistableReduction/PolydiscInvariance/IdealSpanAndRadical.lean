import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates a b) (h₂ : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R f) : Desingularization.LogRegularModels.IsUnitIn S f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {x R : Subalgebra k K} (hw : w.HasCenter x) (hd : Desingularization.LogRegularModels.Dominates x R) : w.HasCenter R := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro hx hR
    exact hx (isUnitIn_of_le hd.1 hR)
  · intro hR
    exact (hd.2 ⟨hf, hR⟩).2

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S := Submodule.subset_span

theorem spanIn_subset_spanIn {R R' : Subalgebra k K} {S S' : Set K} (h : R ≤ R') (hS : S ⊆ Desingularization.LogRegularModels.spanIn R' S') :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R' S' := by
  intro f hf
  unfold Desingularization.LogRegularModels.spanIn at hf hS ⊢
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨a, h a.2⟩ : R') • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : f ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ a ∈ R, f = a * g := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro f hf
  unfold Desingularization.LogRegularModels.spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    show (a : K) * x ∈ R
    exact mul_mem a.2 hx

theorem mem_of_mem_spanIn_singleton {R : Subalgebra k K} {f g : K} (hg : g ∈ R) (hf : f ∈ Desingularization.LogRegularModels.spanIn R {g}) : f ∈ R :=
  spanIn_subset_of_subset (by simpa using hg) hf

theorem subset_radical_of_eq_spanIn_singleton {R : Subalgebra k K} {πR : Set K} {p m : K} (hπ : πR = Desingularization.LogRegularModels.spanIn R {p}) (hp : p ∈ Desingularization.LogRegularModels.radical R {m}) :
    πR ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro f hf
  rw [hπ, mem_spanIn_singleton] at hf
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨hpR, n, hn⟩ := hp
  refine ⟨mul_mem ha hpR, n, ?_⟩
  rw [mem_spanIn_singleton] at hn ⊢
  obtain ⟨b, hb, hb'⟩ := hn
  exact ⟨a ^ n * b, mul_mem (pow_mem ha n) hb, by rw [mul_pow, hb']; ring⟩

theorem self_mem_radical_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) : m ∈ Desingularization.LogRegularModels.radical R {m} :=
  ⟨hm, 1, by rw [pow_one]; exact subset_spanIn R {m} rfl⟩

theorem mem_radical_of_le {R R' : Subalgebra k K} (h : R ≤ R') {f m : K} (hf : f ∈ Desingularization.LogRegularModels.radical R {m}) : f ∈ Desingularization.LogRegularModels.radical R' {m} :=
  ⟨h hf.1, hf.2.choose, spanIn_subset_spanIn h (subset_spanIn R' {m}) hf.2.choose_spec⟩

theorem mem_radical_singleton_mul {R : Subalgebra k K} {p m m' : K} (h : p ∈ Desingularization.LogRegularModels.radical R {m}) (h' : p ∈ Desingularization.LogRegularModels.radical R {m'}) :
    p ∈ Desingularization.LogRegularModels.radical R {m * m'} := by
  obtain ⟨hp, n, hn⟩ := h
  obtain ⟨_, n', hn'⟩ := h'
  refine ⟨hp, n + n', ?_⟩
  rw [mem_spanIn_singleton] at hn hn' ⊢
  obtain ⟨a, ha, ha'⟩ := hn
  obtain ⟨b, hb, hb'⟩ := hn'
  exact ⟨a * b, mul_mem ha hb, by rw [pow_add, ha', hb']; ring⟩

end Desingularization.SemistableReduction.CubeTranslations.ConstantNormIffBallInUnitBall
