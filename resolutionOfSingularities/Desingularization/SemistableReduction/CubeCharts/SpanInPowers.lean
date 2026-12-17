import Desingularization.SemistableReduction.CubeCharts.MonomialCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates S R) {f : K} (hf : f ∈ R) (hu : Desingularization.LogRegularModels.IsUnitIn S f) : Desingularization.LogRegularModels.IsUnitIn R f := by
  by_contra hn
  exact (h.2 ⟨hf, hn⟩).2 hu

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hS : w.HasCenter S) (h : Desingularization.LogRegularModels.Dominates S R) : w.HasCenter R := by
  refine ⟨h.1.trans hS.1, fun f hf => ⟨(hS.2 f (h.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (h.1 hf)).2]
  constructor
  · intro hn hu; exact hn (hu.1 |> fun _ => ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩)
  · intro hn hu; exact hn (isUnitIn_of_dominates h hf hu)

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    Desingularization.LogRegularModels.IsUnitIn (S.comap i) f ↔ Desingularization.LogRegularModels.IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero i).2 h2, by simpa [map_inv₀] using h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]; exact h3

theorem hasCenter_comap_of_isRestriction (i : K →ₐ[k] K') {w' : Desingularization.LogRegularModels.SeminormPoint k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} (hr : IsRestriction i w' w) {S : Subalgebra k K'}
    (hS : w'.HasCenter S) : w.HasCenter (S.comap i) := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [hr.1]; exact hS.1 hf
  · rw [hr.2 f, isUnitIn_comap_iff]
    exact hS.2 (i f) hf

theorem dominates_of_hasCenter_of_le {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hR : w.HasCenter R) (hS : w.HasCenter S) (hle : R ≤ S) :
    Desingularization.LogRegularModels.Dominates S R := by
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => ?_⟩⟩
  have h1 := ((hR.2 f hf.1).2).2 hf.2
  exact ((hS.2 f (hle hf.1)).2.1 h1) hu

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S T := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := rfl
    rw [this]; exact Submodule.smul_mem _ _ hy
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {S : Subalgebra k K'} (h : ∀ x ∈ R, i x ∈ S)
    (T : Set K) : Desingularization.LogRegularModels.spanIn S (i '' Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.spanIn S (i '' T) := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun x _ => i x ∈ Submodule.span S (i '' T))
      (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) (fun a y _ hy => ?_) hx
    have : i (a • y) = (⟨i a, h a a.2⟩ : S) • i y := by
      show i ((a : K) * y) = i a * i y; rw [map_mul]
    rw [this]; exact Submodule.smul_mem _ _ hy
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe]
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem spanIn_mul_spanIn_singleton (S : Subalgebra k K) (x y : K) :
    Desingularization.LogRegularModels.spanIn S {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn S {x}, ∃ b ∈ Desingularization.LogRegularModels.spanIn S {y}, f = a * b} = Desingularization.LogRegularModels.spanIn S {x * y} := by
  apply le_antisymm
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton_iff.1 hb
    have : r * x * (r' * y) = r * r' * (x * y) := by ring
    rw [this]
    exact mem_spanIn_singleton_iff.2 ⟨r * r', S.mul_mem hr hr', rfl⟩
  · unfold Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨x, mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, y,
      mem_spanIn_singleton_iff.2 ⟨1, S.one_mem, by simp⟩, rfl⟩

theorem spanIn_singleton_pow (S : Subalgebra k K) (x : K) (n : ℕ) :
    ((Submodule.span S (Desingularization.LogRegularModels.spanIn S {x}) ^ n : Submodule S K) : Set K) = Desingularization.LogRegularModels.spanIn S {x ^ n} := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_span]
  congr 1
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

theorem seminormPoint_apply_pow (w : Desingularization.LogRegularModels.SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
