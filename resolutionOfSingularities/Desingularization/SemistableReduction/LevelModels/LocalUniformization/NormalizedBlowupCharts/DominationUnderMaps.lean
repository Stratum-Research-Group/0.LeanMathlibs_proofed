import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.IntegralClosureIdealProduct
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubePullbackMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_span_singleton_iff (z : Subalgebra vk.integer K) (M y : K) : y ∈ span z {M} ↔ ∃ a ∈ z, y = a * M := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem pow_mem_span_singleton_iff (z : Subalgebra vk.integer K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) (n : ℕ) :
    x ^ n ∈ span z {M} ↔ (⟨x, hx⟩ : z) ^ n ∈ Ideal.span {(⟨M, hM⟩ : z)} := by
  rw [mem_span_singleton_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [h])⟩
  · rintro ⟨a, h⟩
    exact ⟨a, a.2, by simpa using (congrArg Subtype.val h).symm⟩

theorem mem_radical_singleton_iff (z : Subalgebra vk.integer K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) :
    x ∈ radical z {M} ↔ (⟨x, hx⟩ : z) ∈ (Ideal.span {(⟨M, hM⟩ : z)}).radical := by
  unfold radical
  constructor
  · rintro ⟨_, n, hn⟩
    exact ⟨n, (pow_mem_span_singleton_iff z hM hx n).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hx, n, (pow_mem_span_singleton_iff z hM hx n).2 hn⟩

theorem add_mem_radical_singleton (z : Subalgebra vk.integer K) {M x y : K} (hM : M ∈ z) (hx : x ∈ radical z {M}) (hy : y ∈ radical z {M}) :
    x + y ∈ radical z {M} := by
  have h1 := (mem_radical_singleton_iff z hM hx.1).1 hx
  have h2 := (mem_radical_singleton_iff z hM hy.1).1 hy
  exact (mem_radical_singleton_iff z hM (z.add_mem hx.1 hy.1)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_radical_singleton (z : Subalgebra vk.integer K) {M r x : K} (hM : M ∈ z) (hr : r ∈ z) (hx : x ∈ radical z {M}) :
    r * x ∈ radical z {M} := by
  have h1 := (mem_radical_singleton_iff z hM hx.1).1 hx
  exact (mem_radical_singleton_iff z hM (z.mul_mem hr hx.1)).2 (Ideal.mul_mem_left _ (⟨r, hr⟩ : z) h1)

theorem span_subset_radical_singleton (R z : Subalgebra vk.integer K) (hRz : R ≤ z) {M : K} (hM : M ∈ z) (S : Set K)
    (hS : S ⊆ radical z {M}) : span R S ⊆ radical z {M} := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero =>
    exact ⟨z.zero_mem, 1, by
      rw [pow_one]
      exact (mem_span_singleton_iff z M 0).2 ⟨0, z.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy => exact add_mem_radical_singleton z hM hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact mul_mem_radical_singleton z hM (hRz a.2) hx

theorem radical_singleton_subset_of_le {R R' : Subalgebra vk.integer K} (hle : R ≤ R') {m : K} : radical R {m} ⊆ radical R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨a, ha, h⟩ := (mem_span_singleton_iff R m _).1 hn
  exact ⟨hle hf, n, (mem_span_singleton_iff R' m _).2 ⟨a, hle ha, h⟩⟩

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem span_span_of_le {R O : Subalgebra vk.integer K} (h : R ≤ O) (S : Set K) :
    span O (span R S) = span O S :=
  congrArg (fun s : Submodule O K => (s : Set K)) (submoduleSpan_span_of_le h S)

theorem pullback_congr {W : ModelSpace vk K} {J J' : IdealSheaf vk K} (h : ∀ R ∈ W, J R = J' R) (S : Subalgebra vk.integer K) :
    pullback W J S = pullback W J' S := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_of_isUnitIn_apply (i : K →ₐ[k] K') (z : Subalgebra vk.integer K') {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap (i.restrictScalars vk.integer)) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]
  exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') (z : Subalgebra vk.integer K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap_of_isUnitIn_apply i z h)
  · right
    apply isUnitIn_comap_of_isUnitIn_apply i z
    simpa using h

theorem isUnitIn_map_apply_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) {f : K} (hf : f ∈ R) :
    IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  constructor
  · rintro ⟨_, h2, h3⟩
    obtain ⟨g, hg, hgf⟩ := h3
    have hf0 : f ≠ 0 := fun h0 => h2 (by simp [h0])
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
      exact hgf
    exact ⟨hf, hf0, this ▸ hg⟩
  · rintro ⟨_, h0, hinv⟩
    exact ⟨⟨f, hf, rfl⟩, (map_ne_zero i).2 h0, ⟨f⁻¹, hinv, map_inv₀ i f⟩⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (h : Dominates z (R.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) :=
    ⟨⟨x, hxR, rfl⟩, fun hu => hnu ((isUnitIn_map_apply_iff i R hxR).1 hu)⟩
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at this)⟩

theorem dominates_map (i : K →ₐ[k] K') {y R : Subalgebra vk.integer K} (h : Dominates y R) : Dominates (y.map (i.restrictScalars vk.integer)) (R.map (i.restrictScalars vk.integer)) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  have hfn : f ∈ nonunitsIn R := ⟨hf, fun hu => hnu ((isUnitIn_map_apply_iff i R hf).2 hu)⟩
  obtain ⟨hfy, hnuy⟩ := h.2 hfn
  exact ⟨⟨f, hfy, rfl⟩, fun hu => hnuy ((isUnitIn_map_apply_iff i y hfy).1 hu)⟩

theorem dominates_map_comap (i : K →ₐ[k] K') (z : Subalgebra vk.integer K') : Dominates z ((z.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer)) := by
  refine ⟨fun x hx => by
    obtain ⟨f, hf, rfl⟩ := hx
    exact hf, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨hf, fun hu => hnu ((isUnitIn_map_apply_iff i _ hf).2 (isUnitIn_comap_of_isUnitIn_apply i z hu))⟩

theorem apply_mem_radical_singleton_of_map_le (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (hle : R.map (i.restrictScalars vk.integer) ≤ z) {n f : K}
    (hf : f ∈ radical R {n}) : i f ∈ radical z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_span_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_span_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem span_image_span_of_map_le (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {y' : Subalgebra vk.integer K'} (hle : y.map (i.restrictScalars vk.integer) ≤ y')
    (T : Set K) : span y' (i '' span y T) = span y' (i '' T) := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hm : i r ∈ y' := hle (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
      have : i (r • a) = (⟨i r, hm⟩ : y') • i a := map_mul i (r : K) a
      rw [this]
      exact Submodule.smul_mem _ _ ha
  · apply Submodule.span_mono
    exact Set.image_mono Submodule.subset_span
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubePullbackMonomials
