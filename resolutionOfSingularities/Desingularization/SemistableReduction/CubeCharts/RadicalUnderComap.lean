import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
import Desingularization.SemistableReduction.CubeCharts.IntegralClosureIdealProducts
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff (z : Subalgebra k K) (M y : K) : y ∈ Desingularization.LogRegularModels.spanIn z {M} ↔ ∃ a ∈ z, y = a * M := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem pow_mem_spanIn_singleton_iff (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) (n : ℕ) :
    x ^ n ∈ Desingularization.LogRegularModels.spanIn z {M} ↔ (⟨x, hx⟩ : z) ^ n ∈ Ideal.span {(⟨M, hM⟩ : z)} := by
  rw [mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [h])⟩
  · rintro ⟨a, h⟩
    exact ⟨a, a.2, by simpa using (congrArg Subtype.val h).symm⟩

theorem mem_radical_singleton_iff (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) :
    x ∈ Desingularization.LogRegularModels.radical z {M} ↔ (⟨x, hx⟩ : z) ∈ (Ideal.span {(⟨M, hM⟩ : z)}).radical := by
  unfold Desingularization.LogRegularModels.radical
  constructor
  · rintro ⟨_, n, hn⟩
    exact ⟨n, (pow_mem_spanIn_singleton_iff z hM hx n).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hx, n, (pow_mem_spanIn_singleton_iff z hM hx n).2 hn⟩

theorem add_mem_radical (z : Subalgebra k K) {M x y : K} (hM : M ∈ z) (hx : x ∈ Desingularization.LogRegularModels.radical z {M}) (hy : y ∈ Desingularization.LogRegularModels.radical z {M}) :
    x + y ∈ Desingularization.LogRegularModels.radical z {M} := by
  have h1 := (mem_radical_singleton_iff z hM hx.1).1 hx
  have h2 := (mem_radical_singleton_iff z hM hy.1).1 hy
  exact (mem_radical_singleton_iff z hM (z.add_mem hx.1 hy.1)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_radical (z : Subalgebra k K) {M r x : K} (hM : M ∈ z) (hr : r ∈ z) (hx : x ∈ Desingularization.LogRegularModels.radical z {M}) :
    r * x ∈ Desingularization.LogRegularModels.radical z {M} := by
  have h1 := (mem_radical_singleton_iff z hM hx.1).1 hx
  exact (mem_radical_singleton_iff z hM (z.mul_mem hr hx.1)).2 (Ideal.mul_mem_left _ (⟨r, hr⟩ : z) h1)

theorem spanIn_subset_radical (R z : Subalgebra k K) (hRz : R ≤ z) {M : K} (hM : M ∈ z) (S : Set K)
    (hS : S ⊆ Desingularization.LogRegularModels.radical z {M}) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical z {M} := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero =>
    exact ⟨z.zero_mem, 1, by
      rw [pow_one]
      exact (mem_spanIn_singleton_iff z M 0).2 ⟨0, z.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy => exact add_mem_radical z hM hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact mul_mem_radical z hM (hRz a.2) hx

theorem radical_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m : K} : Desingularization.LogRegularModels.radical R {m} ⊆ Desingularization.LogRegularModels.radical R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨a, ha, h⟩ := (mem_spanIn_singleton_iff R m _).1 hn
  exact ⟨hle hf, n, (mem_spanIn_singleton_iff R' m _).2 ⟨a, hle ha, h⟩⟩

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_spanIn {R O : Subalgebra k K} (h : R ≤ O) (S : Set K) :
    Desingularization.LogRegularModels.spanIn O (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn O S :=
  congrArg (fun s : Submodule O K => (s : Set K)) (span_spanIn_eq_span h S)

theorem pullback_congr {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (S : Subalgebra k K) :
    Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.pullback W J' S := by
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnit_comap (i : K →ₐ[k] K') (z : Subalgebra k K') {x : K} (h : Desingularization.LogRegularModels.IsUnitIn z (i x)) : Desingularization.LogRegularModels.IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]
  exact h3

theorem isLocalRing_comap (i : K →ₐ[k] K') (z : Subalgebra k K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnit_comap i z h)
  · right
    apply isUnit_comap i z
    simpa using h

theorem isUnit_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) {f : K} (hf : f ∈ R) :
    Desingularization.LogRegularModels.IsUnitIn (R.map i) (i f) ↔ Desingularization.LogRegularModels.IsUnitIn R f := by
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

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (h : Desingularization.LogRegularModels.Dominates z (R.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := ⟨⟨x, hxR, rfl⟩, fun hu => hnu ((isUnit_map_iff i R hxR).1 hu)⟩
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at this)⟩

theorem dominates_map (i : K →ₐ[k] K') {y R : Subalgebra k K} (h : Desingularization.LogRegularModels.Dominates y R) : Desingularization.LogRegularModels.Dominates (y.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  have hfn : f ∈ Desingularization.LogRegularModels.nonUnits R := ⟨hf, fun hu => hnu ((isUnit_map_iff i R hf).2 hu)⟩
  obtain ⟨hfy, hnuy⟩ := h.2 hfn
  exact ⟨⟨f, hfy, rfl⟩, fun hu => hnuy ((isUnit_map_iff i y hfy).1 hu)⟩

theorem dominates_map_comap (i : K →ₐ[k] K') (z : Subalgebra k K') : Desingularization.LogRegularModels.Dominates z ((z.comap i).map i) := by
  refine ⟨fun x hx => by
    obtain ⟨f, hf, rfl⟩ := hx
    exact hf, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨hf, fun hu => hnu ((isUnit_map_iff i _ hf).2 (isUnit_comap i z hu))⟩

theorem map_mem_radical_map (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (hle : R.map i ≤ z) {n f : K}
    (hf : f ∈ Desingularization.LogRegularModels.radical R {n}) : i f ∈ Desingularization.LogRegularModels.radical z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_spanIn_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_spanIn_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {y : Subalgebra k K} {y' : Subalgebra k K'} (hle : y.map i ≤ y')
    (T : Set K) : Desingularization.LogRegularModels.spanIn y' (i '' Desingularization.LogRegularModels.spanIn y T) = Desingularization.LogRegularModels.spanIn y' (i '' T) := by
  unfold Desingularization.LogRegularModels.spanIn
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
end Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
