import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.IntegralClosureSpanMul
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff (z : Subalgebra k K) (M y : K) : y ∈ spanIn z {M} ↔ ∃ a ∈ z, y = a * M := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem pow_mem_spanIn_singleton_iff (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) (n : ℕ) :
    x ^ n ∈ spanIn z {M} ↔ (⟨x, hx⟩ : z) ^ n ∈ Ideal.span {(⟨M, hM⟩ : z)} := by
  rw [mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [h])⟩
  · rintro ⟨a, h⟩
    exact ⟨a, a.2, by simpa using (congrArg Subtype.val h).symm⟩

theorem mem_radical_iff_mem_ideal_radical (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) :
    x ∈ radicalIn z {M} ↔ (⟨x, hx⟩ : z) ∈ (Ideal.span {(⟨M, hM⟩ : z)}).radical := by
  unfold radicalIn
  constructor
  · rintro ⟨_, n, hn⟩
    exact ⟨n, (pow_mem_spanIn_singleton_iff z hM hx n).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hx, n, (pow_mem_spanIn_singleton_iff z hM hx n).2 hn⟩

theorem add_mem_radical (z : Subalgebra k K) {M x y : K} (hM : M ∈ z) (hx : x ∈ radicalIn z {M}) (hy : y ∈ radicalIn z {M}) :
    x + y ∈ radicalIn z {M} := by
  have h1 := (mem_radical_iff_mem_ideal_radical z hM hx.1).1 hx
  have h2 := (mem_radical_iff_mem_ideal_radical z hM hy.1).1 hy
  exact (mem_radical_iff_mem_ideal_radical z hM (z.add_mem hx.1 hy.1)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_radical (z : Subalgebra k K) {M r x : K} (hM : M ∈ z) (hr : r ∈ z) (hx : x ∈ radicalIn z {M}) :
    r * x ∈ radicalIn z {M} := by
  have h1 := (mem_radical_iff_mem_ideal_radical z hM hx.1).1 hx
  exact (mem_radical_iff_mem_ideal_radical z hM (z.mul_mem hr hx.1)).2 (Ideal.mul_mem_left _ (⟨r, hr⟩ : z) h1)

theorem spanIn_subset_radical (R z : Subalgebra k K) (hRz : R ≤ z) {M : K} (hM : M ∈ z) (S : Set K)
    (hS : S ⊆ radicalIn z {M}) : spanIn R S ⊆ radicalIn z {M} := by
  intro x hx
  unfold spanIn at hx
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

theorem radical_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m : K} : radicalIn R {m} ⊆ radicalIn R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨a, ha, h⟩ := (mem_spanIn_singleton_iff R m _).1 hn
  exact ⟨hle hf, n, (mem_spanIn_singleton_iff R' m _).2 ⟨a, hle ha, h⟩⟩

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_spanIn {R O : Subalgebra k K} (h : R ≤ O) (S : Set K) :
    spanIn O (spanIn R S) = spanIn O S :=
  congrArg (fun s : Submodule O K => (s : Set K)) (span_spanIn_eq_span h S)

theorem pullback_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (S : Subalgebra k K) :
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
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap (i : K →ₐ[k] K') (z : Subalgebra k K') {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]
  exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') (z : Subalgebra k K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap i z h)
  · right
    apply isUnitIn_comap i z
    simpa using h

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) {f : K} (hf : f ∈ R) :
    IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  constructor
  · rintro ⟨_, h2, h3⟩
    obtain ⟨g, hg, hgf⟩ := h3
    have hf0 : f ≠ 0 := fun h0 => h2 (by simp [h0])
    have hg' : g = f⁻¹ := by
      apply i.toRingHom.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
      exact hgf
    exact ⟨hf, hf0, hg' ▸ hg⟩
  · rintro ⟨_, h0, hinv⟩
    exact ⟨⟨f, hf, rfl⟩, (map_ne_zero i).2 h0, ⟨f⁻¹, hinv, map_inv₀ i f⟩⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hxR, rfl⟩, fun hu => hnu ((isUnitIn_map_iff i R hxR).1 hu)⟩
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have h3 : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at h3)⟩

theorem dominates_map (i : K →ₐ[k] K') {y R : Subalgebra k K} (h : Dominates y R) : Dominates (y.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  have hfn : f ∈ nonUnitsIn R := ⟨hf, fun hu => hnu ((isUnitIn_map_iff i R hf).2 hu)⟩
  obtain ⟨hfy, hnuy⟩ := h.2 hfn
  exact ⟨⟨f, hfy, rfl⟩, fun hu => hnuy ((isUnitIn_map_iff i y hfy).1 hu)⟩

theorem dominates_map_comap (i : K →ₐ[k] K') (z : Subalgebra k K') : Dominates z ((z.comap i).map i) := by
  refine ⟨fun x hx => by obtain ⟨f, hf, rfl⟩ := hx; exact hf, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨hf, fun hu => hnu ((isUnitIn_map_iff i _ hf).2 (isUnitIn_comap i z hu))⟩

theorem map_mem_radical (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (hle : R.map i ≤ z) {n f : K}
    (hf : f ∈ radicalIn R {n}) : i f ∈ radicalIn z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_spanIn_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_spanIn_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {y : Subalgebra k K} {y' : Subalgebra k K'} (hle : y.map i ≤ y')
    (T : Set K) : spanIn y' (i '' spanIn y T) = spanIn y' (i '' T) := by
  unfold spanIn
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
      have he : i (r • a) = (⟨i r, hm⟩ : y') • i a := map_mul i (r : K) a
      rw [he]
      exact Submodule.smul_mem _ _ ha
  · apply Submodule.span_mono
    exact Set.image_mono Submodule.subset_span
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
