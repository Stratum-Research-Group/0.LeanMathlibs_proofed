import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeCodimension
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff (z : Subalgebra k K) (M y : K) : y ∈ Desingularization.LogRegularModels.spanIn z {M} ↔ ∃ a ∈ z, y = a * M := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

theorem pow_mem_spanIn_singleton_iff (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) (n : ℕ) :
    x ^ n ∈ Desingularization.LogRegularModels.spanIn z {M} ↔ (⟨x, hx⟩ : z) ^ n ∈ Ideal.span {(⟨M, hM⟩ : z)} := by
  rw [mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, Subtype.ext (by simp [h])⟩
  · rintro ⟨a, h⟩; exact ⟨a, a.2, by simpa using (congrArg Subtype.val h).symm⟩

theorem mem_rad_singleton_iff_mem_radical (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) :
    x ∈ Desingularization.LogRegularModels.radical z {M} ↔ (⟨x, hx⟩ : z) ∈ (Ideal.span {(⟨M, hM⟩ : z)}).radical := by
  unfold Desingularization.LogRegularModels.radical
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n, (pow_mem_spanIn_singleton_iff z hM hx n).1 hn⟩
  · rintro ⟨n, hn⟩; exact ⟨hx, n, (pow_mem_spanIn_singleton_iff z hM hx n).2 hn⟩

theorem add_mem_rad (z : Subalgebra k K) {M x y : K} (hM : M ∈ z) (hx : x ∈ Desingularization.LogRegularModels.radical z {M}) (hy : y ∈ Desingularization.LogRegularModels.radical z {M}) :
    x + y ∈ Desingularization.LogRegularModels.radical z {M} := by
  have h1 := (mem_rad_singleton_iff_mem_radical z hM hx.1).1 hx
  have h2 := (mem_rad_singleton_iff_mem_radical z hM hy.1).1 hy
  exact (mem_rad_singleton_iff_mem_radical z hM (z.add_mem hx.1 hy.1)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_rad (z : Subalgebra k K) {M r x : K} (hM : M ∈ z) (hr : r ∈ z) (hx : x ∈ Desingularization.LogRegularModels.radical z {M}) :
    r * x ∈ Desingularization.LogRegularModels.radical z {M} := by
  have h1 := (mem_rad_singleton_iff_mem_radical z hM hx.1).1 hx
  exact (mem_rad_singleton_iff_mem_radical z hM (z.mul_mem hr hx.1)).2 (Ideal.mul_mem_left _ (⟨r, hr⟩ : z) h1)

theorem spanIn_subset_rad_of_le (R z : Subalgebra k K) (hRz : R ≤ z) {M : K} (hM : M ∈ z) (S : Set K)
    (hS : S ⊆ Desingularization.LogRegularModels.radical z {M}) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical z {M} := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact ⟨z.zero_mem, 1, by rw [pow_one]; exact (mem_spanIn_singleton_iff z M 0).2 ⟨0, z.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy => exact add_mem_rad z hM hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact mul_mem_rad z hM (hRz a.2) hx

theorem spanIn_subset_of_le (R z : Subalgebra k K) (hRz : R ≤ z) (S : Set K) (hS : S ⊆ z) : Desingularization.LogRegularModels.spanIn R S ⊆ z := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact z.zero_mem
  | add x y _ _ hx hy => exact z.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact z.mul_mem (hRz a.2) hx

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates a b) (h2 : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra k K) : Desingularization.LogRegularModels.Dominates a a := ⟨le_rfl, subset_rfl⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap (i : K →ₐ[k] K') (z : Subalgebra k K') {x : K} (h : Desingularization.LogRegularModels.IsUnitIn z (i x)) : Desingularization.LogRegularModels.IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]; exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') (z : Subalgebra k K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap i z h)
  · right
    apply isUnitIn_comap i z
    simpa using h

theorem dominates_comap (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (h : Desingularization.LogRegularModels.Dominates z (R.map i)) :
    Desingularization.LogRegularModels.Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ Desingularization.LogRegularModels.nonUnits (R.map i) := by
    refine ⟨⟨x, hxR, rfl⟩, ?_⟩
    rintro ⟨_, h2, h3⟩
    obtain ⟨y, hy, hyx⟩ := h3
    apply hnu
    have hx0 : x ≠ 0 := fun h0 => h2 (by simp [h0])
    refine ⟨hxR, hx0, ?_⟩
    have : y = x⁻¹ := by
      apply i.toRingHom.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
      exact hyx
    rw [← this]; exact hy
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at this)⟩

theorem map_mem_rad (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (hle : R.map i ≤ z) {n f : K}
    (hf : f ∈ Desingularization.LogRegularModels.radical R {n}) : i f ∈ Desingularization.LogRegularModels.radical z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_spanIn_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_spanIn_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem mem_mono_pull_of_forall_mem_rad (i : K →ₐ[k] K') (XA : Desingularization.LogRegularModels.Model k K) (πA : Desingularization.LogRegularModels.IdealSheaf k K) (XB : Desingularization.LogRegularModels.Model k K') (πB : Desingularization.LogRegularModels.IdealSheaf k K')
    (hπ : ∀ R' ∈ XB, πB R' = pullAlong i XA πA R') (z : Subalgebra k K') {M : K'} (hM : M ∈ z) (hM0 : M ≠ 0)
    (H : ∀ R ∈ XA, Desingularization.LogRegularModels.Dominates z (R.map i) → ∀ f ∈ πA R, i f ∈ Desingularization.LogRegularModels.radical z {M}) : M ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback XB πB) z := by
  refine ⟨hM, hM0, ?_⟩
  apply spanIn_subset_rad_of_le z z le_rfl hM
  rintro g ⟨R', hR', hdom, hg⟩
  rw [hπ R' hR'] at hg
  apply spanIn_subset_rad_of_le R' z hdom.1 hM _ _ hg
  rintro _ ⟨R, hR, hd, f, hf, rfl⟩
  exact H R hR (dominates_trans hdom hd) f hf
end
end Desingularization.SemistableReduction.BallFamilies.CubeCodimension
