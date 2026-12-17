import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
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

theorem span_subset_of_subset (R z : Subalgebra vk.integer K) (hRz : R ≤ z) (S : Set K) (hS : S ⊆ z) : span R S ⊆ z := by
  intro x hx
  unfold span at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact z.zero_mem
  | add x y _ _ hx hy => exact z.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact z.mul_mem (hRz a.2) hx

theorem dominates_trans {a b c : Subalgebra vk.integer K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem dominates_refl (a : Subalgebra vk.integer K) : Dominates a a := ⟨le_rfl, subset_rfl⟩
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap (i : K →ₐ[k] K') (z : Subalgebra vk.integer K') {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap (i.restrictScalars vk.integer)) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]
  exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') (z : Subalgebra vk.integer K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap (i.restrictScalars vk.integer)) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap i z h)
  · right
    apply isUnitIn_comap i z
    simpa using h

theorem dominates_comap (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (h : Dominates z (R.map (i.restrictScalars vk.integer))) :
    Dominates (z.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := by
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
    rw [← this]
    exact hy
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at this)⟩

theorem map_mem_radical_singleton (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (hle : R.map (i.restrictScalars vk.integer) ≤ z) {n f : K}
    (hf : f ∈ radical R {n}) : i f ∈ radical z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_span_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_span_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem mem_monomials_pullback_of_pullbackIdeal (i : K →ₐ[k] K') (XA : ModelSpace vk K) (πA : IdealSheaf vk K) (XB : ModelSpace vk K') (πB : IdealSheaf vk K')
    (hπ : ∀ R' ∈ XB, πB R' = pullbackIdeal i XA πA R') (z : Subalgebra vk.integer K') {M : K'} (hM : M ∈ z) (hM0 : M ≠ 0)
    (H : ∀ R ∈ XA, Dominates z (R.map (i.restrictScalars vk.integer)) → ∀ f ∈ πA R, i f ∈ radical z {M}) : M ∈ monomials (pullback XB πB) z := by
  refine ⟨hM, hM0, ?_⟩
  apply span_subset_radical_singleton z z le_rfl hM
  rintro g ⟨R', hR', hdom, hg⟩
  rw [hπ R' hR'] at hg
  apply span_subset_radical_singleton R' z hdom.1 hM _ _ hg
  rintro _ ⟨R, hR, hd, f, hf, rfl⟩
  exact H R hR (dominates_trans hdom hd) f hf
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
