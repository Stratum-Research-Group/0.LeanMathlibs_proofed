import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantPrincipalCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : i f ∈ R.map (i.restrictScalars vk.integer) ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (f : K) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra vk.integer K') (f : K) : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, AlgHom.coe_restrictScalars', map_inv₀, map_ne_zero]

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K} (h : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    Dominates (R'.comap (i.restrictScalars vk.integer)) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonunitsIn R' := h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem dominates_comap_of_dominates_of_dominates_map (i : K →ₐ[k] K') {O R' : Subalgebra vk.integer K'} {R : Subalgebra vk.integer K}
    (hO : Dominates O R') (h : Dominates R' (R.map (i.restrictScalars vk.integer))) : Dominates (O.comap (i.restrictScalars vk.integer)) R := by
  have : Dominates O (R.map (i.restrictScalars vk.integer)) := ⟨h.1.trans hO.1, h.2.trans hO.2⟩
  exact dominates_comap_of_dominates_map i this

theorem mem_or_inv_mem_comap (i : K →ₐ[k] K') {O : Subalgebra vk.integer K'} (hO : ∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) :
    ∀ x : K, x ∈ O.comap (i.restrictScalars vk.integer) ∨ x⁻¹ ∈ O.comap (i.restrictScalars vk.integer) := by
  intro x
  rcases hO (i x) with h | h
  · exact Or.inl h
  · right
    show i x⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem le_of_mem_spec (hB : SpecLocalizationProperties vk) {L : Type u} [Field L] [Algebra k L] {A R : Subalgebra vk.integer L} (h : R ∈ spec A) :
    A ≤ R := (hB.spec_iff.1 h).2.1

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra vk.integer L) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R.map (i.restrictScalars vk.integer) ≤ R')
    (S : Set K) : span R' (i '' span R S) = span R' (i '' S) := by
  apply Set.Subset.antisymm
  · intro y hy
    refine (Submodule.span_le (p := Submodule.span R' (i '' S))).2 ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have hr : i r ∈ R' := hR ((apply_mem_map_iff i R r).2 r.2)
      have := Submodule.smul_mem (Submodule.span R' (i '' S)) (⟨i r, hr⟩ : R') hx
      rwa [Subalgebra.smul_def] at this
  · intro y hy
    exact Submodule.span_mono (Set.image_mono (fun x hx => Submodule.subset_span hx)) hy

theorem span_image_span_singleton (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R.map (i.restrictScalars vk.integer) ≤ R')
    (g : K) : span R' (i '' span R {g}) = span R' {i g} := by
  rw [span_image_span i hR, Set.image_singleton]

def comapSpan (R : Subalgebra vk.integer K) (T : Set K) : Ideal R :=
  (Submodule.span R T).comap (Algebra.linearMap R K)

theorem mem_comapSpan {R : Subalgebra vk.integer K} {T : Set K} (x : R) : x ∈ comapSpan R T ↔ (x : K) ∈ span R T := Iff.rfl

theorem mem_radical_iff_mem_radical_comapSpan {R : Subalgebra vk.integer K} {T : Set K} (x : R) : (x : K) ∈ radical R T ↔ x ∈ (comapSpan R T).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_comapSpan]; simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨x.2, n, by rw [mem_comapSpan] at hn; simpa using hn⟩

theorem span_subset_radical {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ radical R T) : span R S ⊆ radical R T := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact ⟨zero_mem _, 1, by simp; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    have hx' := (mem_radical_iff_mem_radical_comapSpan (T := T) ⟨x, hx.1⟩).1 hx
    have hy' := (mem_radical_iff_mem_radical_comapSpan (T := T) ⟨y, hy.1⟩).1 hy
    have := (mem_radical_iff_mem_radical_comapSpan (T := T) (⟨x, hx.1⟩ + ⟨y, hy.1⟩)).2 (Ideal.add_mem _ hx' hy')
    simpa using this
  | smul r x _ hx =>
    have hx' := (mem_radical_iff_mem_radical_comapSpan (T := T) ⟨x, hx.1⟩).1 hx
    have := (mem_radical_iff_mem_radical_comapSpan (T := T) (r * ⟨x, hx.1⟩)).2 (Ideal.mul_mem_left _ r hx')
    rw [Subalgebra.smul_def]
    simpa using this

theorem apply_mem_radical_span_image (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hR : R.map (i.restrictScalars vk.integer) ≤ R')
    {T : Set K} {f : K} (hf : f ∈ radical R T) : i f ∈ radical R' (span R' (i '' T)) := by
  obtain ⟨hfR, n, hn⟩ := hf
  refine ⟨hR ((apply_mem_map_iff i R f).2 hfR), n, ?_⟩
  have : i (f ^ n) ∈ i '' span R T := ⟨_, hn, rfl⟩
  rw [map_pow] at this
  have h2 : i f ^ n ∈ span R' (i '' span R T) := Submodule.subset_span this
  rw [span_image_span i hR T] at h2
  change _ ∈ span R' (span R' (i '' T))
  unfold span at h2 ⊢
  rw [Submodule.span_eq]
  exact h2

theorem ne_zero_of_span_eq_span_singleton {R : Subalgebra vk.integer K} {S : Set K} {g : K} (h : span R S = span R {g})
    (hS : ∃ f ∈ S, f ≠ 0) : g ≠ 0 := by
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := hS
  have : f ∈ span R S := Submodule.subset_span hf
  rw [h] at this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show f ∈ Submodule.span R {(0:K)} from this)
  exact hf0 (by rw [← ha]; simp)

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InvariantPrincipalCharts
