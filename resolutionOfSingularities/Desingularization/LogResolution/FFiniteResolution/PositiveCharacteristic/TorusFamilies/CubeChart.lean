import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem apply_mem_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : i f ∈ R.map i ↔ f ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [i.toRingHom.injective h] at hy
  · intro h
    exact ⟨f, h, rfl⟩

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) (f : K) : IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  unfold IsUnitIn
  rw [apply_mem_map_iff, ← map_inv₀, apply_mem_map_iff, map_ne_zero]

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (R' : Subalgebra k K') (f : K) : IsUnitIn (R'.comap i) f ↔ IsUnitIn R' (i f) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, map_ne_zero]

theorem isLocalRing_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : BirationalSubalgebras.IsLocalSubalgebra R') : BirationalSubalgebras.IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with h1 | h1
  · exact Or.inl ((isUnitIn_comap_iff i R' x).2 h1)
  · right
    rw [isUnitIn_comap_iff, map_sub, map_one]
    exact h1

theorem dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates R' (R.map i)) :
    Dominates (R'.comap i) R := by
  refine ⟨fun x hx => h.1 ((apply_mem_map_iff i R x).2 hx), fun f hf => ?_⟩
  have h2 : i f ∈ nonUnitsIn R' := h.2 ⟨(apply_mem_map_iff i R f).2 hf.1, fun hu => hf.2 ((isUnitIn_map_iff i R f).1 hu)⟩
  exact ⟨h2.1, fun hu => h2.2 ((isUnitIn_comap_iff i R' f).1 hu)⟩

theorem eq_of_dominates_map (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₁ : Subalgebra k K} (hR : R ∈ X)
    (hR₁ : R₁ ∈ X) {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (h : Dominates R' (R.map i))
    (h₁ : Dominates R' (R₁.map i)) : R₁ = R :=
  hV.dom_eq hX hR₁ hR (isLocalRing_comap i hl) (dominates_comap i h₁) (dominates_comap i h)

theorem pullbackIdeal_eq_spanIn_image_of_dominates (hV : VarietyProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    {R' : Subalgebra k K'} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (h : Dominates R' (R.map i)) (J : IdealSheaf k K) :
    pullbackIdeal i X J R' = spanIn R' (i '' J R) := by
  unfold pullbackIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨R₀, h0, hd, f, hf, rfl⟩
    obtain rfl := eq_of_dominates_map hV i hX hR h0 hl h hd
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, h, f, hf, rfl⟩

theorem powIdeal_eq_spanIn_pow {π : IdealSheaf k K} {R : Subalgebra k K} {g : K} (h : π R = spanIn R {g}) (n : ℕ) :
    powIdeal π n R = spanIn R {g ^ n} := by
  unfold powIdeal
  rw [h]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem idealSheaf_subset (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hπ : IsCoherentIdeal X π)
    {R : Subalgebra k K} (hR : R ∈ X) : π R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A hA hAX
  rw [hS R hRA]
  have hAR : A ≤ R := ((hB.spec_iff).1 hRA).2.1
  intro x hx
  refine Submodule.span_induction (p := fun x _ => x ∈ R) (fun s hs => hAR (hSA hs)) (zero_mem _)
    (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun r x _ h => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem r.2 h

theorem le_normalization {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) : A ≤ GlobalPresentations.normalization A := by
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem cubeChart_eq_cubeChartOfGenerator (i : K →ₐ[k] K') (R : Subalgebra k K) (π : IdealSheaf k K) {ι : Type} (v : ι → K') (N : ι → ℕ) (g : K)
    (hg : π R = spanIn R {g}) : cubeChart i R π v N = cubeChartOfGenerator i R g v N := by
  unfold cubeChart cubeChartOfGenerator
  congr 1
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | hx)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
      rw [powIdeal_eq_spanIn_pow hg] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      have e : i (r • g ^ N a) / v a = i r * (i g ^ N a / v a) := by
        rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]; ring
      show i (r • g ^ N a) / v a ∈ _
      rw [e]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ((apply_mem_map_iff i R r).2 r.2))))
        (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, g ^ N a, ?_, by simp only [map_pow]⟩))
      rw [powIdeal_eq_spanIn_pow hg]
      exact Submodule.subset_span (Set.mem_singleton _)

theorem apply_mem_and_generator_mem_radicalIn_of_mem_spec (hB : SubalgebraSpecProperties k) {ι : Type} (i : K →ₐ[k] K') (R : Subalgebra k K) (v : ι → K') (N : ι → ℕ) (g : K)
    (hgR : g ∈ R) (hind : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N)) (a : ι) :
    v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radicalIn R' {v a} := by
  have hle : cubeChartOfGenerator i R g v N ≤ R' := ((hB.spec_iff).1 hR').2.1
  have hsub : ∀ x ∈ ((R.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)), x ∈ R' :=
    fun x hx => hle (le_normalization _ (Algebra.subset_adjoin hx))
  have h1 : v a ∈ R' := hsub _ (Or.inl (Or.inr ⟨a, rfl⟩))
  have h0 : v a ≠ 0 := hind.ne_zero a
  have h3 : i g ^ N a / v a ∈ R' := hsub _ (Or.inr ⟨a, rfl⟩)
  have hig : i g ∈ R' := hsub _ (Or.inl (Or.inl ((apply_mem_map_iff i R g).2 hgR)))
  refine ⟨h1, h0, h3, hig, N a, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨⟨_, h3⟩, ?_⟩
  rw [Subalgebra.smul_def]
  exact div_mul_cancel₀ _ h0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
