import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousGeneratorsPull
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_image_spanIn_singleton (i : K →ₐ[k] K') {R₀ : Subalgebra k K} {O : Subalgebra k K'} (hle : R₀ ≤ O.comap i)
    (φ : K → K') (hφ : ∀ r x, φ (r * x) = i r * φ x) (f : K) :
    Desingularization.LogRegularModels.spanIn O (φ '' Desingularization.LogRegularModels.spanIn R₀ {f}) = Desingularization.LogRegularModels.spanIn O {φ f} := by
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hx
    rw [hφ, mem_spanIn_singleton]
    exact ⟨i r, hle hr, rfl⟩
  · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr (subset_spanIn ⟨f, subset_spanIn rfl, rfl⟩))

lemma spanIn_singleton_eq_of_isUnit_div {O : Subalgebra k K'} {x y : K'} (hy : y ≠ 0) (h : Desingularization.LogRegularModels.IsUnitIn O (x / y)) :
    Desingularization.LogRegularModels.spanIn O {x} = Desingularization.LogRegularModels.spanIn O {y} := by
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy).symm
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr ?_)
    rw [mem_spanIn_singleton]
    exact ⟨x / y, h.1, hx⟩
  · refine spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.mpr ?_)
    rw [mem_spanIn_singleton]
    have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_div])
    refine ⟨(x / y)⁻¹, h.2.2, ?_⟩
    rw [inv_div, div_mul_cancel₀ y hx0]
end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma map_div_param_mem_of_mem_powIdeal (hI : CoherentIdealProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hM : 0 < M) {Pc R : Subalgebra k A.K} (hPc : Pc ∈ wallQuotientOpen A N M a b) (hR : R ∈ A.space) (hPl : IsLocalSubalgebra Pc)
    (hdR : Desingularization.LogRegularModels.Dominates Pc R) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : Desingularization.LogRegularModels.pullback A.space a Pc = Desingularization.LogRegularModels.spanIn Pc {f₀}) (hpb : Desingularization.LogRegularModels.pullback A.space b Pc = Desingularization.LogRegularModels.spanIn Pc {g₀})
    {Q : Subalgebra k B.K} (hQ : IsNormal Q) (hPQ : ∀ x ∈ Pc, i x ∈ Q) (hμ0 : μ ≠ 0)
    (huQ : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ Q) :
    ∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ Q := by
  intro p hp
  apply mem_of_pow_mem hQ hM
  have hpM : p ^ M ∈ powIdeal A.uniformizerIdeal (N * M) Pc := by
    have h1 : p ^ M ∈ (Submodule.span R (A.F.π R)) ^ (N * M) := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hp M
    have hpi : A.uniformizerIdeal Pc = Desingularization.LogRegularModels.spanIn Pc (A.F.π R) := hI.pull_at A.F.var hR hPl hdR
    show p ^ M ∈ ((Submodule.span Pc (A.uniformizerIdeal Pc)) ^ (N * M) : Submodule _ A.K)
    refine mem_span_pow_of_subset_spanIn hdR.1 ?_ (N * M) _ h1
    rw [hpi]
    exact fun x hx => subset_spanIn (subset_spanIn hx)
  have hg : g₀ ∈ Desingularization.LogRegularModels.pullback A.space b Pc := by
    rw [hpb]
    exact subset_spanIn rfl
  have hm : p ^ M * g₀ ∈ Desingularization.LogRegularModels.pullback A.space a Pc := hPc.2.2 (subset_spanIn ⟨_, hpM, _, hg, rfl⟩)
  rw [hpa] at hm
  have hq : p ^ M * g₀ / f₀ ∈ Pc := div_mem_of_mem_spanIn_singleton hf0 hm
  have hid : (i p / μ) ^ M = i (p ^ M * g₀ / f₀) * (μ ^ M * i (g₀ / f₀))⁻¹ := by
    have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
    have hg' : i g₀ ≠ 0 := (map_ne_zero i).mpr hg0
    rw [map_div₀, map_mul, map_pow, map_div₀]
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0)]
  rw [hid]
  exact Q.mul_mem (hPQ _ hq) huQ

lemma spanIn_map_eq_iff_isUnit {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
    {R₀ : Subalgebra k A.K} {O : Subalgebra k B.K} (hle : R₀ ≤ O.comap i) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0)
    (hg0 : g₀ ≠ 0) (hμ0 : μ ≠ 0)
    (hpa : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f₀}) (hpb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g₀}) :
    (Desingularization.LogRegularModels.spanIn O (i '' Desingularization.LogRegularModels.pullback A.space a R₀) = Desingularization.LogRegularModels.spanIn O ((fun y => μ ^ M * i y) '' Desingularization.LogRegularModels.pullback A.space b R₀)) ↔
      Desingularization.LogRegularModels.IsUnitIn O (μ ^ M * i (g₀ / f₀)) := by
  have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
  have hx0 : μ ^ M * i g₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).mpr hg0)
  have e1 : Desingularization.LogRegularModels.spanIn O (i '' Desingularization.LogRegularModels.pullback A.space a R₀) = Desingularization.LogRegularModels.spanIn O {i f₀} := by
    rw [hpa]
    exact spanIn_image_spanIn_singleton i hle i (fun r x => map_mul i r x) f₀
  have e2 : Desingularization.LogRegularModels.spanIn O ((fun y => μ ^ M * i y) '' Desingularization.LogRegularModels.pullback A.space b R₀) = Desingularization.LogRegularModels.spanIn O {μ ^ M * i g₀} := by
    rw [hpb]
    exact spanIn_image_spanIn_singleton i hle _ (fun r x => by simp only [map_mul]; ring) g₀
  have hu : μ ^ M * i (g₀ / f₀) = μ ^ M * i g₀ / i f₀ := by
    rw [map_div₀, mul_div_assoc]
  rw [e1, e2, hu]
  constructor
  · intro h
    exact isUnit_div_of_spanIn_singleton_eq hx0 hf' h.symm
  · intro h
    exact (spanIn_singleton_eq_of_isUnit_div hf' h).symm
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
