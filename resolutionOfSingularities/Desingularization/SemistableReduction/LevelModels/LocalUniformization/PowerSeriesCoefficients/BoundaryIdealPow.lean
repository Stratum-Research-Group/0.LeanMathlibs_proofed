import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousPullbackGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma span_image_span_singleton (i : K →ₐ[k] K') {R₀ : Subalgebra vk.integer K} {O : Subalgebra vk.integer K'} (hle : R₀ ≤ O.comap (i.restrictScalars vk.integer))
    (φ : K → K') (hφ : ∀ r x, φ (r * x) = i r * φ x) (f : K) :
    span O (φ '' span R₀ {f}) = span O {φ f} := by
  apply Set.Subset.antisymm
  · refine span_subset_of_subset_span ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hx
    rw [hφ, mem_span_singleton]
    exact ⟨i r, hle hr, rfl⟩
  · exact span_subset_of_subset_span (Set.singleton_subset_iff.mpr (subset_span ⟨f, subset_span rfl, rfl⟩))

lemma span_singleton_eq_of_isUnitIn_div {O : Subalgebra vk.integer K'} {x y : K'} (hy : y ≠ 0) (h : IsUnitIn O (x / y)) :
    span O {x} = span O {y} := by
  have hx : x = (x / y) * y := (div_mul_cancel₀ x hy).symm
  apply Set.Subset.antisymm
  · refine span_subset_of_subset_span (Set.singleton_subset_iff.mpr ?_)
    rw [mem_span_singleton]
    exact ⟨x / y, h.1, hx⟩
  · refine span_subset_of_subset_span (Set.singleton_subset_iff.mpr ?_)
    rw [mem_span_singleton]
    have hx0 : x ≠ 0 := fun h0 => h.2.1 (by rw [h0, zero_div])
    refine ⟨(x / y)⁻¹, h.2.2, ?_⟩
    rw [inv_div, div_mul_cancel₀ y hx0]
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma div_mem_of_mem_idealPow_boundaryIdeal (hI : IdealSheafProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K}
    (hM : 0 < M) {Pc R : Subalgebra vk.integer A.K} (hPc : Pc ∈ wallQuotientOpen A N M a b) (hR : R ∈ A.variety) (hPl : IsLocalSubalgebra Pc)
    (hdR : Dominates Pc R) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.variety a Pc = span Pc {f₀}) (hpb : pullback A.variety b Pc = span Pc {g₀})
    {Q : Subalgebra vk.integer B.K} (hQ : IsNormal Q) (hPQ : ∀ x ∈ Pc, i x ∈ Q) (hμ0 : μ ≠ 0)
    (huQ : (μ ^ M * i (g₀ / f₀))⁻¹ ∈ Q) :
    ∀ p ∈ idealPow A.F.π N R, i p / μ ∈ Q := by
  intro p hp
  apply mem_of_pow_mem hQ hM
  have hpM : p ^ M ∈ idealPow A.boundaryIdeal (N * M) Pc := by
    have h1 : p ^ M ∈ (Submodule.span R (A.F.π R)) ^ (N * M) := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hp M
    have hpi : A.boundaryIdeal Pc = span Pc (A.F.π R) := hI.pull_at A.F.var hR hPl hdR
    show p ^ M ∈ ((Submodule.span Pc (A.boundaryIdeal Pc)) ^ (N * M) : Submodule _ A.K)
    refine mem_span_pow_of_subset_span hdR.1 ?_ (N * M) _ h1
    rw [hpi]
    exact fun x hx => subset_span (subset_span hx)
  have hg : g₀ ∈ pullback A.variety b Pc := by
    rw [hpb]
    exact subset_span rfl
  have hm : p ^ M * g₀ ∈ pullback A.variety a Pc := hPc.2.2 (subset_span ⟨_, hpM, _, hg, rfl⟩)
  rw [hpa] at hm
  have hq : p ^ M * g₀ / f₀ ∈ Pc := div_mem_of_mem_span_singleton hf0 hm
  have hid : (i p / μ) ^ M = i (p ^ M * g₀ / f₀) * (μ ^ M * i (g₀ / f₀))⁻¹ := by
    have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
    have hg' : i g₀ ≠ 0 := (map_ne_zero i).mpr hg0
    rw [map_div₀, map_mul, map_pow, map_div₀]
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hμ0)]
  rw [hid]
  exact Q.mul_mem (hPQ _ hq) huQ

lemma span_image_pullback_eq_iff_isUnitIn {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf vk A.K}
    {R₀ : Subalgebra vk.integer A.K} {O : Subalgebra vk.integer B.K} (hle : R₀ ≤ O.comap (i.restrictScalars vk.integer)) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0)
    (hg0 : g₀ ≠ 0) (hμ0 : μ ≠ 0)
    (hpa : pullback A.variety a R₀ = span R₀ {f₀}) (hpb : pullback A.variety b R₀ = span R₀ {g₀}) :
    (span O (i '' pullback A.variety a R₀) = span O ((fun y => μ ^ M * i y) '' pullback A.variety b R₀)) ↔
      IsUnitIn O (μ ^ M * i (g₀ / f₀)) := by
  have hf' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
  have hx0 : μ ^ M * i g₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ0) ((map_ne_zero i).mpr hg0)
  have e1 : span O (i '' pullback A.variety a R₀) = span O {i f₀} := by
    rw [hpa]
    exact span_image_span_singleton i hle i (fun r x => map_mul i r x) f₀
  have e2 : span O ((fun y => μ ^ M * i y) '' pullback A.variety b R₀) = span O {μ ^ M * i g₀} := by
    rw [hpb]
    exact span_image_span_singleton i hle _ (fun r x => by simp only [map_mul]; ring) g₀
  have hu : μ ^ M * i (g₀ / f₀) = μ ^ M * i g₀ / i f₀ := by
    rw [map_div₀, mul_div_assoc]
  rw [e1, e2, hu]
  constructor
  · intro h
    exact isUnitIn_div_of_span_eq hx0 hf' h.symm
  · intro h
    exact (span_singleton_eq_of_isUnitIn_div hf' h).symm
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
