import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialSaturation
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (saturation)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {l : ℕ} {v : Fin l → K'}

theorem exists_sum_eq_of_mem_saturatedMonomialAlgebra (hx0 : ∀ i ∈ c.C.xs, algebraMap K K' ((c.xA i : c.A) : K) ≠ 0)
    (hv0 : ∀ j, v j ≠ 0) {M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))} (hM : ∀ q ∈ M0, SupportedOnLogCoordinates c q)
    {f : K'} (hf : f ∈ saturatedMonomialAlgebra c v M0) :
    ∃ (r : ℕ) (s : Fin r → c.A) (q : Fin r → (Fin c.n → ℤ) × (Fin l → ℤ)), (∀ m, q m ∈ saturation M0) ∧
      f = ∑ m, chartElement (K' := K') c (s m) * laurentMonomial c v (q m) := by
  classical
  let Sg : Set K' := {g | ∃ a ∈ (mapToExtensionField (K' := K') c.A : Subalgebra k K'), ∃ q ∈ saturation M0, g = a * laurentMonomial c v q}
  let N : Submodule k K' := Submodule.span k Sg
  have hSS : Sg * Sg ⊆ Sg := by
    rintro _ ⟨x, ⟨a, ha, q, hq, rfl⟩, y, ⟨b, hb, q', hq', rfl⟩, rfl⟩
    refine ⟨a * b, (mapToExtensionField (K' := K') c.A).mul_mem ha hb, q + q', add_mem_saturation hq hq', ?_⟩
    rw [laurentMonomial_add hx0 hv0 (supportedOnLogCoordinates_of_mem_saturation hM hq) (supportedOnLogCoordinates_of_mem_saturation hM hq')]
    ring
  have hmul : ∀ x y, x ∈ N → y ∈ N → x * y ∈ N := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono hSS h
  have h1 : (1 : K') ∈ N :=
    Submodule.subset_span ⟨1, (mapToExtensionField (K' := K') c.A).one_mem, 0, zero_mem_saturation M0, by rw [laurentMonomial_zero, one_mul]⟩
  let B' : Subalgebra k K' := N.toSubalgebra h1 hmul
  have hle : saturatedMonomialAlgebra c v M0 ≤ B' := by
    unfold saturatedMonomialAlgebra
    rw [Algebra.adjoin_le_iff]
    rintro g (hg | ⟨q, hq, rfl⟩)
    · exact Submodule.subset_span ⟨g, hg, 0, zero_mem_saturation M0, by rw [laurentMonomial_zero, mul_one]⟩
    · exact Submodule.subset_span ⟨1, (mapToExtensionField (K' := K') c.A).one_mem, q, hq, by rw [one_mul]⟩
  have hfN : f ∈ N := hle hf
  obtain ⟨r, cf, g, hsum⟩ := Submodule.mem_span_set'.1 hfN
  choose a ha q hq hg using fun m => (g m).2
  have hs : ∀ m, ∃ s : c.A, chartElement (K' := K') c s = cf m • a m := by
    intro m
    obtain ⟨y, hy, hya⟩ := Subalgebra.mem_map.1 (ha m)
    refine ⟨cf m • ⟨y, hy⟩, ?_⟩
    have e1 : chartElement (K' := K') c (cf m • ⟨y, hy⟩ : c.A) = IsScalarTower.toAlgHom k K K' (cf m • y) := rfl
    rw [e1, map_smul, ← hya]
  choose s hs using hs
  refine ⟨r, s, q, hq, ?_⟩
  rw [← hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hs m, hg m, smul_mul_assoc]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra
