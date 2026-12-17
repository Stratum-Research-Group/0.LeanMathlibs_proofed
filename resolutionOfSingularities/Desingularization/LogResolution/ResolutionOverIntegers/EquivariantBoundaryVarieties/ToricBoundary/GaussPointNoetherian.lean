import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLocalRing
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

section
variable {k F : Type u} [CommRing k] [Field F] [Algebra k F]

theorem mem_spanIn_iff_mem_span {A : Subalgebra k F} {X : Set F} (hX : X ⊆ A) (x : A) :
    (x : F) ∈ spanIn A X ↔ x ∈ Ideal.span {y : A | (y : F) ∈ X} := by
  let f : A →ₗ[A] F := Algebra.linearMap A F
  have hS : f '' {y : A | (y : F) ∈ X} = X := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro ht
      exact ⟨⟨t, hX ht⟩, ht, rfl⟩
  have e : Submodule.span A X = (Submodule.span A {y : A | (y : F) ∈ X}).map f := by
    rw [Submodule.map_span, hS]
  unfold spanIn
  rw [SetLike.mem_coe, e, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    have hyx : y = x := Subtype.ext h
    rw [← hyx]
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩

end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

noncomputable def toGaussPoint : R →+* gaussPoint (j := j) R := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPrime.evalGaussPoint R).comp C

theorem coe_toGaussPoint (r : R) : (toGaussPoint (j := j) R r : RationalFunctionField K j) = algebraMap K (RationalFunctionField K j) (r : K) := by
  show evalPolynomial R (C r) = _
  exact evalPolynomial_C R r

theorem toGaussPoint_mem_maximalIdeal_iff (r : R) :
    toGaussPoint (j := j) R r ∈ @maximalIdeal _ _ (isLocalRing_gaussPoint (j := j) R) ↔ r ∈ maximalIdeal R := by
  have := isLocalRing_gaussPoint (j := j) R
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit, coe_toGaussPoint]
  exact not_congr ⟨isUnitIn_of_isUnitIn_gaussPoint R, fun hu => ⟨algebraMap_mem_gaussPoint R hu.1, (map_ne_zero _).2 hu.2.1, by
    rw [← map_inv₀]; exact algebraMap_mem_gaussPoint R hu.2.2⟩⟩

theorem map_toGaussPoint_maximalIdeal : Ideal.map (toGaussPoint (j := j) R) (maximalIdeal R) = @maximalIdeal _ _ (isLocalRing_gaussPoint (j := j) R) := by
  have := isLocalRing_gaussPoint (j := j) R
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    exact (toGaussPoint_mem_maximalIdeal_iff R r).2 hr
  · intro s hs
    have hN : (s : RationalFunctionField K j) ∈ nonUnitsIn (gaussPoint (j := j) R) :=
      ⟨s.2, fun h => (IsLocalRing.mem_maximalIdeal _).1 hs ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit s).1 h)⟩
    have h1 := mem_spanIn_maximalIdeal_of_mem_nonUnitsIn R hN
    have hX : algebraMap K (RationalFunctionField K j) '' ((↑) '' ((maximalIdeal R : Ideal R) : Set R)) ⊆ gaussPoint (j := j) R := by
      rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩
      exact algebraMap_mem_gaussPoint R r.2
    rw [mem_spanIn_iff_mem_span hX] at h1
    refine Ideal.span_le.2 ?_ h1
    intro x hx
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hx
    have hxr : x = toGaussPoint (j := j) R r := Subtype.ext (by rw [coe_toGaussPoint]; exact e.symm)
    rw [hxr]
    exact Ideal.mem_map_of_mem _ hr

theorem isNoetherianRing_gaussPoint (hN : IsNoetherianRing R) : IsNoetherianRing (gaussPoint (j := j) R) := by
  have : IsNoetherianRing (MvPolynomial (Fin j) R) := isNoetherianRing_fin
  exact isNoetherianRing_of_ringEquiv _
    (RingEquiv.ofBijective _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPrime.bijective_localizationToGaussPoint (j := j) R))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
