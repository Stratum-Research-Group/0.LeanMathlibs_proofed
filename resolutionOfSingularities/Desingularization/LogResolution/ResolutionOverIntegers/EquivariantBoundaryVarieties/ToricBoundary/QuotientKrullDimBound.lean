import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointNoetherian
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
variable (R : Subalgebra k K) [IsLocalRing R]

theorem ringKrullDim_quotient_le_of_le_comap (hN : IsNoetherianRing R) (I : Ideal R) (I' : Ideal (gaussPoint (j := j) R))
    (hle : I ≤ I'.comap (toGaussPoint (j := j) R)) (hI : I ≠ ⊤) (hI' : I' ≠ ⊤) :
    ringKrullDim (gaussPoint (j := j) R ⧸ I') ≤ ringKrullDim (R ⧸ I) := by
  have := isLocalRing_gaussPoint (j := j) R
  have := isNoetherianRing_gaussPoint (j := j) R hN
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : Nontrivial (gaussPoint (j := j) R ⧸ I') := Ideal.Quotient.nontrivial_iff.2 hI'
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalRing (gaussPoint (j := j) R ⧸ I') :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I') Ideal.Quotient.mk_surjective
  let φ := Ideal.quotientMap I' (toGaussPoint (j := j) R) hle
  let _ : Algebra (R ⧸ I) (gaussPoint (j := j) R ⧸ I') := φ.toAlgebra
  have hmA : (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmB : (maximalIdeal (gaussPoint (j := j) R)).map (Ideal.Quotient.mk I') =
      maximalIdeal (gaussPoint (j := j) R ⧸ I') :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have key : (maximalIdeal (R ⧸ I)).map (algebraMap (R ⧸ I) (gaussPoint (j := j) R ⧸ I')) =
      maximalIdeal (gaussPoint (j := j) R ⧸ I') := by
    rw [← hmA, ← hmB, ← map_toGaussPoint_maximalIdeal R, Ideal.map_map, Ideal.map_map]
    congr 1
  have : (maximalIdeal (gaussPoint (j := j) R ⧸ I')).LiesOver (maximalIdeal (R ⧸ I)) :=
    ⟨Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal _) (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.map_le_iff_le_comap.1 key.le)⟩
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal (R ⧸ I))
    (maximalIdeal (gaussPoint (j := j) R ⧸ I'))
  have : Nontrivial ((gaussPoint (j := j) R ⧸ I') ⧸ maximalIdeal (gaussPoint (j := j) R ⧸ I')) :=
    Ideal.Quotient.nontrivial_iff.2 (maximalIdeal.isMaximal _).ne_top
  rw [key, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast h

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
