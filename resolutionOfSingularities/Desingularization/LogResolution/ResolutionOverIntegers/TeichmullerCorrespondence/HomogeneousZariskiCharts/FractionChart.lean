import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersRingEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousFractions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u
variable (Λ D : Type u) [CommRing Λ] [CommRing D] [IsDomain D] [Algebra Λ D]

noncomputable abbrev fractionChart : Subalgebra Λ (FractionRing D) := (IsScalarTower.toAlgHom Λ D (FractionRing D)).range

noncomputable def equivFractionChart : D ≃ₐ[Λ] fractionChart Λ D :=
  AlgEquiv.ofInjective _ (IsFractionRing.injective D (FractionRing D))

variable {Λ D}

@[simp] theorem coe_equivFractionChart (d : D) : ((equivFractionChart Λ D d : fractionChart Λ D) : FractionRing D) = algebraMap D (FractionRing D) d := rfl

theorem isIntegrallyClosed_of_isRegularLocalRing_localization (h : ∀ (Q : Ideal D) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) :
    IsIntegrallyClosed D :=
  IsIntegrallyClosed.of_localization_maximal fun P _ _ => by
    have := h P
    exact Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing _

theorem isNormalAffineChart_fractionChart [Algebra.FiniteType Λ D] [IsIntegrallyClosed D] : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (fractionChart Λ D) := by
  refine ⟨?_, ?_, ?_⟩
  · show (IsScalarTower.toAlgHom Λ D (FractionRing D)).range.FG
    rw [← Algebra.map_top]
    exact (Algebra.FiniteType.out (R := Λ) (A := D)).map _
  · intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    exact ⟨_, AlgHom.mem_range_self _ a, _, AlgHom.mem_range_self _ b, algebraMap_ne_zero (nonZeroDivisors.ne_zero hb), rfl⟩
  · intro x hx
    have hD : IsIntegral D x := by
      obtain ⟨p, hm, hp⟩ := hx
      refine ⟨p.map ((equivFractionChart Λ D).symm : fractionChart Λ D →+* D), hm.map _, ?_⟩
      have hcomp : (algebraMap D (FractionRing D)).comp ((equivFractionChart Λ D).symm : fractionChart Λ D →+* D) =
          algebraMap (fractionChart Λ D) (FractionRing D) := RingHom.ext fun a => by
        have h1 := coe_equivFractionChart (Λ := Λ) ((equivFractionChart Λ D).symm a)
        rw [AlgEquiv.apply_symm_apply] at h1
        exact h1.symm
      rw [Polynomial.eval₂_map, hcomp]
      exact hp
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hD
    exact AlgHom.mem_range_self _ y

theorem exists_localization_equiv_of_mem_spec_fractionChart (hB : ChartAxioms Λ) [FaithfulSMul Λ (FractionRing D)] {R : Subalgebra Λ (FractionRing D)}
    (hR : R ∈ spec (fractionChart Λ D)) :
    ∃ (Q : Ideal D) (_ : Q.IsPrime) (φ : Localization.AtPrime Q ≃+* R),
      (∀ d : D, ((φ (algebraMap D _ d) : R) : FractionRing D) = algebraMap D (FractionRing D) d) ∧
      (∀ d : D, d ∈ Q ↔ ¬ IsUnitIn R (algebraMap D (FractionRing D) d)) := by
  have hle : fractionChart Λ D ≤ R := (hB.spec_iff.1 hR).2.1
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hR
  letI : Algebra (fractionChart Λ D) R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime R p := hloc
  let Q : Ideal D := p.comap ((equivFractionChart Λ D : D ≃ₐ[Λ] fractionChart Λ D) : D →+* fractionChart Λ D)
  have H : Q.primeCompl.map (equivFractionChart Λ D).toRingEquiv.toMonoidHom = p.primeCompl := by
    ext y
    rw [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hy
      refine ⟨(equivFractionChart Λ D).symm y, ?_, by simp⟩
      rw [Ideal.mem_primeCompl_iff]
      show (equivFractionChart Λ D) ((equivFractionChart Λ D).symm y) ∉ p
      simpa using hy
  refine ⟨Q, Ideal.comap_isPrime _ _, IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) R
    (equivFractionChart Λ D).toRingEquiv H, fun d => ?_, fun d => hpU (equivFractionChart Λ D d)⟩
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

theorem isStrictNormalCrossingsPrincipal_of_isSncAtPrime (hB : ChartAxioms Λ) [FaithfulSMul Λ (FractionRing D)] (g : D)
    (hsnc : ∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q g) (π : IdealSheaf Λ (FractionRing D))
    {R : Subalgebra Λ (FractionRing D)} (hR : R ∈ spec (fractionChart Λ D))
    (hπ : π R = spanIn R {algebraMap D (FractionRing D) g}) : IsStrictNormalCrossingsPrincipal π R := by
  obtain ⟨Q, hQ, φ, hφ, -⟩ := exists_localization_equiv_of_mem_spec_fractionChart hB hR
  obtain ⟨hreg, s, x, α, hx, hα, hspan⟩ := hsnc Q
  have : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv φ
  refine SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial π R s (fun l => φ (x l)) α (isPartOfRegularSystemOfParameters_map_ringEquiv φ x hx) hα ?_
  rw [hπ, ← hφ g]
  apply spanIn_singleton_eq_of_span_eq
  have h2 := congrArg (Ideal.map φ) hspan
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, map_prod] at h2
  simpa [map_pow] using h2

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
