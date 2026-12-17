import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SimpleNormalCrossingsLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.AlgebraicIndependenceEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SubringLocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PartOfRegularParametersAscent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace SimpleNormalCrossingsPolynomialLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas IsLocalRing

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

noncomputable def evalVars (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K') :
    MvPolynomial (Fin N) R →+* K' :=
  MvPolynomial.eval₂Hom (ι.toRingHom.comp (algebraMap R K)) z

theorem evalVars_C (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K') (r : R) :
    evalVars ι R z (MvPolynomial.C r) = ι r := by
  rw [evalVars, MvPolynomial.eval₂Hom_C]; rfl

theorem evalVars_mem_adjoin (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K') (f : MvPolynomial (Fin N) R) :
    evalVars ι R z f ∈ Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [evalVars_C]; exact Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [evalVars, MvPolynomial.eval₂Hom_X']
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem evalVars_injective (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} {z : Fin N → K'}
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) : Function.Injective (evalVars ι R z) := by
  let ρ : K →+* ι.toRingHom.fieldRange := ι.toRingHom.rangeRestrictField
  have hρ : Function.Injective ρ := fun a b h => ι.toRingHom.injective (congrArg Subtype.val h)
  have hc : (algebraMap ι.toRingHom.fieldRange K').comp (ρ.comp (algebraMap R K)) =
      ι.toRingHom.comp (algebraMap R K) := RingHom.ext fun _ => rfl
  have e : ∀ f, evalVars ι R z f = MvPolynomial.aeval z (MvPolynomial.map (ρ.comp (algebraMap R K)) f) := by
    intro f
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc, evalVars, MvPolynomial.coe_eval₂Hom]
  have hinjR : Function.Injective (algebraMap R K) := fun a b h => Subtype.ext h
  intro f g hfg
  rw [e, e] at hfg
  have hi : Function.Injective (ρ.comp (algebraMap R K)) := by
    rw [RingHom.coe_comp]; exact hρ.comp hinjR
  exact MvPolynomial.map_injective (ρ.comp (algebraMap R K)) hi
    ((algebraicIndependent_iff_injective_aeval.1 hz) hfg)

theorem exists_evalVars_eq_of_mem_adjoin (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K') {y : K'}
    (hy : y ∈ Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) : ∃ f, evalVars ι R z f = y := by
  obtain ⟨f, hf⟩ := AdjoinLocalization.exists_mvPolynomial_eval_of_mem_adjoin ι z R hy
  refine ⟨f, ?_⟩
  rw [hf, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
  rfl

noncomputable def evalVarsEquivAdjoin (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K')
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) :
    MvPolynomial (Fin N) R ≃+* Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z) :=
  RingEquiv.ofBijective ((evalVars ι R z).codRestrict _ (evalVars_mem_adjoin ι R z))
    ⟨fun f g h => evalVars_injective ι R hz (congrArg Subtype.val h), fun y => by
      obtain ⟨f, hf⟩ := exists_evalVars_eq_of_mem_adjoin ι R z y.2
      exact ⟨f, Subtype.ext hf⟩⟩

theorem coe_evalVarsEquivAdjoin (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) {N : ℕ} (z : Fin N → K')
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) (f : MvPolynomial (Fin N) R) :
    ((evalVarsEquivAdjoin ι R z hz f : Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) : K') = evalVars ι R z f := rfl

theorem exists_ringEquiv_polynomialLocalization_of_ringEquiv (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) [IsLocalRing R] {N : ℕ} (A : Subalgebra Λ K')
    (e : MvPolynomial (Fin N) R ≃+* A) (he : ∀ r : R, ((e (MvPolynomial.C r) : A) : K') = ι r)
    (Q : Ideal A) (hQ : Q.IsPrime) (hcom : (localizationAt A Q).comap ι = R) :
    ∃ (P : Ideal (MvPolynomial (Fin N) R)) (_ : P.IsPrime) (φ : PolynomialLocalization R N P ≃+* localizationAt A Q),
      P.comap MvPolynomial.C = maximalIdeal R ∧
      ∀ r : R, ((φ (algebraMap R (PolynomialLocalization R N P) r) : localizationAt A Q) : K') = ι r := by
  haveI := hQ
  have hPc : (Q.comap e).comap MvPolynomial.C = maximalIdeal R := by
    ext r
    simp only [Ideal.mem_comap]
    rw [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hq hu
      apply hQ.ne_top
      exact Ideal.eq_top_of_isUnit_mem _ hq ((hu.map MvPolynomial.C).map e)
    · intro hnu
      by_contra hq
      apply hnu
      have hU := PullbackDomination.isUnitIn_localizationAt_of_not_mem (P := Q) hq
      rw [he] at hU
      refine (isUnitIn_coe_iff r).1 ⟨r.2, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩
      have h2 : (r : K)⁻¹ ∈ Subalgebra.comap ι (localizationAt A Q) := by
        rw [Subalgebra.mem_comap, map_inv₀]; exact hU.2.2
      rwa [hcom] at h2
  let φ1 : Localization.AtPrime (Q.comap e) ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Q.comap e)) (Localization.AtPrime Q) e
      (e.map_primeCompl_comap_eq Q)
  let _ : Algebra A (localizationAt A Q) := (Subalgebra.inclusion (PullbackDomination.le_localizationAt A Q)).toRingHom.toAlgebra
  have := PullbackDomination.isLocalization_atPrime_localizationAt hQ
  let φ2 : Localization.AtPrime Q ≃+* localizationAt A Q :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (localizationAt A Q)).toRingEquiv
  refine ⟨Q.comap e, inferInstance, φ1.trans φ2, hPc, fun r => ?_⟩
  have k1 : ∀ q, φ1 (algebraMap (MvPolynomial (Fin N) R) (PolynomialLocalization R N (Q.comap e)) q) =
      algebraMap A (Localization.AtPrime Q) (e q) := fun q =>
    IsLocalization.ringEquivOfRingEquiv_eq _ q
  have k2 : ∀ y, φ2 (algebraMap A (Localization.AtPrime Q) y) = algebraMap A (localizationAt A Q) y := fun y =>
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (localizationAt A Q)).commutes y
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R) (PolynomialLocalization R N (Q.comap e)), RingEquiv.trans_apply,
    k1, k2, MvPolynomial.algebraMap_eq]
  exact he r

theorem exists_ringEquiv_polynomialLocalization_of_algebraicIndependent (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
    (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) [IsLocalRing R]
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) (hQ : Q.IsPrime)
    (hR' : R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q) (hcom : R'.comap ι = R) :
    ∃ (P : Ideal (MvPolynomial (Fin N) R)) (_ : P.IsPrime) (φ : PolynomialLocalization R N P ≃+* R'),
      P.comap MvPolynomial.C = maximalIdeal R ∧
      ∀ r : R, ((φ (algebraMap R (PolynomialLocalization R N P) r) : R') : K') = ι r := by
  subst hR'
  exact exists_ringEquiv_polynomialLocalization_of_ringEquiv ι R _ (evalVarsEquivAdjoin ι R z hz) (fun r => by rw [coe_evalVarsEquivAdjoin, evalVars_C]) Q hQ hcom

end SimpleNormalCrossingsPolynomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
