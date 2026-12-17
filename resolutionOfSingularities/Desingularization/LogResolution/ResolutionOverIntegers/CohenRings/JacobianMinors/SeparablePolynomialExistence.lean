import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FiniteOverPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SurjectiveOverPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CohenRingOfFrobeniusLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.SeparablePolynomialRoot
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PuncturedSpectrumJacobson
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PuncturedSpectrumJacobson
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.LocalCoordinatesOfSeparable
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.PolynomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.NoetherNormalizationComplete

theorem existsSeparablePolynomialAtClosedPoint (p : ℕ) [Fact p.Prime] : ExistsSeparablePolynomialAtClosedPoint.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB D hD N Q hQ k
  have := hB.noeth
  have := hB.isDomain
  have := hB.complete
  obtain ⟨O, _, _, _, f, hmaxO, hcO, hres, hkill⟩ := exists_cohenRing_of_frobeniusLiftBase hB
  have := hcO
  have : Q.IsPrime := hQ.1
  set q := Q.comap (MvPolynomial.C : Λ →+* MvPolynomial (Fin N) Λ) with hq
  have hd : ringKrullDim (Λ ⧸ q) ≤ 1 :=
    ((invertPJacobsonAndDimLeOne_of_puncturedSpectrumJacobson p puncturedSpectrumJacobson) Λ κ red e m s t φ hB N).2 Q hQ
  have hpq : (p : Λ ⧸ q) ≠ 0 := by
    rw [Ne, ← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem, hq,
      Ideal.mem_comap, map_natCast]
    exact hQ.2.1
  have hpO : (p : O) ≠ 0 := by
    intro h
    apply IsDiscreteValuationRing.not_a_field O
    rw [hmaxO, h, Ideal.span_singleton_eq_bot]
  have hcf : HasContentFactorization O := hasContentFactorization_of_maximalIdeal_eq_span p hmaxO hpO
  obtain ⟨m', Φ, hΦs, hΦC⟩ := exists_surjective_comp_C_eq f hres
  let φ' : MvPowerSeries (Fin m') O →+* Λ ⧸ q := (Ideal.Quotient.mk q).comp Φ
  have hφC : φ'.comp MvPowerSeries.C = (Ideal.Quotient.mk q).comp f :=
    RingHom.ext fun r => by simp [φ', hΦC]
  have hinjq : Function.Injective ((Ideal.Quotient.mk q).comp f) :=
    injective_of_maximalIdeal_eq_span_natCast p hmaxO _ hpq
  have hfinq : ((Ideal.Quotient.mk q).comp f).Finite := by
    rw [← hφC]
    exact finite_comp_C_of_ringKrullDim_le_one O hcf m' (Λ ⧸ q) φ' (Ideal.Quotient.mk_surjective.comp hΦs)
      (by rw [hφC]; exact hinjq) hd
  let ι : Λ ⧸ q →+* MvPolynomial (Fin N) Λ ⧸ Q := Ideal.quotientMap Q MvPolynomial.C le_rfl
  have hι : ι.FiniteType := by
    have h1 : (ι.comp (Ideal.Quotient.mk q)).FiniteType := by
      rw [show ι.comp (Ideal.Quotient.mk q) = (Ideal.Quotient.mk Q).comp MvPolynomial.C from
        RingHom.ext fun _ => rfl]
      exact (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
        (RingHom.finiteType_algebraMap.2 inferInstance)
    exact RingHom.FiniteType.of_comp_finiteType h1
  let gO : O →+* MvPolynomial (Fin N) Λ ⧸ Q := ι.comp ((Ideal.Quotient.mk q).comp f)
  let gF := (algebraMap _ (FractionRing (MvPolynomial (Fin N) Λ ⧸ Q))).comp gO
  have hpR : (p : MvPolynomial (Fin N) Λ ⧸ Q) ≠ 0 := by
    rw [Ne, ← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hQ.2.1
  have hgFinj : Function.Injective gF :=
    (IsFractionRing.injective _ _).comp (injective_of_maximalIdeal_eq_span_natCast p hmaxO gO hpR)
  have hdiv : ∀ r : MvPolynomial (Fin N) Λ ⧸ Q, r ≠ 0 →
      ∃ (n : ℕ) (b : MvPolynomial (Fin N) Λ ⧸ Q),
        (p : MvPolynomial (Fin N) Λ ⧸ Q) ^ n = r * b := by
    intro r hr
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hr' : r ∉ Q := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.2 h)
    obtain ⟨n, b, hnb⟩ := exists_pow_sub_mul_mem p hQ.2.2 r hr'
    refine ⟨n, Ideal.Quotient.mk Q b, ?_⟩
    rw [← map_natCast (Ideal.Quotient.mk Q), ← map_pow, ← map_mul, Ideal.Quotient.eq]
    exact hnb
  have hgFft : gF.FiniteType :=
    (finiteType_algebraMap_fractionRing_of_dvd_pow _ hpR hdiv).comp (hι.comp hfinq.finiteType)
  have : CharZero O :=
    (RingHom.charZero_iff (injective_of_maximalIdeal_eq_span_natCast p hmaxO f hB.p_ne_zero)).2 hB.charZero
  let ρ : MvPolynomial (Fin N) Λ →+* FractionRing (MvPolynomial (Fin N) Λ ⧸ Q) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk Q)
  obtain ⟨P0, h0, h1⟩ := exists_polynomial_eval_eq_zero_derivative_ne_zero gF hgFinj hgFft (ρ (parameterVariableCoordinates t N k))
  have key : ∀ P : Polynomial O,
      ρ (Polynomial.aeval (parameterVariableCoordinates t N k) (P.map f)) = P.eval₂ gF (ρ (parameterVariableCoordinates t N k)) := by
    intro P
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    rfl
  have hρ : ∀ x, ρ x = 0 → x ∈ Q := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.1
      ((IsFractionRing.injective (MvPolynomial (Fin N) Λ ⧸ Q)
        (FractionRing (MvPolynomial (Fin N) Λ ⧸ Q)))
        (by rw [map_zero]; exact hx))
  refine ⟨P0.map f, fun n i => ?_, hρ _ (by rw [key, h0]), fun hmem => h1 ?_⟩
  · rw [Polynomial.coeff_map]
    refine hkill _ (fun j => ?_) _
    have h := hD (Fin.natAdd e i) (Fin.castAdd m j)
    rw [Fin.append_left] at h
    rw [h, if_neg]
    intro hij
    have := congrArg Fin.val hij
    simp at this
    omega
  · rw [← key, ← Polynomial.derivative_map]
    show algebraMap _ _ (Ideal.Quotient.mk Q _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]

theorem existsLocalCoordinatesAtClosedPoint (p : ℕ) [Fact p.Prime] : ExistsLocalCoordinatesAtClosedPoint.{u} p := existsLocalCoordinatesAtClosedPoint_of_separablePolynomial p (existsSeparablePolynomialAtClosedPoint p)

theorem existsJacobianMinorNotMemOfPNotMem_of_regularLocusOpenOfBase (p : ℕ) [Fact p.Prime] (hR : RegularLocusOpenOfBase.{u} p) :
    ExistsJacobianMinorNotMemOfPNotMem.{u} p :=
  existsJacobianMinorNotMemOfPNotMem_of_separablePolynomial p puncturedSpectrumJacobson (existsSeparablePolynomialAtClosedPoint p) hR

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
