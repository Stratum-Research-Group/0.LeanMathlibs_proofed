import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DerivationDeterminant
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CoefficientDerivations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.CotangentIndependence

universe u

variable (p : ℕ) [Fact p.Prime]

theorem derivativeRowDerivation_parameterVariableCoordinates {Λ : Type u} [CommRing Λ] {e m N : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}
    {D : Fin (e + m) → Derivation ℤ Λ Λ} (hD : IsDualToCoordinates s t D) (a k : Fin (m + N)) :
    derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a (parameterVariableCoordinates t N k) = if a = k then 1 else 0 := by
  classical
  have hne : ∀ (i : Fin m) (j : Fin N), (Fin.castAdd N i : Fin (m + N)) ≠ Fin.natAdd m j := fun i j h => by
    rw [Fin.ext_iff] at h; simp at h; omega
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;> refine Fin.addCases (fun i' => ?_) (fun j' => ?_) k
  · simp only [derivativeRowDerivation, parameterVariableCoordinates, Fin.append_left, coeffDerivation_apply, coeffDerivative_C]
    have := hD (Fin.natAdd e i) (Fin.natAdd e i')
    rw [Fin.append_right] at this
    rw [this]
    by_cases h : i = i'
    · subst h; simp
    · have h1 : Fin.natAdd e i ≠ Fin.natAdd e i' := fun h2 => h ((Fin.natAdd_inj _).1 h2)
      have h2 : (Fin.castAdd N i : Fin (m + N)) ≠ Fin.castAdd N i' := fun h3 => h (Fin.castAdd_inj.1 h3)
      simp [h1, h2]
  · simp only [derivativeRowDerivation, parameterVariableCoordinates, Fin.append_left, Fin.append_right, coeffDerivation_apply, coeffDerivative_X]
    simp [hne i j']
  · simp only [derivativeRowDerivation, parameterVariableCoordinates, Fin.append_left, Fin.append_right]
    simp [(hne i' j).symm]
  · simp only [derivativeRowDerivation, parameterVariableCoordinates, Fin.append_right]
    by_cases h : j = j'
    · subst h; simp [pderiv_X]
    · have h2 : (Fin.natAdd m j : Fin (m + N)) ≠ Fin.natAdd m j' := fun h3 => h ((Fin.natAdd_inj _).1 h3)
      simp [pderiv_X, h2, Ne.symm h]

theorem derivation_aeval_mvPolynomial {Λ : Type u} [CommRing Λ] {N : ℕ}
    (δ : Derivation ℤ (MvPolynomial (Fin N) Λ) (MvPolynomial (Fin N) Λ)) (z : MvPolynomial (Fin N) Λ)
    (P : Polynomial Λ) (hc : ∀ n, δ (C (P.coeff n)) = 0) :
    δ (Polynomial.aeval z P) = Polynomial.aeval z (Polynomial.derivative P) * δ z := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, Polynomial.derivative_C_mul_X_pow, Finset.sum_mul, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.algebraMap_eq, hc, smul_zero,
    add_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [nsmul_eq_mul, map_natCast]
  ring

theorem existsLocalCoordinatesAtClosedPoint_of_separablePolynomial (hC : ExistsSeparablePolynomialAtClosedPoint.{u} p) : ExistsLocalCoordinatesAtClosedPoint.{u} p := by
  intro Λ κ _ _ _ _ red e m s t φ hB D hD N Q hQ
  classical
  have := hB.noeth
  have : IsRegularLocalRing Λ := isRegularLocalRing_of_frobeniusLiftBase hB
  have : IsRegularRing Λ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ
  have hQp : Q.IsPrime := hQ.1
  choose P hPc hPQ hPd using hC Λ κ red e m s t φ hB D hD N Q hQ
  let x : Fin (m + N) → MvPolynomial (Fin N) Λ := fun k => Polynomial.aeval (parameterVariableCoordinates t N k) (P k)
  have hxQ : ∀ k, x k ∈ Q := hPQ
  have hrow : ∀ a k, derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a (x k) =
      if a = k then Polynomial.aeval (parameterVariableCoordinates t N k) (Polynomial.derivative (P k)) else 0 := by
    intro a k
    show derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a
      (Polynomial.aeval (parameterVariableCoordinates t N k) (P k)) = _
    have hc : ∀ n, derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a
        (C ((P k).coeff n)) = 0 := by
      intro n
      refine Fin.addCases (fun i => ?_) (fun j => ?_) a
      · simp only [derivativeRowDerivation, Fin.append_left, coeffDerivation_apply, coeffDerivative_C, hPc k n i, map_zero]
      · simp [derivativeRowDerivation, Fin.append_right]
    have h1 := derivation_aeval_mvPolynomial (derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a) (parameterVariableCoordinates t N k) (P k) hc
    refine h1.trans ?_
    rw [derivativeRowDerivation_parameterVariableCoordinates hD]
    split_ifs <;> simp
  have hdiag : (Matrix.of fun a k => derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a (x k)) =
      Matrix.diagonal (fun k => Polynomial.aeval (parameterVariableCoordinates t N k) (Polynomial.derivative (P k))) := by
    ext a k
    rw [Matrix.of_apply, hrow, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  have hdet : (Matrix.of fun a k => derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a (x k)).det ∉ Q := by
    rw [hdiag, Matrix.det_diagonal]
    exact Q.primeCompl.prod_mem fun k _ => hPd k
  have hind := forall_mem_of_det_derivation_notMem Q x hxQ _ hdet
  have hLI := linearIndependent_cotangentClass_of_forall_mem Q x hxQ hind
  have hfin : Module.finrank (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q)) ≤
      m + N := by
    have hreg : IsRegularLocalRing (Localization.AtPrime Q) := inferInstance
    have h1 := hreg.spanFinrank_maximalIdeal
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q,
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1
    have h2 := height_le_of_natCast_notMem hB Q hQ.2.1
    have h3 : (Module.finrank (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q)) : ℕ∞)
        = Q.height := by exact_mod_cast h1
    rw [← h3] at h2
    exact_mod_cast h2
  have hcard : Fintype.card (Fin (m + N)) =
      Module.finrank (ResidueField (Localization.AtPrime Q)) (CotangentSpace (Localization.AtPrime Q)) :=
    le_antisymm hLI.fintype_card_le_finrank (by rw [Fintype.card_fin]; exact hfin)
  have hS := hLI.span_eq_top_of_card_eq_finrank' hcard
  have hspan := span_eq_maximalIdeal_of_span_toCotangent_eq_top (fun k => (⟨algebraMap _ (Localization.AtPrime Q) (x k), algebraMap_mem_maximalIdeal Q _ (hxQ k)⟩ :
    maximalIdeal (Localization.AtPrime Q))) hS
  obtain ⟨h, hhQ, hgen⟩ := exists_notMem_forall_mul_mem Q (Ideal.span (Set.range x)) (by
    intro q hq
    have hq1 : algebraMap _ (Localization.AtPrime Q) q ∈ (Ideal.span (Set.range x)).map (algebraMap _ _) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have e : (Set.range fun k => ((⟨algebraMap _ (Localization.AtPrime Q) (x k), algebraMap_mem_maximalIdeal Q _ (hxQ k)⟩ :
          maximalIdeal (Localization.AtPrime Q)) : Localization.AtPrime Q)) =
          Set.range (algebraMap _ (Localization.AtPrime Q) ∘ x) := rfl
      rw [← e, hspan]; exact algebraMap_mem_maximalIdeal Q q hq
    obtain ⟨⟨y, u⟩, hy⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl _).1 hq1
    rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl] at hy
    obtain ⟨d, hd⟩ := hy
    refine ⟨d * u, Q.primeCompl.mul_mem d.2 u.2, ?_⟩
    have : (d : MvPolynomial (Fin N) Λ) * u * q = d * y := by rw [← hd]; ring
    rw [this]; exact Ideal.mul_mem_left _ _ y.2)
  refine ⟨x, h, hxQ, hhQ, hgen, ?_⟩
  have e : jacobianMinor (fun i : Fin m => D (Fin.natAdd e i)) x id =
      (Matrix.of fun a k => derivativeRowDerivation (N := N) (fun i : Fin m => D (Fin.natAdd e i)) a (x k)).det := by
    rw [jacobianMinor]
    congr 1
    ext a k
    simp [derivativeRowDerivation_apply]
  rw [e]; exact hdet

theorem existsJacobianMinorNotMemOfPNotMem_of_separablePolynomial (hJ : PuncturedSpectrumJacobson.{u}) (hC : ExistsSeparablePolynomialAtClosedPoint.{u} p) (hR : RegularLocusOpenOfBase.{u} p) :
    ExistsJacobianMinorNotMemOfPNotMem.{u} p :=
  existsJacobianMinorNotMemOfPNotMem_of_localCoordinates p hJ (existsLocalCoordinatesAtClosedPoint_of_separablePolynomial p hC) hR

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
