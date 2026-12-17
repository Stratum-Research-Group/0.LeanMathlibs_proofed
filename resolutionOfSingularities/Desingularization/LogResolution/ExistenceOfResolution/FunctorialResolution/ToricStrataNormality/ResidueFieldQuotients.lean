import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Truncation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ResidueFieldQuotients
open AddMonoidAlgebra

universe u

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField (p : ℕ) [Fact p.Prime] : Type u := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p ⧸ Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.span_prime_isMaximal (p : ℕ) [Fact p.Prime] : (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)}).IsMaximal := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span]; infer_instance

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.instFieldPrimeResidueField (p : ℕ) [Fact p.Prime] : Field (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) := Ideal.Quotient.field _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.primeResidueField_natCast_p (p : ℕ) [Fact p.Prime] : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)})), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.primeResidueField_algebraMap_surjective (p : ℕ) [Fact p.Prime] : Function.Surjective (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p)) :=
  Ideal.Quotient.mk_surjective

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K}
  (P : Ideal R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.residueFieldToQuotient (hpP : ((p : ℕ) : R) ∈ P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p →+* R ⧸ P :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk P).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) R)) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_natCast, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hpP, mul_zero])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomialToQuotient {r : ℕ} (e : Fin r → Kˣ) (F : AddSubmonoid (Fin r → ℤ)) (hFR : ∀ q ∈ F, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R) :
    Multiplicative F →* R ⧸ P where
  toFun f := Ideal.Quotient.mk P ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (Multiplicative.toAdd f : F), hFR _ (Multiplicative.toAdd f).2⟩
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk P)]
    congr 1
    exact Subtype.ext (by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial])
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (((Multiplicative.toAdd a : F) : Fin r → ℤ) + (Multiplicative.toAdd b : F)) = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.polynomialToQuotient (hpP : ((p : ℕ) : R) ∈ P) {r : ℕ} (e : Fin r → Kˣ) (F : AddSubmonoid (Fin r → ℤ))
    (hFR : ∀ q ∈ F, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R) {c : ℕ} (y : Fin c → R) :
    MvPolynomial (Fin c) (AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) F) →+* R ⧸ P :=
  MvPolynomial.eval₂Hom (liftNCRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.residueFieldToQuotient p P hpP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomialToQuotient p P e F hFR) (fun _ _ => Commute.all _ _))
    (fun i => Ideal.Quotient.mk P (y i))

end

end

section

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P0 : Ideal A) [hP0 : P0.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartMap_mem (s : T.S) : T.σ s ∈ A := by
  show T.σ s ∈ (A : Set K); rw [← T.range]; exact ⟨s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_chartMap_eq {a : K} (ha : a ∈ A) : ∃ s : T.S, T.σ s = a := by
  have : a ∈ Set.range T.σ := by rw [T.range]; exact ha
  exact this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom : T.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 :=
  T.σ.codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0).toSubsemiring (fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartMap_mem p T s))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.coe_chartLocalHom (s : T.S) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 s : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) : K) = T.σ s := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.isUnit_of_isUnitIn {R : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {x : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K)) : IsUnit x := by
  have h1 : x * ⟨(x : K)⁻¹, h.2.2⟩ = 1 := Subtype.ext (by
    show (x : K) * (x : K)⁻¹ = 1; exact mul_inv_cancel₀ h.2.1)
  exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_fraction_chartLocalHom (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) : ∃ a b : T.S, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 b) ∧ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 a := by
  obtain ⟨a, b, hb, hx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hP0).1 x.2
  obtain ⟨sa, hsa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_chartMap_eq p T a.2
  obtain ⟨sb, hsb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_chartMap_eq p T b.2
  refine ⟨sa, sb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.isUnit_of_isUnitIn p ?_, Subtype.ext ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.coe_chartLocalHom, hsb]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hb
  · show (x : K) * T.σ sb = T.σ sa
    rw [hx, hsa, hsb]
    exact div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_span_of_chartLocalHom_eq_zero {s : T.S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 s = 0) : s ∈ Ideal.span {((p : ℕ) : T.S) - T.G} := by
  rw [← T.ker, RingHom.mem_ker]
  exact congrArg Subtype.val h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := ⟨P0, hP0, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_monomial (q : Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (algebraMap _ T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c q)) =
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) q q.2⟩ := Subtype.ext (T.σmono q)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_variable (i : Fin T.c) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S (MvPolynomial.X i)) =
    ⟨T.y i, by rw [← T.σy i]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartMap_mem p T _)⟩ := Subtype.ext (T.σy i)

variable (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)) [hP : P.IsPrime]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime : AddSubmonoid (Fin r → ℤ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) e Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0)) P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.interior_not_mem_localFaceOfPrime (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P)
    (q : Q) (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q (q : Fin r → ℤ)) :
    (q : Fin r → ℤ) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.interior_not_mem_faceOfPrime T.αint.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff T.αint.1).2 hαP) hq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chart_equation_mem_of_boundary_mem (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 T.G ∈ P := by
  have h : Ideal.span {s : T.S | ∃ q : Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q (q : Fin r → ℤ) ∧
      s = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c q)} ≤ P.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0) := by
    rw [Ideal.span_le]
    rintro s ⟨q, hq, rfl⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 _ ∈ P
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_monomial]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff q.2).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.interior_not_mem_localFaceOfPrime p T P0 P hαP q hq)
  exact h T.Gint

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.prime_mem_of_boundary_mem (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P) :
    ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P := by
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (((p : ℕ) : T.S) - T.G) = 0 := by
    apply Subtype.ext
    show T.σ _ = 0
    rw [← RingHom.mem_ker, T.ker]; exact Ideal.subset_span rfl
  rw [map_sub, sub_eq_zero, map_natCast] at h0
  rw [h0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chart_equation_mem_of_boundary_mem p T P0 P hαP

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ResidueFieldQuotients
