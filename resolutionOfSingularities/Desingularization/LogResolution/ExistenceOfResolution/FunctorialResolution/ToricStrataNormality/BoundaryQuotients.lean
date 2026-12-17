import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.EtalePresentations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.HeightOnePrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ResidueFieldQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.SaturatedMonoidAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.Truncation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.BoundaryQuotients
open AddMonoidAlgebra

universe u

section

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P0 : Ideal A) [hP0 : P0.IsPrime] (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)) [hP : P.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chart_variable_mem (i : Fin T.c) : T.y i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 := by
  rw [← T.σy i]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartMap_mem p T _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c →+* MvPolynomial (Fin T.c) (AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap (k := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (κ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_isFace T.c

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P) :
    MvPolynomial (Fin T.c) (AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P)) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.polynomialToQuotient p P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.prime_mem_of_boundary_mem p T P0 P hαP) e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P)
    (fun q hq => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_le hq)) (fun i => ⟨T.y i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chart_variable_mem p T P0 i⟩)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient : T.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P := (Ideal.Quotient.mk P).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.quotient_maps_comp_eq (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have key : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P)).comp MvPolynomial.C =
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S)).comp MvPolynomial.C := by
      apply AddMonoidAlgebra.ringHom_ext
      · intro b
        have h : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P)).comp MvPolynomial.C).comp
            (singleZeroRingHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q) =
            (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S)).comp MvPolynomial.C).comp
            (singleZeroRingHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* AddMonoidAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q) :=
          IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl (RingHom.ext_int _ _)
        exact RingHom.congr_fun h b
      · intro q
        change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c q)) =
          Ideal.Quotient.mk P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (algebraMap _ T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c q)))
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_monomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_monomial]
        by_cases hq : (q : Fin r → ℤ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_mem hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.polynomialToQuotient, MvPolynomial.eval₂Hom_C]
          rw [liftNCRingHom_single, map_one, one_mul]
          rfl
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncation_of_not_mem hq, map_zero, map_zero]
          symm
          exact Ideal.Quotient.eq_zero_iff_mem.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.not_mem_faceOfPrime_iff q.2).1 hq)
    exact RingHom.congr_fun key a
  · intro i
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P (MvPolynomial.X i)) =
      Ideal.Quotient.mk P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (algebraMap _ T.S (MvPolynomial.X i)))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_variable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.polynomialToQuotient, MvPolynomial.eval₂Hom_X']

end

end

section

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K]
  {A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ}
  (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (P0 : Ideal A) [hP0 : P0.IsPrime] (P : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)) [hP : P.IsPrime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_fraction_chartToQuotient (z : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P) : ∃ a b : T.S, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P b) ∧ z * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, b, hb, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_fraction_chartLocalHom p T P0 x
  refine ⟨a, b, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient, RingHom.comp_apply]; exact hb.map _, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationKernel : Ideal T.S :=
  Ideal.map (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S) (RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_truncationKernel (q : Q) (hq : (q : Fin r → ℤ) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.toricMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationKernel p T P0 P :=
  Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_monomial_of_not_mem _ _ _ q hq))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.span_le_truncationKernel (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P) :
    Ideal.span {((p : ℕ) : T.S) - T.G} ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationKernel p T P0 P := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  refine Ideal.sub_mem _ ?_ ?_
  · rw [← map_natCast (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Q T.c) T.S)]
    exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_natCast _ _ _ p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.primeResidueField_natCast_p p)))
  · refine (Ideal.span_le.2 ?_) T.Gint
    rintro s ⟨q, hq, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_truncationKernel p T P0 P q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.interior_not_mem_localFaceOfPrime p T P0 P hαP q hq)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_mem_truncationKernel_of_mem_span (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0)
    (hx : x ∈ Ideal.span {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 | ∃ a ∈ Q, a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a}) :
    ∃ b : T.S, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 b) ∧ ∃ t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationKernel p T P0 P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 b * x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, hqF, hxq⟩ := hx
    refine ⟨1, by rw [map_one]; exact isUnit_one, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_truncationKernel p T P0 P ⟨q, hq⟩ hqF, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom_monomial, map_one, one_mul]
    exact Subtype.ext hxq.symm
  | zero => exact ⟨1, by rw [map_one]; exact isUnit_one, 0, Ideal.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, t1, ht1, h1⟩ := hx
    obtain ⟨b2, hb2, t2, ht2, h2⟩ := hy
    refine ⟨b1 * b2, by rw [map_mul]; exact hb1.mul hb2, t1 * b2 + t2 * b1,
      Ideal.add_mem _ (Ideal.mul_mem_right _ _ ht1) (Ideal.mul_mem_right _ _ ht2), ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  | smul a x _ hx =>
    obtain ⟨b, hb, t, ht, h⟩ := hx
    obtain ⟨sa, sd, hd, had⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_fraction_chartLocalHom p T P0 a
    refine ⟨sd * b, by rw [map_mul]; exact hd.mul hb, sa * t, Ideal.mul_mem_left _ _ ht, ?_⟩
    rw [map_mul, map_mul, h, ← had, smul_eq_mul]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ker_chartToQuotient_subset (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P)
    (hspan : P = Ideal.span {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 | ∃ a ∈ Q, a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a})
    (s : T.S) (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P s = 0) : ∃ b : T.S, IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P b) ∧ b * s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationKernel p T P0 P := by
  have hsP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 s ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 hs
  have hsP' := hsP
  rw [hspan] at hsP'
  obtain ⟨b, hb, t, ht, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_mem_truncationKernel_of_mem_span p T P0 P _ hsP'
  refine ⟨b, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient, RingHom.comp_apply]; exact hb.map _, ?_⟩
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartLocalHom p T P0 (b * s - t) = 0 := by rw [map_sub, map_mul, h, sub_self]
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.span_le_truncationKernel p T P0 P hαP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mem_span_of_chartLocalHom_eq_zero p T P0 h0)
  have heq : b * s = (b * s - t) + t := by ring
  rw [heq]; exact Ideal.add_mem _ this ht

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.quotient_normal_of_boundary_prime (hαP : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.monomial_mem_localRing p T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localization_mem_localRings p P0) α T.αint.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) ∈ P)
    (hspan : P = Ideal.span {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 | ∃ a ∈ Q, a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P ∧ (x : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a}) :
    IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P) ∧ IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P) := by
  obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.mvPolynomial_monoidAlgebra_normal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.PrimeResidueField.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.localFaceOfPrime p T P0 P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_fg T.toric.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.faceOfPrime_saturated T.toric.2.1) T.c
  haveI : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0) := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitMonomial.isLocalRing_localizationAt hP0
  have hnt : Nontrivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P) := (Ideal.Quotient.isDomain P).toNontrivial
  haveI : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P0 ⧸ P) :=
    @IsLocalRing.of_surjective' _ _ _ _ _ hnt (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.isIntegrallyClosed_of_etale_presentation (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationOverBase p T P0 P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationPolynomialMap_surjective _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.primeResidueField_algebraMap_surjective p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.chartToQuotient p T P0 P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.truncationToQuotient p T P0 P hαP)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.quotient_maps_comp_eq p T P0 P hαP) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.exists_fraction_chartToQuotient p T P0 P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.ker_chartToQuotient_subset p T P0 P hαP hspan)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricStrataNormality.BoundaryQuotients
