import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.GlobalDimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.GenericFibreHeights
universe u

section

open MvPolynomial

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_algebraMap_mul_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {y : A} (c x : R) (hc : c ≠ 0)
    (h : algebraMap R A c * y = algebraMap R A x) : IsAlgebraic R y := by
  refine ⟨Polynomial.C c * Polynomial.X - Polynomial.C x, fun h0 => hc ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h0
    simpa [Polynomial.coeff_C] using this
  · simp [h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic_of_faithfulSMul (B C : Type u) [CommRing B] [CommRing C] [NoZeroDivisors C] [Algebra B C]
    [FaithfulSMul ℤ B] [FaithfulSMul B C] [Algebra.IsAlgebraic B C] :
    Algebra.trdeg ℤ C = Algebra.trdeg ℤ B := by
  have := trdeg_add_eq ℤ B (A := C)
  rw [trdeg_eq_zero (R := B) (A := C), add_zero] at this
  exact this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra (A : Type*) [CommRing A] (i j : Algebra ℤ A) :
    @Algebra.trdeg ℤ A _ _ i = @Algebra.trdeg ℤ A _ _ j := by
  cases Subsingleton.elim i j; rfl

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.height_add_trdeg_eq_card_of_C_not_mem {D : Type u} [CommRing D] [IsDomain D] [FaithfulSMul ℤ D] [Algebra.IsAlgebraic ℤ D]
    {σ : Type} [Fintype σ] (q : Ideal (MvPolynomial σ D)) [hqp : q.IsPrime]
    (hq : ∀ c : D, c ≠ 0 → MvPolynomial.C c ∉ q) :
    ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg ℤ q.ResidueField = d ∧ h + d = Fintype.card σ := by
  set K := FractionRing D
  set M : Submonoid (MvPolynomial σ D) := (nonZeroDivisors D).map (C (σ := σ)) with hM
  have hloc : IsLocalization M (MvPolynomial σ K) := MvPolynomial.isLocalization _ _
  have hdis : Disjoint (M : Set (MvPolynomial σ D)) (q : Set (MvPolynomial σ D)) := by
    rw [Set.disjoint_left]; rintro _ ⟨c, hc, rfl⟩ hcq
    exact hq c (nonZeroDivisors.ne_zero hc) hcq
  set q' := q.map (algebraMap (MvPolynomial σ D) (MvPolynomial σ K)) with hq'def
  have hq' : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M _ q hqp hdis
  have hht : q'.height = q.height := IsLocalization.height_map_of_disjoint M q hdis
  obtain ⟨h, d, hh, hd, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GlobalDimensionFormula.dimension_formula K (MvPolynomial σ K) (Fintype.card σ)
    (by rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, MvPolynomial.trdeg_of_isDomain]; simp) q' hq'
  refine ⟨h, d, hht ▸ hh, ?_, hs⟩
  have : IsDomain (MvPolynomial σ D ⧸ q) := Ideal.Quotient.isDomain q
  have : IsDomain (MvPolynomial σ K ⧸ q') := Ideal.Quotient.isDomain q'
  rw [_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing] at hd
  have hinjD : Function.Injective (algebraMap D (MvPolynomial σ D ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra h0
    apply hq c h0
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hc
  have hinj0 : Function.Injective (algebraMap ℤ (MvPolynomial σ D ⧸ q)) := by
    have e : algebraMap ℤ (MvPolynomial σ D ⧸ q) = (algebraMap D (MvPolynomial σ D ⧸ q)).comp (algebraMap ℤ D) :=
      RingHom.ext_int _ _
    rw [e]
    exact hinjD.comp (FaithfulSMul.algebraMap_injective ℤ D)
  have : FaithfulSMul ℤ (MvPolynomial σ D ⧸ q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj0
  have hcomap : q'.comap (algebraMap (MvPolynomial σ D) (MvPolynomial σ K)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint M _ hqp hdis
  have : FaithfulSMul (MvPolynomial σ D ⧸ q) (MvPolynomial σ K ⧸ q') := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]
    exact hx
  have : Algebra.IsAlgebraic (MvPolynomial σ D ⧸ q) (MvPolynomial σ K ⧸ q') := by
    constructor
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalization.mk'_surjective M z
    obtain ⟨c, hc, hcm⟩ := m.2
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_algebraMap_mul_eq (Ideal.Quotient.mk q (m : MvPolynomial σ D)) (Ideal.Quotient.mk q x) ?_ ?_
    · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← hcm]
      exact hq c (nonZeroDivisors.ne_zero hc)
    · rw [Ideal.Quotient.algebraMap_quotient_map_quotient, Ideal.Quotient.algebraMap_quotient_map_quotient,
        ← map_mul, IsLocalization.mk'_spec']
  have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic_of_faithfulSMul (MvPolynomial σ D ⧸ q) (MvPolynomial σ K ⧸ q')
  have : @FaithfulSMul ℤ K Algebra.toSMul := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq ℤ D K]
    exact (IsFractionRing.injective D K).comp (FaithfulSMul.algebraMap_injective ℤ D))
  have : Algebra.IsAlgebraic D K := IsLocalization.isAlgebraic K (nonZeroDivisors D)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ D K
  have : FaithfulSMul K (MvPolynomial σ K ⧸ q') :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap K (MvPolynomial σ K ⧸ q')).injective
  have e2 := trdeg_add_eq ℤ K (A := MvPolynomial σ K ⧸ q')
  rw [trdeg_eq_zero (R := ℤ) (A := K), zero_add, hd] at e2
  have : Algebra.IsAlgebraic (MvPolynomial σ D ⧸ q) q.ResidueField :=
    IsLocalization.isAlgebraic q.ResidueField (nonZeroDivisors (MvPolynomial σ D ⧸ q))
  have e3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic_of_faithfulSMul (MvPolynomial σ D ⧸ q) q.ResidueField
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra _ _ _).trans (e3.trans (e1.symm.trans ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_independent_of_algebra _ _ _).trans e2.symm)))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.GenericFibreHeights
