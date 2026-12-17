import Foliation.Curves.GlobalStep.DerivationValuationBound

namespace Foliation.Curves.GlobalStep
open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace DivisorialValuationCoordinates

variable (D : DivisorialValuationCoordinates k K)

def coordinatePolynomials : Subalgebra k K := Algebra.adjoin k (Set.range D.coordinates)

theorem aeval_mem_coordinatePolynomials (P : MvPolynomial (Fin (D.n + 1)) k) : aeval D.coordinates P ∈ D.coordinatePolynomials := by
  show _ ∈ Algebra.adjoin k _
  rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

theorem s_mem_coordinatePolynomials : D.s ∈ D.coordinatePolynomials := Algebra.subset_adjoin ⟨0, rfl⟩

theorem coordinatePolynomials_le_coordinateField : D.coordinatePolynomials ≤ D.coordinateField.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k _

theorem coordinatePolynomials_le_coordinateValuationRing : D.coordinatePolynomials ≤ D.coordinateValuationRing := by
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  exact D.mem_coordinateValuationRing_of_mem _ (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩) (D.val_coordinates_nonneg i)

instance instIsNoetherianRingCoordinatePolynomials : IsNoetherianRing D.coordinatePolynomials :=
  isNoetherianRing_of_ringEquiv _ D.algebraicIndependent_coordinates.aevalEquiv.toRingEquiv

instance instUniqueFactorizationMonoidCoordinatePolynomials : UniqueFactorizationMonoid D.coordinatePolynomials :=
  D.algebraicIndependent_coordinates.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance

instance algebraCoordinatePolynomialsCoordinateField : Algebra D.coordinatePolynomials D.coordinateField := (Subalgebra.inclusion D.coordinatePolynomials_le_coordinateField).toRingHom.toAlgebra

instance instIsScalarTowerCoordinatePolynomialsCoordinateField : IsScalarTower D.coordinatePolynomials D.coordinateField K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance instFaithfulSMulCoordinatePolynomialsCoordinateField : FaithfulSMul D.coordinatePolynomials D.coordinateField :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun a b h => Subtype.ext (show (a : K) = b from congrArg (fun w : D.coordinateField => (w : K)) h))

instance isFractionRing_coordinatePolynomials : IsFractionRing D.coordinatePolynomials D.coordinateField := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨r, hr, t, ht, hx⟩ := IntermediateField.mem_adjoin_iff_div.mp x.2
  exact ⟨⟨r, hr⟩, ⟨t, ht⟩, Subtype.ext (by rw [hx]; rfl)⟩

instance algebraCoordinatePolynomialsValuationRing : Algebra D.coordinatePolynomials D.coordinateValuationRing := (Subalgebra.inclusion D.coordinatePolynomials_le_coordinateValuationRing).toRingHom.toAlgebra

instance instIsScalarTowerCoordinatePolynomialsValuationRing : IsScalarTower D.coordinatePolynomials D.coordinateValuationRing K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def unitValuePolynomials : Submonoid D.coordinatePolynomials where
  carrier := {p | D.μ (p : K) = 0}
  one_mem' := by show D.μ 1 = 0; simp
  mul_mem' {a b} ha hb := by
    show D.μ ((a : K) * b) = 0
    rw [D.μ.map_mul]; rw [show D.μ (a : K) = 0 from ha, show D.μ (b : K) = 0 from hb, add_zero]

instance isLocalization_coordinateValuationRing : IsLocalization D.unitValuePolynomials D.coordinateValuationRing where
  map_units y := (valSubalgebra_isUnit_iff_val_eq_zero D.μ D.coordinateField D.coordinateValuationRing D.mem_coordinateValuationRing _).mpr y.2
  surj z := by
    by_cases hz : (z : K) = 0
    · exact ⟨(0, 1), Subtype.ext (by simp [hz])⟩
    obtain ⟨hzF, hzμ⟩ := (D.mem_coordinateValuationRing _).mp z.2
    obtain ⟨e, P, T, hP, hT, he⟩ := D.eq_zpow_mul_div_of_mem_coordinateField z hzF hz
    have he0 : 0 ≤ e := by
      rw [he, D.μ.map_mul, D.μ.map_div, hP, hT, sub_zero, add_zero, val_zpow_of_val_eq_one D.μ D.s D.val_s_eq_one] at hzμ
      exact_mod_cast hzμ
    lift e to ℕ using he0 with m
    refine ⟨(⟨D.s ^ m * aeval D.coordinates P, mul_mem (pow_mem D.s_mem_coordinatePolynomials m) (D.aeval_mem_coordinatePolynomials P)⟩,
      ⟨⟨aeval D.coordinates T, D.aeval_mem_coordinatePolynomials T⟩, hT⟩), Subtype.ext ?_⟩
    show (z : K) * aeval D.coordinates T = D.s ^ m * aeval D.coordinates P
    have hT0 := D.ne_zero_of_val_eq_zero hT
    rw [he, zpow_natCast]; field_simp
  exists_of_eq {x y} h := ⟨1, by
    have : (x : K) = y := congrArg (fun w : D.coordinateValuationRing => (w : K)) h
    rw [Subtype.ext this]⟩

def coordinateIntegralClosure : Subalgebra k K := (integralClosure D.coordinatePolynomials K).restrictScalars k

theorem mem_coordinateIntegralClosure (x : K) : x ∈ D.coordinateIntegralClosure ↔ IsIntegral D.coordinatePolynomials x := Iff.rfl

theorem val_nonneg_of_mem_coordinateIntegralClosure (x : K) (hx : x ∈ D.coordinateIntegralClosure) : 0 ≤ D.μ x :=
  D.val_nonneg_of_isIntegral x (IsIntegral.tower_top (A := D.coordinateValuationRing) hx)

theorem coordinatePolynomials_le_coordinateIntegralClosure : D.coordinatePolynomials ≤ D.coordinateIntegralClosure := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : D.coordinatePolynomials))

variable [CharZero k] [FiniteDimensional D.coordinateField K]

theorem exists_unitValue_mul_mem_coordinateIntegralClosure (b : D.valuationRingIntegralClosure) : ∃ m : K, m ∈ D.coordinatePolynomials ∧ D.μ m = 0 ∧ m * b ∈ D.coordinateIntegralClosure := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization D.unitValuePolynomials (Rₘ := D.coordinateValuationRing)
    (b : K) b.2
  exact ⟨(m : D.coordinatePolynomials), (m : D.coordinatePolynomials).2, m.2, hm⟩

theorem exists_div_unitValue_of_val_nonneg (x : K) (hx : 0 ≤ D.μ x) :
    ∃ a b : K, a ∈ D.coordinateIntegralClosure ∧ b ∈ D.coordinateIntegralClosure ∧ D.μ b = 0 ∧ x = a / b := by
  obtain ⟨b, c, hc, rfl⟩ := D.exists_div_valuationRingIntegralClosure_of_val_nonneg x hx
  obtain ⟨m1, hm1P, hm1, hb1⟩ := D.exists_unitValue_mul_mem_coordinateIntegralClosure b
  obtain ⟨m2, hm2P, hm2, hc2⟩ := D.exists_unitValue_mul_mem_coordinateIntegralClosure c
  refine ⟨m2 * (m1 * b), m1 * (m2 * c), mul_mem (D.coordinatePolynomials_le_coordinateIntegralClosure hm2P) hb1,
    mul_mem (D.coordinatePolynomials_le_coordinateIntegralClosure hm1P) hc2, by rw [D.μ.map_mul, D.μ.map_mul, hm1, hm2, hc]; simp, ?_⟩
  have h1 := D.ne_zero_of_val_eq_zero hm1
  have h2 := D.ne_zero_of_val_eq_zero hm2
  have h3 := D.ne_zero_of_val_eq_zero hc
  field_simp

theorem exists_div_of_mem_coordinateIntegralClosure (x : K) : ∃ a ∈ D.coordinateIntegralClosure, ∃ b ∈ D.coordinateIntegralClosure, b ≠ 0 ∧ x = a / b := by
  have halg : IsAlgebraic D.coordinateField x := Algebra.IsAlgebraic.isAlgebraic x
  rw [← IsFractionRing.isAlgebraic_iff D.coordinatePolynomials D.coordinateField K] at halg
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  have hyK : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  refine ⟨y * x, hy, y, D.coordinatePolynomials_le_coordinateIntegralClosure y.2, hyK, ?_⟩
  field_simp

theorem coordinateIntegralClosure_fg : D.coordinateIntegralClosure.FG := by
  let R := D.coordinatePolynomials
  let C := integralClosure R K
  letI : CommRing R := R.toCommRing
  letI : CommRing C := C.toCommRing
  letI aRC : Algebra R C := C.algebra
  letI aCK : Algebra C K := C.toAlgebra
  letI aRK : Algebra R K := R.toAlgebra
  letI : SMul R C := aRC.toSMul
  letI : Module R C := aRC.toModule
  letI : @IsScalarTower R C K aRC.toSMul aCK.toSMul aRK.toSMul :=
    @IsScalarTower.of_algebraMap_eq R C K R.toCommSemiring C.toCommSemiring inferInstance
      aRC aCK aRK (fun _ => rfl)
  letI : IsIntegralClosure C R K := integralClosure.isIntegralClosure R K
  have : Module.Finite R C := IsIntegralClosure.finite R D.coordinateField K C
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D.coordinatePolynomials) (M := integralClosure D.coordinatePolynomials K)
  classical
  let T : Finset K := Finset.univ.image D.coordinates ∪ S.image (fun b : integralClosure D.coordinatePolynomials K => (b : K))
  refine ⟨T, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
      exact D.coordinatePolynomials_le_coordinateIntegralClosure (Algebra.subset_adjoin ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp h
      exact b.2
  · intro x hx
    have hP0 : D.coordinatePolynomials ≤ (Algebra.adjoin k (T : Set K)) :=
      Algebra.adjoin_mono (fun w hw => by
        obtain ⟨i, rfl⟩ := hw
        exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    have key : ∀ b : integralClosure D.coordinatePolynomials K, b ∈ Submodule.span D.coordinatePolynomials (S : Set _) →
        (b : K) ∈ Algebra.adjoin k (T : Set K) := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        exact Algebra.subset_adjoin
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)))
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul r b _ hb =>
        have : ((r • b : integralClosure D.coordinatePolynomials K) : K) = (r : K) * b := rfl
        rw [this]; exact mul_mem (hP0 r.2) hb
    exact key ⟨x, hx⟩ (hS ▸ Submodule.mem_top)

instance isIntegrallyClosed_coordinateIntegralClosure : IsIntegrallyClosed D.coordinateIntegralClosure :=
  integralClosure.isIntegrallyClosedOfFiniteExtension (R := D.coordinatePolynomials) D.coordinateField

end DivisorialValuationCoordinates

end Foliation.Curves.GlobalStep
