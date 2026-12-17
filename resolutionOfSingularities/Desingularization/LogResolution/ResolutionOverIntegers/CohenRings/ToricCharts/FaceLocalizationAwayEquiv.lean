import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace MonomialFaceCharts
variable {r rb f : ℕ} (k : Type*) [CommRing k] (c : ℕ) (Q : AddSubmonoid (Fin r → ℤ))
  (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (γ : (Fin r → ℤ) →+ (Fin f → ℤ))

noncomputable def exponentEquiv (hbij : Function.Bijective (fun x => (pb x, γ x))) : (Fin r → ℤ) ≃+ (Fin rb → ℤ) × (Fin f → ℤ) :=
  AddEquiv.ofBijective (pb.prod γ) hbij

section
variable (hbij : Function.Bijective (fun x => (pb x, γ x)))
  (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b)

theorem exponentEquiv_symm_fst (z : (Fin rb → ℤ) × (Fin f → ℤ)) : pb ((exponentEquiv pb γ hbij).symm z) = z.1 :=
  congrArg Prod.fst ((exponentEquiv pb γ hbij).apply_symm_apply z)

theorem exponentEquiv_symm_snd (z : (Fin rb → ℤ) × (Fin f → ℤ)) : γ ((exponentEquiv pb γ hbij).symm z) = z.2 :=
  congrArg Prod.snd ((exponentEquiv pb γ hbij).apply_symm_apply z)

theorem exponentEquiv_symm_mk (x : Fin r → ℤ) : (exponentEquiv pb γ hbij).symm (pb x, γ x) = x :=
  (exponentEquiv pb γ hbij).symm_apply_apply x

noncomputable def imageMonoidToFaceLocalization : Multiplicative (imageMonoid Q pb) →* FaceLocalization k c Q pb where
  toFun qb := fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm ((qb.toAdd : Fin rb → ℤ), 0))
  map_one' := by
    simp only [toAdd_one, AddSubmonoid.coe_zero, Prod.mk_zero_zero, map_zero, fractionMonomial_zero]
  map_mul' a b := by
    simp only [toAdd_mul, AddSubmonoid.coe_add]
    rw [← fractionMonomial_add k c Q pb hker, ← map_add (exponentEquiv pb γ hbij).symm, Prod.mk_add_mk, add_zero]
    · rw [exponentEquiv_symm_fst]; exact (a.toAdd).2
    · rw [exponentEquiv_symm_fst]; exact (b.toAdd).2

include hker in
theorem fractionMonomial_mul_fractionMonomial_neg (v : Fin f → ℤ) : fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, v)) *
    fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, -v)) = 1 := by
  have h : (exponentEquiv pb γ hbij).symm (0, -v) = -(exponentEquiv pb γ hbij).symm (0, v) := by
    rw [← map_neg, Prod.neg_mk, neg_zero]
  rw [h]
  exact fractionMonomial_mul_neg_of_eq_zero k c Q pb hker _ (by rw [exponentEquiv_symm_fst])

noncomputable def fractionMonomialUnit : Multiplicative (Fin f → ℤ) →* (FaceLocalization k c Q pb)ˣ where
  toFun v := ⟨fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, v.toAdd)), fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, -v.toAdd)),
    fractionMonomial_mul_fractionMonomial_neg k c Q pb γ hbij hker _, by
      have := fractionMonomial_mul_fractionMonomial_neg k c Q pb γ hbij hker (-v.toAdd); rwa [neg_neg] at this⟩
  map_one' := Units.ext (by simp only [toAdd_one, Prod.mk_zero_zero, map_zero, fractionMonomial_zero, Units.val_one])
  map_mul' a b := Units.ext (by
    show fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, a.toAdd + b.toAdd)) =
      fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, a.toAdd)) * fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, b.toAdd))
    rw [← fractionMonomial_add k c Q pb hker, ← map_add (exponentEquiv pb γ hbij).symm, Prod.mk_add_mk, add_zero]
    · rw [exponentEquiv_symm_fst]; exact zero_mem _
    · rw [exponentEquiv_symm_fst]; exact zero_mem _)

theorem fractionMonomialUnit_val (v : Fin f → ℤ) : (fractionMonomialUnit k c Q pb γ hbij hker (Multiplicative.ofAdd v) : FaceLocalization k c Q pb) =
    fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, v)) := rfl

noncomputable def imagePolynomialToFaceLocalization : ImageToricPolynomialRing k c Q pb (f := f) →+* FaceLocalization k c Q pb :=
  MvPolynomial.eval₂Hom
    (AddMonoidAlgebra.liftNCRingHom ((algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb)).comp (algebraMap k (ToricPolynomialRing k Q c)))
      (imageMonoidToFaceLocalization k c Q pb γ hbij hker) (fun _ _ => Commute.all _ _))
    (Fin.append (fun i => (fractionMonomialUnit k c Q pb γ hbij hker (Multiplicative.ofAdd (Pi.single i 1)) : FaceLocalization k c Q pb))
      (fun j => algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb) (MvPolynomial.X j)))

theorem imagePolynomialToFaceLocalization_C_single (qb : imageMonoid Q pb) (b : k) : imagePolynomialToFaceLocalization k c Q pb γ hbij hker (MvPolynomial.C (AddMonoidAlgebra.single qb b)) =
    algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb) (MvPolynomial.C (AddMonoidAlgebra.single (0 : Q) b)) *
      fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm ((qb : Fin rb → ℤ), 0)) := by
  rw [imagePolynomialToFaceLocalization, MvPolynomial.eval₂Hom_C]
  exact (AddMonoidAlgebra.liftNC_single _ _ qb b).trans rfl

theorem imagePolynomialToFaceLocalization_X_castAdd (i : Fin f) : imagePolynomialToFaceLocalization k c Q pb γ hbij hker (MvPolynomial.X (Fin.castAdd c i)) =
    fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, Pi.single i 1)) := by
  rw [imagePolynomialToFaceLocalization, MvPolynomial.eval₂Hom_X', Fin.append_left, fractionMonomialUnit_val]

theorem imagePolynomialToFaceLocalization_X_natAdd (j : Fin c) : imagePolynomialToFaceLocalization k c Q pb γ hbij hker (MvPolynomial.X (Fin.natAdd f j)) =
    algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb) (MvPolynomial.X j) := by
  rw [imagePolynomialToFaceLocalization, MvPolynomial.eval₂Hom_X', Fin.append_right]

theorem isUnit_imagePolynomialToFaceLocalization_unitCoordinatesProd : IsUnit (imagePolynomialToFaceLocalization k c Q pb γ hbij hker (unitCoordinatesProd k c Q pb (f := f))) := by
  refine ⟨∏ i, fractionMonomialUnit k c Q pb γ hbij hker (Multiplicative.ofAdd (Pi.single i 1)), ?_⟩
  rw [Units.coe_prod, unitCoordinatesProd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [imagePolynomialToFaceLocalization_X_castAdd, fractionMonomialUnit_val]

noncomputable def awayToFaceLocalization : AwayUnitCoordinates k c Q pb (f := f) →+* FaceLocalization k c Q pb :=
  IsLocalization.lift (M := Submonoid.powers (unitCoordinatesProd k c Q pb (f := f))) (g := imagePolynomialToFaceLocalization k c Q pb γ hbij hker) (by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (isUnit_imagePolynomialToFaceLocalization_unitCoordinatesProd k c Q pb γ hbij hker).pow n)

noncomputable def faceLocalizationToAway : FaceLocalization k c Q pb →+* AwayUnitCoordinates k c Q pb (f := f) :=
  IsLocalization.lift (M := faceMonomials k c Q pb) (g := toAwayHom k c Q pb γ) (isUnit_toAwayHom k c Q pb γ)

theorem faceLocalizationToAway_algebraMap (z : ToricPolynomialRing k Q c) : faceLocalizationToAway k c Q pb γ (algebraMap _ (FaceLocalization k c Q pb) z) = toAwayHom k c Q pb γ z :=
  IsLocalization.lift_eq _ _

theorem awayToFaceLocalization_algebraMap (z : ImageToricPolynomialRing k c Q pb (f := f)) :
    awayToFaceLocalization k c Q pb γ hbij hker (algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) z) = imagePolynomialToFaceLocalization k c Q pb γ hbij hker z :=
  IsLocalization.lift_eq _ _

theorem toAwayHom_C_single_zero (b : k) : toAwayHom k c Q pb γ (MvPolynomial.C (AddMonoidAlgebra.single (0 : Q) b)) =
    algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.C (AddMonoidAlgebra.single (0 : imageMonoid Q pb) b)) := by
  rw [toAwayHom, MvPolynomial.eval₂Hom_C, monoidAlgebraToAway_single, ofAdd_zero, map_one, mul_one]

theorem imagePolynomialToFaceLocalization_C_single_zero (b : k) : imagePolynomialToFaceLocalization k c Q pb γ hbij hker (MvPolynomial.C (AddMonoidAlgebra.single (0 : imageMonoid Q pb) b)) =
    algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb) (MvPolynomial.C (AddMonoidAlgebra.single (0 : Q) b)) := by
  rw [imagePolynomialToFaceLocalization_C_single, AddSubmonoid.coe_zero, Prod.mk_zero_zero, map_zero, fractionMonomial_zero, mul_one]

include hker in
theorem faceLocalizationToAway_fractionMonomial (x : Fin r → ℤ) (y : imageMonoid Q pb) (hy : pb x = y) :
    faceLocalizationToAway k c Q pb γ (fractionMonomial k c Q pb x) = algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) (toricMonomial k (imageMonoid Q pb) (f + c) y) *
      (unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd (γ x)) : AwayUnitCoordinates k c Q pb (f := f)) := by
  obtain ⟨q, a, hq⟩ := memDiffFace_of_mem_imageMonoid Q pb hker x (by rw [hy]; exact y.2)
  rw [fractionMonomial_eq_mk k c Q pb x q a hq, faceLocalizationToAway, IsLocalization.lift_mk'_spec]
  have hm : ((faceMonomial k c Q pb a : faceMonomials k c Q pb) : ToricPolynomialRing k Q c) = toricMonomial k Q c ⟨a, a.2.1⟩ := rfl
  have hpa : pb a = 0 := (AddMonoidHom.mem_ker).mp a.2.2
  have h1 : toImageMonoid Q pb q = y := Subtype.ext (by
    show pb q = y
    rw [← hy, hq, map_sub, hpa, sub_zero])
  have h2 : γ q = γ x + γ a := by rw [hq, map_sub]; abel
  have h3 : γ ((⟨a, a.2.1⟩ : Q) : Fin r → ℤ) = γ a := rfl
  rw [hm, toAwayHom_toricMonomial, toAwayHom_toricMonomial, monomialToAway_apply, monomialToAway_apply, toImageMonoid_face, LastVariablesLocalization.toricMonomial_zero, map_one, one_mul, h1, h2, h3,
    ofAdd_add, map_mul, Units.val_mul]
  ring

theorem unitCoordinateMonomial_single (i : Fin f) : unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd (Pi.single i 1)) = unitCoordinate k c Q pb i := by
  show ∏ j, unitCoordinate k c Q pb j ^ ((Pi.single i (1 : ℤ) : Fin f → ℤ) j) = _
  rw [Finset.prod_eq_single i (fun j _ hij => by rw [Pi.single_eq_of_ne hij, zpow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]

omit hbij hker in
theorem monoidHom_ofAdd_eq_prod_zpow {G : Type*} [CommGroup G] (F : Multiplicative (Fin f → ℤ) →* G) (v : Fin f → ℤ) :
    F (Multiplicative.ofAdd v) = ∏ j, F (Multiplicative.ofAdd (Pi.single j 1)) ^ (v j) := by
  have h1 : v = ∑ j, v j • (Pi.single j (1 : ℤ) : Fin f → ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  rw [ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ofAdd_zsmul, map_zpow]

theorem awayToFaceLocalization_unitCoordinateMonomial (v : Fin f → ℤ) : awayToFaceLocalization k c Q pb γ hbij hker (unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd v) : AwayUnitCoordinates k c Q pb (f := f)) =
    fractionMonomial k c Q pb ((exponentEquiv pb γ hbij).symm (0, v)) := by
  have h : (Units.map (awayToFaceLocalization k c Q pb γ hbij hker : AwayUnitCoordinates k c Q pb (f := f) →* FaceLocalization k c Q pb)).comp (unitCoordinateMonomial k c Q pb (f := f)) =
      fractionMonomialUnit k c Q pb γ hbij hker := by
    refine MonoidHom.ext fun w => ?_
    rw [← ofAdd_toAdd w, monoidHom_ofAdd_eq_prod_zpow, monoidHom_ofAdd_eq_prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    apply Units.ext
    rw [MonoidHom.comp_apply, Units.coe_map, unitCoordinateMonomial_single, unitCoordinate, IsUnit.unit_spec, fractionMonomialUnit_val]
    show awayToFaceLocalization k c Q pb γ hbij hker (algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.X (Fin.castAdd c j))) = _
    rw [awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_X_castAdd]
  have h' := DFunLike.congr_fun h (Multiplicative.ofAdd v)
  rw [MonoidHom.comp_apply] at h'
  exact congrArg Units.val h'

theorem faceLocalizationToAway_comp_awayToFaceLocalization : (faceLocalizationToAway k c Q pb γ).comp (awayToFaceLocalization k c Q pb γ hbij hker) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (unitCoordinatesProd k c Q pb (f := f))) ?_
  rw [RingHom.id_comp]
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have h : (((faceLocalizationToAway k c Q pb γ).comp (awayToFaceLocalization k c Q pb γ hbij hker)).comp
        (algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)))).comp MvPolynomial.C =
        (algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f))).comp MvPolynomial.C := by
      refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) (fun qb => ?_)
      · simp only [RingHom.comp_apply]
        rw [awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_C_single_zero, faceLocalizationToAway_algebraMap, toAwayHom_C_single_zero]
      · simp only [RingHom.comp_apply]
        rw [awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_C_single, map_mul, faceLocalizationToAway_algebraMap, toAwayHom_C_single_zero,
          faceLocalizationToAway_fractionMonomial k c Q pb γ hker _ qb (exponentEquiv_symm_fst pb γ hbij _), exponentEquiv_symm_snd, ofAdd_zero, map_one, Units.val_one, mul_one,
          ← map_mul, toricMonomial, ← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    exact RingHom.congr_fun h a
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [RingHom.comp_apply, RingHom.comp_apply, awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_X_castAdd,
        faceLocalizationToAway_fractionMonomial k c Q pb γ hker _ 0 (by rw [exponentEquiv_symm_fst]; rfl), LastVariablesLocalization.toricMonomial_zero, map_one, one_mul, exponentEquiv_symm_snd, unitCoordinateMonomial_single, unitCoordinate,
        IsUnit.unit_spec]
    · rw [RingHom.comp_apply, RingHom.comp_apply, awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_X_natAdd, faceLocalizationToAway_algebraMap, toAwayHom_X]

theorem awayToFaceLocalization_comp_faceLocalizationToAway : (awayToFaceLocalization k c Q pb γ hbij hker).comp (faceLocalizationToAway k c Q pb γ) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (faceMonomials k c Q pb) ?_
  rw [RingHom.id_comp, RingHom.comp_assoc, faceLocalizationToAway, IsLocalization.lift_comp]
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · have h : ((awayToFaceLocalization k c Q pb γ hbij hker).comp (toAwayHom k c Q pb γ)).comp MvPolynomial.C =
        (algebraMap (ToricPolynomialRing k Q c) (FaceLocalization k c Q pb)).comp MvPolynomial.C := by
      refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) (fun q => ?_)
      · simp only [RingHom.comp_apply]
        rw [toAwayHom_C_single_zero, awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_C_single_zero]
      · simp only [RingHom.comp_apply]
        have ht : MvPolynomial.C (AddMonoidAlgebra.single q (1 : k)) = toricMonomial k Q c q := rfl
        rw [ht, toAwayHom_toricMonomial, monomialToAway_apply, map_mul, awayToFaceLocalization_algebraMap, awayToFaceLocalization_unitCoordinateMonomial, toricMonomial, imagePolynomialToFaceLocalization_C_single]
        have hq1 : ((toImageMonoid Q pb q : imageMonoid Q pb) : Fin rb → ℤ) = pb q := rfl
        rw [hq1, ← AddMonoidAlgebra.one_def, map_one, map_one, one_mul,
          ← fractionMonomial_add k c Q pb hker _ _ (by rw [exponentEquiv_symm_fst]; exact (toImageMonoid Q pb q).2) (by rw [exponentEquiv_symm_fst]; exact zero_mem _),
          ← map_add (exponentEquiv pb γ hbij).symm, Prod.mk_add_mk, add_zero, zero_add, exponentEquiv_symm_mk, fractionMonomial_coe]
    exact RingHom.congr_fun h a
  · rw [RingHom.comp_apply, toAwayHom_X, awayToFaceLocalization_algebraMap, imagePolynomialToFaceLocalization_X_natAdd]

include hbij hker in
theorem isLocalization_toAwayHom : letI := (toAwayHom k c Q pb γ).toAlgebra
    IsLocalization (faceMonomials k c Q pb) (AwayUnitCoordinates k c Q pb (f := f)) := by
  let _ := (toAwayHom k c Q pb γ).toAlgebra
  let E : FaceLocalization k c Q pb ≃+* AwayUnitCoordinates k c Q pb (f := f) :=
    RingEquiv.ofRingHom (faceLocalizationToAway k c Q pb γ) (awayToFaceLocalization k c Q pb γ hbij hker) (faceLocalizationToAway_comp_awayToFaceLocalization k c Q pb γ hbij hker)
      (awayToFaceLocalization_comp_faceLocalizationToAway k c Q pb γ hbij hker)
  exact IsLocalization.isLocalization_of_algEquiv (faceMonomials k c Q pb)
    (AlgEquiv.ofRingEquiv (f := E) (fun z => faceLocalizationToAway_algebraMap k c Q pb γ z))

end
end MonomialFaceCharts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
