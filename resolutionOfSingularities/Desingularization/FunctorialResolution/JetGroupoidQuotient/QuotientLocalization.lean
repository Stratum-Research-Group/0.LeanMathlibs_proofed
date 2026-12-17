import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
universe u

namespace Desingularization.FunctorialResolution.JetGroupoidQuotient

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution TensorProduct

noncomputable section

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (r : ℕ)

abbrev weightPolynomial (R : Type u) [CommRing R] (r : ℕ) (f : R) : MvPolynomial (Option (Fin r × Fin r)) R :=
  (MvPolynomial.X none : MvPolynomial (Option (Fin r × Fin r)) R) *
    (Matrix.of fun i j : Fin r =>
      (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det *
    MvPolynomial.C f

theorem map_weightPolynomial (φ : R →+* R') (f : R) : MvPolynomial.map φ (weightPolynomial R r f) = weightPolynomial R' r (φ f) := by
  unfold weightPolynomial
  rw [map_mul, map_mul, RingHom.map_det, MvPolynomial.map_X, MvPolynomial.map_C]
  congr 3
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem weightPolynomial_eq_mul (f : R) : weightPolynomial R r f = weightPolynomial R r 1 * MvPolynomial.C f := by
  simp [weightPolynomial]

theorem isUnit_of_isLocalization_away {φ : R →+* R'} {f : R} (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    IsUnit (φ f) := by
  letI := φ.toAlgebra
  exact IsLocalization.Away.algebraMap_isUnit (S := R') f

def awayHom (φ : R →+* R') (f : R) (hu : IsUnit (φ f)) : MatrixCoordinateLocalization R r f →+* MatrixCoordinateLocalization R' r 1 :=
  IsLocalization.Away.lift (weightPolynomial R r f)
    (g := (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1)).comp (MvPolynomial.map φ)) (by
      rw [RingHom.comp_apply, map_weightPolynomial, weightPolynomial_eq_mul, map_mul]
      exact (IsLocalization.Away.algebraMap_isUnit _).mul ((hu.map MvPolynomial.C).map _))

theorem awayHom_algebraMap (φ : R →+* R') (f : R) (hu : IsUnit (φ f)) (p : MvPolynomial (Option (Fin r × Fin r)) R) :
    awayHom r φ f hu (algebraMap _ (MatrixCoordinateLocalization R r f) p) = algebraMap _ (MatrixCoordinateLocalization R' r 1) (MvPolynomial.map φ p) := by
  unfold awayHom
  exact IsLocalization.Away.lift_eq _ _ p

def baseToAway (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) : R' →+* MatrixCoordinateLocalization R r f :=
  letI := φ.toAlgebra
  IsLocalization.Away.lift f
    (g := (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f)).comp MvPolynomial.C) (by
      have h := IsLocalization.Away.algebraMap_isUnit (S := MatrixCoordinateLocalization R r f) (weightPolynomial R r f)
      rw [weightPolynomial, map_mul] at h
      exact isUnit_of_mul_isUnit_right h)

theorem baseToAway_apply (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) (a : R) :
    baseToAway r φ f hl (φ a) = algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f) (MvPolynomial.C a) := by
  letI := φ.toAlgebra
  unfold baseToAway
  exact IsLocalization.Away.lift_eq _ _ a

def polynomialToAway (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    MvPolynomial (Option (Fin r × Fin r)) R' →+* MatrixCoordinateLocalization R r f :=
  MvPolynomial.eval₂Hom (baseToAway r φ f hl) (fun v => algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f) (MvPolynomial.X v))

theorem polynomialToAway_comp_map (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    (polynomialToAway r φ f hl).comp (MvPolynomial.map φ) = algebraMap _ (MatrixCoordinateLocalization R r f) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, polynomialToAway, MvPolynomial.eval₂Hom_C]
    exact baseToAway_apply r φ f hl a
  · intro v
    simp [polynomialToAway]

theorem polynomialToAway_map_apply (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) (p) :
    polynomialToAway r φ f hl (MvPolynomial.map φ p) = algebraMap _ (MatrixCoordinateLocalization R r f) p := by
  rw [← RingHom.comp_apply, polynomialToAway_comp_map]

def awayInverse (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) : MatrixCoordinateLocalization R' r 1 →+* MatrixCoordinateLocalization R r f :=
  IsLocalization.Away.lift (weightPolynomial R' r 1) (g := polynomialToAway r φ f hl) (by
    have e : weightPolynomial R' r 1 = MvPolynomial.map φ (weightPolynomial R r 1) := by rw [map_weightPolynomial, map_one]
    rw [e, polynomialToAway_map_apply]
    have h := IsLocalization.Away.algebraMap_isUnit (S := MatrixCoordinateLocalization R r f) (weightPolynomial R r f)
    rw [weightPolynomial_eq_mul, map_mul] at h
    exact isUnit_of_mul_isUnit_left h)

theorem awayInverse_algebraMap (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) (p) :
    awayInverse r φ f hl (algebraMap _ (MatrixCoordinateLocalization R' r 1) p) = polynomialToAway r φ f hl p := by
  unfold awayInverse
  exact IsLocalization.Away.lift_eq _ _ p

theorem awayInverse_comp_awayHom (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    (awayInverse r φ f hl).comp (awayHom r φ f (isUnit_of_isLocalization_away hl)) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (weightPolynomial R r f))
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, awayHom_algebraMap, awayInverse_algebraMap, polynomialToAway_map_apply,
    RingHom.id_apply]

theorem awayHom_comp_baseToAway (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    (awayHom r φ f (isUnit_of_isLocalization_away hl)).comp (baseToAway r φ f hl) =
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1)).comp MvPolynomial.C := by
  letI := φ.toAlgebra
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  refine RingHom.ext fun a => ?_
  change awayHom r φ f (isUnit_of_isLocalization_away hl) (baseToAway r φ f hl (φ a)) = algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.C (φ a))
  rw [baseToAway_apply, awayHom_algebraMap, MvPolynomial.map_C]

theorem awayHom_comp_awayInverse (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    (awayHom r φ f (isUnit_of_isLocalization_away hl)).comp (awayInverse r φ f hl) = RingHom.id _ := by
  have hpoly : (awayHom r φ f (isUnit_of_isLocalization_away hl)).comp (polynomialToAway r φ f hl) =
      algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have h := congrArg (fun g => g a) (awayHom_comp_baseToAway r φ f hl)
      simpa [polynomialToAway] using h
    · intro v
      simp [polynomialToAway, awayHom_algebraMap]
  apply IsLocalization.ringHom_ext (Submonoid.powers (weightPolynomial R' r 1))
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, awayInverse_algebraMap, RingHom.id_apply]
  exact congrArg (fun g => g p) hpoly

def awayEquiv (φ : R →+* R') (f : R) (hl : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    MatrixCoordinateLocalization R r f ≃+* MatrixCoordinateLocalization R' r 1 :=
  RingEquiv.ofRingHom (awayHom r φ f (isUnit_of_isLocalization_away hl)) (awayInverse r φ f hl) (awayHom_comp_awayInverse r φ f hl) (awayInverse_comp_awayHom r φ f hl)

end

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (r : ℕ)

theorem awayHom_chartValue (φ : R →+* R') (f : R) (hu : IsUnit (φ f)) {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R)
    (N : ℕ) (i : Fin L) :
    awayHom r φ f hu (orbitCoordinateValue f κ N i) = orbitCoordinateValue 1 (fun i => MvPolynomial.map φ (κ i)) N i := by
  have hW : awayHom r φ f hu (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f) (weightPolynomial R r f)) =
      algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (weightPolynomial R' r 1) *
        algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.C (φ f)) := by
    rw [awayHom_algebraMap, map_weightPolynomial, weightPolynomial_eq_mul, map_mul]
  have h1 : awayHom r φ f hu (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f) (weightPolynomial R r f)) *
      awayHom r φ f hu (IsLocalization.Away.invSelf (weightPolynomial R r f)) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [hW] at h1
  have h2 := IsLocalization.Away.mul_invSelf (S := MatrixCoordinateLocalization R' r 1) (weightPolynomial R' r 1)
  unfold orbitCoordinateValue
  rw [map_mul (awayHom r φ f hu), map_pow, map_mul (awayHom r φ f hu), awayHom_algebraMap, awayHom_algebraMap]
  congr 1
  · rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_rename]
  · congr 1
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C, map_mul, map_mul,
      show algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.C 1) = 1 from
        (congrArg (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1)) MvPolynomial.C_1).trans (map_one _),
      mul_one]
    linear_combination
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.X none) *
        IsLocalization.Away.invSelf (weightPolynomial R' r 1)) * h1 -
      (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.X none) *
        algebraMap (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1) (MvPolynomial.C (φ f)) *
        awayHom r φ f hu (IsLocalization.Away.invSelf (weightPolynomial R r f))) * h2

end

theorem smooth_awayMap_of_equiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* B) (e : B ≃+* C)
    (a : A) (χ : A →+* C) (hχ : χ = (e : B →+* C).comp ψ) (h : (Localization.awayMap ψ a).Smooth) :
    (Localization.awayMap χ a).Smooth := by
  subst hχ
  have hcomp : Localization.awayMap ((e : B →+* C).comp ψ) a =
      (Localization.awayMap (e : B →+* C) (ψ a)).comp (Localization.awayMap ψ a) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  rw [hcomp]
  refine RingHom.Smooth.comp h (RingHom.Smooth.of_bijective ⟨?_, ?_⟩)
  · rw [Localization.awayMap_injective_iff]
    intro b hb
    exact ⟨0, by rw [pow_zero, one_mul]; exact (RingEquiv.map_eq_zero_iff e).1 hb⟩
  · rw [Localization.awayMap_surjective_iff]
    intro c
    exact ⟨e.symm c, 0, by simp⟩

section

variable {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {r : ℕ}

theorem algebraMap_pairGL (c : k) :
    algebraMap k (FrameGroupoidRing k R r) c = sourceMap k R r (algebraMap k R c) := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)]
  simp [sourceMap, MvPolynomial.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply]

def toAlgHom {D : Type u} [CommRing D] [Algebra k D] (x : FrameGroupoidRing k R r →+* D) (a : R →ₐ[k] D)
    (h : pointSource x = a.toRingHom) : FrameGroupoidRing k R r →ₐ[k] D :=
  { x with
    commutes' := fun c => by
      change x (algebraMap k (FrameGroupoidRing k R r) c) = algebraMap k D c
      rw [algebraMap_pairGL]
      change pointSource x (algebraMap k R c) = _
      rw [h]
      exact a.commutes c }

def mkPoint {D : Type u} [CommRing D] [Algebra k D] (a b : R →ₐ[k] D) (g : GL (Fin r) D) : FrameGroupoidRing k R r →+* D :=
  IsLocalization.Away.lift (genericMatrixPolynomial k R r).det
    (g := MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap a b).toRingHom
      (fun p => (g : Matrix (Fin r) (Fin r) D) p.1 p.2)) (by
      rw [RingHom.map_det]
      convert Matrix.isUnits_det_units g
      ext i j
      simp [genericMatrixPolynomial])

theorem source_mkPoint {D : Type u} [CommRing D] [Algebra k D] (a b : R →ₐ[k] D) (g : GL (Fin r) D) :
    pointSource (mkPoint a b g) = a.toRingHom := by
  refine RingHom.ext fun y => ?_
  simp [pointSource, sourceMap, mkPoint, IsLocalization.Away.lift_eq]

theorem target_mkPoint {D : Type u} [CommRing D] [Algebra k D] (a b : R →ₐ[k] D) (g : GL (Fin r) D) :
    pointTarget (mkPoint a b g) = b.toRingHom := by
  refine RingHom.ext fun y => ?_
  simp [pointTarget, targetMap, mkPoint, IsLocalization.Away.lift_eq]

theorem matrix_mkPoint {D : Type u} [CommRing D] [Algebra k D] (a b : R →ₐ[k] D) (g : GL (Fin r) D) :
    pointMatrix (mkPoint a b g) = (g : Matrix (Fin r) (Fin r) D) := by
  ext i j
  simp only [pointMatrix, genericMatrix, Matrix.map_apply]
  rw [mkPoint, IsLocalization.Away.lift_eq]
  simp [genericMatrixPolynomial]

theorem chartEval_map (φ : R →ₐ[k] R') {L : ℕ} (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ)
    {D : Type u} [CommRing D] [Algebra k D] (σ : R' →ₐ[k] D) (g : GL (Fin r) D) :
    invariantEval (fun i => MvPolynomial.map (φ : R →+* R') (κ i)) N σ g = invariantEval κ N (σ.comp φ) g := by
  funext i
  simp only [invariantEval]
  congr 1
  rw [MvPolynomial.eval₂_map]
  rfl

end

section

variable {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (r : ℕ)

def awayAlgHom (φ : R →ₐ[k] R') (f : R) (hu : IsUnit ((φ : R →+* R') f)) : MatrixCoordinateLocalization R r f →ₐ[k] MatrixCoordinateLocalization R' r 1 :=
  { awayHom r (φ : R →+* R') f hu with
    commutes' := fun c => by
      change awayHom r (φ : R →+* R') f hu (algebraMap k (MatrixCoordinateLocalization R r f) c) = algebraMap k (MatrixCoordinateLocalization R' r 1) c
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f), awayHom_algebraMap,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Option (Fin r × Fin r)) R') (MatrixCoordinateLocalization R' r 1)]
      congr 1
      simp [MvPolynomial.algebraMap_eq] }

theorem awayAlgHom_apply (φ : R →ₐ[k] R') (f : R) (hu : IsUnit ((φ : R →+* R') f)) (x : MatrixCoordinateLocalization R r f) :
    awayAlgHom r φ f hu x = awayHom r (φ : R →+* R') f hu x := rfl

end

theorem quotient_localizes : QuotientPresentationLocalizes.{u} := by
  unfold QuotientPresentationLocalizes
  intro k R R' _ _ _ _ _ _ _ φ f hl r e' I I' hsep f₀ L N n₀ ρ IB aB κ c1 hQ
  unfold QuotientConditions at hQ
  obtain ⟨-, -, hrep, hc1, haB, hstab, hpt, ⟨hker, hsm⟩, hlift, hsame, hlam, hequi, hweight⟩ := hQ
  have hu : IsUnit ((φ : R →+* R') f) := isUnit_of_isLocalization_away hl
  have hunit : ∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R' →ₐ[k] D), IsUnit ((σ.comp φ) f) :=
    fun D _ _ σ => hu.map σ
  have hinv : (awayInverse r (φ : R →+* R') f hl).comp ((awayAlgHom r φ f hu).comp c1).toRingHom = c1.toRingHom := by
    refine RingHom.ext fun a => ?_
    have h := congrArg (fun g => g (c1 a)) (awayInverse_comp_awayHom r (φ : R →+* R') f hl)
    simpa [awayAlgHom_apply] using h
  refine ⟨fun i => MvPolynomial.map (φ : R →+* R') (κ i), (awayAlgHom r φ f hu).comp c1, ?_⟩
  unfold QuotientConditions
  refine ⟨one_ne_zero, dvd_refl _, hrep, ?_, haB, hstab, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [AlgHom.comp_apply, hc1, awayAlgHom_apply]
    exact awayHom_chartValue r (φ : R →+* R') f hu κ N i
  · intro D _ _ σ g l _
    rw [chartEval_map]
    exact hpt D (σ.comp φ) g l (hunit D σ)
  · refine ⟨fun a ha => by simp [hker a ha], fun h hh => ?_⟩
    refine smooth_awayMap_of_equiv (Ideal.Quotient.lift IB c1.toRingHom hker) (awayEquiv r (φ : R →+* R') f hl) _ _ ?_
      (hsm h hh)
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    simp [awayEquiv, awayAlgHom_apply]
  · intro P hIB haBP
    obtain ⟨Q, hQ⟩ := hlift P hIB haBP
    refine ⟨PrimeSpectrum.comap (awayInverse r (φ : R →+* R') f hl) Q, ?_⟩
    rw [← hQ]
    ext1
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.comap_comap, hinv]
  · intro D _ _ σ σ' g g' l l' _ _ heq
    rw [chartEval_map, chartEval_map] at heq
    obtain ⟨x₀, hx₀, hs₀, ht₀, hm₀⟩ := hsame D (σ.comp φ) (σ'.comp φ) g g' l l' (hunit D σ) (hunit D σ') heq
    have hx : (mkPoint σ σ' (g' * g⁻¹)).comp (pairRingMap φ r) = x₀.toRingHom := by
      apply groupoidPoint_hom_ext
      · rw [src_comp_pairRingMap, source_mkPoint, hs₀]
        try rfl
      · rw [tgt_comp_pairRingMap, target_mkPoint, ht₀]
        try rfl
      · rw [mat_comp_pairRingMap, matrix_mkPoint, hm₀]
    refine ⟨toAlgHom (mkPoint σ σ' (g' * g⁻¹)) σ (source_mkPoint σ σ' _), ?_, source_mkPoint σ σ' _,
      target_mkPoint σ σ' _, matrix_mkPoint σ σ' _⟩
    refine (hsep D _).2 ?_
    change IsPointOf _ ((mkPoint σ σ' (g' * g⁻¹)).comp (pairRingMap φ r))
    rw [hx]
    exact hx₀
  · intro D _ _ σ σ' g g' x _ _ hx hs ht hm
    have hs' : pointSource (x.toRingHom.comp (pairRingMap φ r)) = (σ.comp φ).toRingHom := by
      rw [src_comp_pairRingMap, hs]
      try rfl
    obtain ⟨lam, hlam'⟩ := hlam D (σ.comp φ) (σ'.comp φ) g g' (toAlgHom (x.toRingHom.comp (pairRingMap φ r)) (σ.comp φ) hs')
      (hunit D σ) (hunit D σ') ((hsep D x.toRingHom).1 hx) hs'
      (by show pointTarget (x.toRingHom.comp (pairRingMap φ r)) = _; rw [tgt_comp_pairRingMap, ht]; try rfl)
      (by show pointMatrix (x.toRingHom.comp (pairRingMap φ r)) = _; rw [mat_comp_pairRingMap, hm])
    exact ⟨lam, by rw [chartEval_map, chartEval_map]; exact hlam'⟩
  · intro D _ _ σ g g₀ _
    rw [chartEval_map, chartEval_map]
    exact hequi D (σ.comp φ) g g₀ (hunit D σ)
  · intro D _ _ σ g g' u _ hg
    rw [chartEval_map, chartEval_map]
    exact hweight D (σ.comp φ) g g' u (hunit D σ) hg

end

end Desingularization.FunctorialResolution.JetGroupoidQuotient
