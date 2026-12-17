import Desingularization.FunctorialResolution.GroupoidSmoothness.FramePoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.ComponentEmbedding
import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparableTensorProducts
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

theorem isUnit_det_genericMatrix : IsUnit (genericMatrix k R r).det := by
  rw [genericMatrix, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem targetHom_algebraMap_eq_sourceHom (c : k) :
    targetMap k R r (algebraMap k R c) = sourceMap k R r (algebraMap k R c) := by
  exact (pointSource_pointTarget_algebraMap (RingHom.id (FrameGroupoidRing k R r)) c).symm

variable (k R r) in
def inverseMap : FrameGroupoidRing k R r →+* FrameGroupoidRing k R r :=
  framePoint (targetMap k R r) (sourceMap k R r) targetHom_algebraMap_eq_sourceHom
    (genericMatrix k R r)⁻¹ (Matrix.isUnit_nonsing_inv_det _ isUnit_det_genericMatrix)

theorem source_inverseMap : pointSource (inverseMap k R r) = targetMap k R r := by
  rw [inverseMap, pointSource_framePoint]
theorem target_inverseMap : pointTarget (inverseMap k R r) = sourceMap k R r := by
  rw [inverseMap, pointTarget_framePoint]

theorem frameMatrix_inverseMap_mul_genericMatrix : pointMatrix (inverseMap k R r) * genericMatrix k R r = 1 := by
  rw [inverseMap, pointMatrix_framePoint]
  exact Matrix.nonsing_inv_mul _ isUnit_det_genericMatrix

theorem frameMatrix_comp_inverseMap_mul {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) :
    pointMatrix (x.comp (inverseMap k R r)) * pointMatrix x = 1 := by
  rw [pointMatrix_comp]
  change _ * (genericMatrix k R r).map x = 1
  rw [← Matrix.map_mul, frameMatrix_inverseMap_mul_genericMatrix, Matrix.map_one _ x.map_zero x.map_one]

theorem eq_comp_inverseMap {D : Type u} [CommRing D] (x z : FrameGroupoidRing k R r →+* D) (hs : pointSource z = pointTarget x)
    (ht : pointTarget z = pointSource x) (hm : pointMatrix z * pointMatrix x = 1) : z = x.comp (inverseMap k R r) := by
  apply point_ext
  · rw [hs, pointSource_comp, source_inverseMap]; rfl
  · rw [ht, pointTarget_comp, target_inverseMap]; rfl
  · rw [← Matrix.inv_eq_left_inv hm, ← Matrix.inv_eq_left_inv (frameMatrix_comp_inverseMap_mul x)]

theorem le_comap_inverseMap {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I) :
    I ≤ I.comap (inverseMap k R r) := by
  intro a ha
  have hx : IsPointOf I (Ideal.Quotient.mk I) := by
    show I ≤ RingHom.ker (Ideal.Quotient.mk I)
    rw [Ideal.mk_ker]
  have hz := hI.2.2 _ (Ideal.Quotient.mk I) ((Ideal.Quotient.mk I).comp (inverseMap k R r))
    (by simp) (by simp) (by rw [pointSource_comp, source_inverseMap]; rfl)
    (by rw [pointTarget_comp, target_inverseMap]; rfl) (frameMatrix_comp_inverseMap_mul _) hx
  have h := hz ha
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

theorem comap_inverseMap_mem_separableGenericPoints {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I)
    {P : Ideal (FrameGroupoidRing k R r)} (hP : P ∈ separableComponents k R r I) : P.comap (inverseMap k R r) ∈ separableComponents k R r I := by
  obtain ⟨hPp, hIP, hPs, hPt⟩ := hP
  have key : ∀ g : R →+* FrameGroupoidRing k R r,
      (Ideal.quotientMap P (inverseMap k R r) le_rfl).comp ((Ideal.Quotient.mk (P.comap (inverseMap k R r))).comp g) =
        (Ideal.Quotient.mk P).comp ((inverseMap k R r).comp g) := fun g =>
    RingHom.ext fun a => by simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  have hs : (inverseMap k R r).comp (sourceMap k R r) = targetMap k R r := source_inverseMap
  have ht : (inverseMap k R r).comp (targetMap k R r) = sourceMap k R r := target_inverseMap
  refine ⟨Ideal.comap_isPrime _ _, fun a ha => hIP (le_comap_inverseMap hI ha), ?_, ?_⟩
  · apply isSeparableHom_of_comp_injective _ _ Ideal.quotientMap_injective
    rw [key, hs]; exact hPt
  · apply isSeparableHom_of_comp_injective _ _ Ideal.quotientMap_injective
    rw [key, ht]; exact hPs

theorem closureIdeal_le_comap_inverseMap {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I) :
    separablePart k R r I ≤ (separablePart k R r I).comap (inverseMap k R r) := by
  intro a ha
  have ha' : a ∈ sInf (separableComponents k R r I) := ha
  rw [Ideal.mem_comap]
  show inverseMap k R r a ∈ sInf (separableComponents k R r I)
  rw [Submodule.mem_sInf] at ha' ⊢
  intro P hP
  exact ha' _ (comap_inverseMap_mem_separableGenericPoints hI hP)

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

variable (k R r) in
def TargetLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : Type u := SeparablePartAway k R r I f

variable (k R r) in
def SourceLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : Type u := SeparablePartAway k R r I f

instance instCommRingTargetLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : CommRing (TargetLocalization k R r I f) :=
  inferInstanceAs (CommRing (SeparablePartAway k R r I f))
instance instCommRingSourceLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : CommRing (SourceLocalization k R r I f) :=
  inferInstanceAs (CommRing (SeparablePartAway k R r I f))
instance instAlgebraTargetLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : Algebra R (TargetLocalization k R r I f) :=
  (targetAway k R r I f).toAlgebra
instance instAlgebraSourceLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : Algebra R (SourceLocalization k R r I f) :=
  (sourceAway k R r I f).toAlgebra

variable (k R r) in
def toLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp (Ideal.Quotient.mk (separablePart k R r I))

variable (k R r) in
def toTargetLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* TargetLocalization k R r I f := toLocalization k R r I f

variable (k R r) in
def toSourceLocalization (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* SourceLocalization k R r I f := toLocalization k R r I f

theorem toTargetLocalization_targetHom (I : Ideal (FrameGroupoidRing k R r)) (f : R) (a : R) :
    toTargetLocalization k R r I f (targetMap k R r a) = algebraMap R (TargetLocalization k R r I f) a := rfl

theorem toSourceLocalization_sourceHom (I : Ideal (FrameGroupoidRing k R r)) (f : R) (a : R) :
    toSourceLocalization k R r I f (sourceMap k R r a) = algebraMap R (SourceLocalization k R r I f) a := rfl

theorem toLocalization_eq_zero {I : Ideal (FrameGroupoidRing k R r)} (f : R) {a : FrameGroupoidRing k R r} (ha : a ∈ separablePart k R r I) :
    toLocalization k R r I f a = 0 := by
  simp only [toLocalization, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

theorem toTargetLocalization_eq_zero {I : Ideal (FrameGroupoidRing k R r)} (f : R) {a : FrameGroupoidRing k R r} (ha : a ∈ separablePart k R r I) :
    toTargetLocalization k R r I f a = 0 := by
  exact toLocalization_eq_zero f ha

theorem toSourceLocalization_eq_zero {I : Ideal (FrameGroupoidRing k R r)} (f : R) {a : FrameGroupoidRing k R r} (ha : a ∈ separablePart k R r I) :
    toSourceLocalization k R r I f a = 0 := by
  exact toLocalization_eq_zero f ha

variable (k R r) in
def universalFirst (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* TargetLocalization k R r I f ⊗[R] SourceLocalization k R r I f :=
  (Algebra.TensorProduct.includeLeftRingHom : TargetLocalization k R r I f →+* _).comp
    (toTargetLocalization k R r I f)

variable (k R r) in
def universalSecond (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* TargetLocalization k R r I f ⊗[R] SourceLocalization k R r I f :=
  (Algebra.TensorProduct.includeRight : SourceLocalization k R r I f →ₐ[R] TargetLocalization k R r I f ⊗[R] SourceLocalization k R r I f).toRingHom.comp
    (toSourceLocalization k R r I f)

theorem target_universalFirst (I : Ideal (FrameGroupoidRing k R r)) (f : R) : pointTarget (universalFirst k R r I f) = pointSource (universalSecond k R r I f) := by
  refine RingHom.ext fun a => ?_
  show Algebra.TensorProduct.includeLeftRingHom (toTargetLocalization k R r I f (targetMap k R r a)) =
    (Algebra.TensorProduct.includeRight : SourceLocalization k R r I f →ₐ[R] _) (toSourceLocalization k R r I f (sourceMap k R r a))
  rw [toTargetLocalization_targetHom, toSourceLocalization_sourceHom, AlgHom.commutes]
  exact (Algebra.TensorProduct.includeLeft (R := R) (S := R)).commutes a

theorem source_universalFirst_algebraMap (I : Ideal (FrameGroupoidRing k R r)) (f : R) (c : k) :
    pointSource (universalFirst k R r I f) (algebraMap k R c) = pointTarget (universalSecond k R r I f) (algebraMap k R c) := by
  rw [pointSource_pointTarget_algebraMap, target_universalFirst, pointSource_pointTarget_algebraMap]

variable (k R r) in
def universalComposite (I : Ideal (FrameGroupoidRing k R r)) (f : R) : FrameGroupoidRing k R r →+* TargetLocalization k R r I f ⊗[R] SourceLocalization k R r I f :=
  framePoint (pointSource (universalFirst k R r I f)) (pointTarget (universalSecond k R r I f)) (source_universalFirst_algebraMap I f)
    (pointMatrix (universalSecond k R r I f) * pointMatrix (universalFirst k R r I f))
    (by rw [Matrix.det_mul]; exact (isUnit_det_pointMatrix _).mul (isUnit_det_pointMatrix _))

def liftLocalization {I : Ideal (FrameGroupoidRing k R r)} {f : R} {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hu : IsUnit (x (sourceMap k R r f * targetMap k R r f))) : SeparablePartAway k R r I f →+* D :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
    (g := Ideal.Quotient.lift _ x fun a ha => (RingHom.mem_ker).1 (hx ha)) (by
      rw [Ideal.Quotient.lift_mk]; exact hu)

theorem liftLocalization_toLocalization {I : Ideal (FrameGroupoidRing k R r)} {f : R} {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hu : IsUnit (x (sourceMap k R r f * targetMap k R r f))) (a : FrameGroupoidRing k R r) :
    liftLocalization x hx hu (toLocalization k R r I f a) = x a := by
  simp only [liftLocalization, toLocalization, RingHom.comp_apply]
  rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

theorem liftLocalization_toTargetLocalization {I : Ideal (FrameGroupoidRing k R r)} {f : R} {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hu : IsUnit (x (sourceMap k R r f * targetMap k R r f))) (a : FrameGroupoidRing k R r) :
    (liftLocalization x hx hu : TargetLocalization k R r I f →+* D) (toTargetLocalization k R r I f a) = x a := by
  exact liftLocalization_toLocalization x hx hu a

theorem liftLocalization_toSourceLocalization {I : Ideal (FrameGroupoidRing k R r)} {f : R} {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hu : IsUnit (x (sourceMap k R r f * targetMap k R r f))) (a : FrameGroupoidRing k R r) :
    (liftLocalization x hx hu : SourceLocalization k R r I f →+* D) (toSourceLocalization k R r I f a) = x a := by
  exact liftLocalization_toLocalization x hx hu a

theorem isGroupoidPoint_closureIdeal_universalFirst (I : Ideal (FrameGroupoidRing k R r)) (f : R) : IsPointOf (separablePart k R r I) (universalFirst k R r I f) := by
  intro a ha
  rw [RingHom.mem_ker]
  show Algebra.TensorProduct.includeLeftRingHom (toTargetLocalization k R r I f a) = 0
  rw [toTargetLocalization_eq_zero f ha, map_zero]

theorem isGroupoidPoint_closureIdeal_universalSecond (I : Ideal (FrameGroupoidRing k R r)) (f : R) : IsPointOf (separablePart k R r I) (universalSecond k R r I f) := by
  intro a ha
  rw [RingHom.mem_ker]
  show (Algebra.TensorProduct.includeRight : SourceLocalization k R r I f →ₐ[R] _) (toSourceLocalization k R r I f a) = 0
  rw [toSourceLocalization_eq_zero f ha, map_zero]

theorem isGroupoidPoint_universalComposite {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I) (f : R) :
    IsPointOf I (universalComposite k R r I f) := by
  have hle := le_closureIdeal k R r I
  exact hI.2.1 _ _ _ _ (by simp) (by simp) (by simp) (target_universalFirst I f)
    (by rw [universalComposite, pointSource_framePoint]) (by rw [universalComposite, pointTarget_framePoint])
    (by rw [universalComposite, pointMatrix_framePoint])
    (fun a ha => isGroupoidPoint_closureIdeal_universalFirst I f (hle ha))
    (fun a ha => isGroupoidPoint_closureIdeal_universalSecond I f (hle ha))

theorem isGroupoidPoint_comp_of_universalComposite {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hz : IsPointOf (separablePart k R r I) (universalComposite k R r I f))
    (D : Type u) [CommRing D] (x y z : FrameGroupoidRing k R r →+* D)
    (hxs : IsUnit (pointSource x f)) (hxt : IsUnit (pointTarget x f)) (hyt : IsUnit (pointTarget y f))
    (hxy : pointTarget x = pointSource y) (hzs : pointSource z = pointSource x) (hzt : pointTarget z = pointTarget y) (hzm : pointMatrix z = pointMatrix y * pointMatrix x)
    (hx : IsPointOf (separablePart k R r I) x) (hy : IsPointOf (separablePart k R r I) y) : IsPointOf (separablePart k R r I) z := by
  have hux : IsUnit (x (sourceMap k R r f * targetMap k R r f)) := by
    rw [map_mul]; exact hxs.mul hxt
  have hyx : pointSource y f = pointTarget x f := by rw [hxy]
  have huy : IsUnit (y (sourceMap k R r f * targetMap k R r f)) := by
    rw [map_mul]; exact IsUnit.mul (hyx ▸ hxt) hyt
  letI : Algebra R D := (pointTarget x).toAlgebra
  let φ : TargetLocalization k R r I f →ₐ[R] D :=
    { (liftLocalization x hx hux : TargetLocalization k R r I f →+* D) with
      commutes' := fun a => by
        show liftLocalization x hx hux (toLocalization k R r I f (targetMap k R r a)) = pointTarget x a
        rw [liftLocalization_toLocalization]; rfl }
  let ψ : SourceLocalization k R r I f →ₐ[R] D :=
    { (liftLocalization y hy huy : SourceLocalization k R r I f →+* D) with
      commutes' := fun a => by
        show liftLocalization y hy huy (toLocalization k R r I f (sourceMap k R r a)) = pointTarget x a
        rw [liftLocalization_toLocalization, hxy]; rfl }
  let Θ : TargetLocalization k R r I f ⊗[R] SourceLocalization k R r I f →+* D :=
    (Algebra.TensorProduct.productMap φ ψ).toRingHom
  have hΘx : Θ.comp (universalFirst k R r I f) = x := by
    refine RingHom.ext fun a => ?_
    show Algebra.TensorProduct.productMap φ ψ (toTargetLocalization k R r I f a ⊗ₜ[R] 1) = x a
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    exact liftLocalization_toTargetLocalization x hx hux a
  have hΘy : Θ.comp (universalSecond k R r I f) = y := by
    refine RingHom.ext fun a => ?_
    show Algebra.TensorProduct.productMap φ ψ (1 ⊗ₜ[R] toSourceLocalization k R r I f a) = y a
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    exact liftLocalization_toSourceLocalization y hy huy a
  have hΘz : Θ.comp (universalComposite k R r I f) = z := by
    apply point_ext
    · rw [pointSource_comp, universalComposite, pointSource_framePoint, ← pointSource_comp, hΘx, hzs]
    · rw [pointTarget_comp, universalComposite, pointTarget_framePoint, ← pointTarget_comp, hΘy, hzt]
    · rw [pointMatrix_comp, universalComposite, pointMatrix_framePoint, Matrix.map_mul, ← pointMatrix_comp,
        ← pointMatrix_comp, hΘx, hΘy, hzm]
  rw [← hΘz]
  intro a ha
  rw [RingHom.mem_ker, RingHom.comp_apply, hz ha, map_zero]

theorem isGroupoidOn_closureIdeal_of_composite {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I) {f : R}
    (hz : IsPointOf (separablePart k R r I) (universalComposite k R r I f)) : IsSubgroupoidAway k R r f (separablePart k R r I) := by
  refine ⟨fun D _ x _ hst hm => isGroupoidPoint_closureIdeal_of_identity hI x hst hm,
    fun D _ x y z hxs hxt hyt hxy hzs hzt hzm hx hy =>
      isGroupoidPoint_comp_of_universalComposite hz D x y z hxs hxt hyt hxy hzs hzt hzm hx hy,
    fun D _ x z _ _ hs ht hm hx => ?_⟩
  rw [eq_comp_inverseMap x z hs ht hm]
  intro a ha
  exact hx (closureIdeal_le_comap_inverseMap hI ha)

end

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

theorem essFiniteType_includeLeft :
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R).EssFiniteType := by
  exact RingHom.essFiniteType_algebraMap.2 inferInstance

theorem essFiniteType_includeRight :
    (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom.EssFiniteType := by
  have h : (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom =
      (Algebra.TensorProduct.comm k R R).toAlgHom.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom := by
    refine RingHom.ext fun a => ?_
    simp [Algebra.TensorProduct.comm_tmul]
  rw [h]
  exact essFiniteType_includeLeft.comp
    (RingHom.FiniteType.of_surjective _ (Algebra.TensorProduct.comm k R R).surjective).essFiniteType

theorem essFiniteType_algebraMap_comp_C :
    ((algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)).comp
      (MvPolynomial.C : R ⊗[k] R →+* MvPolynomial (Fin r × Fin r) (R ⊗[k] R))).EssFiniteType := by
  refine RingHom.EssFiniteType.comp ?_ ?_
  · rw [← MvPolynomial.algebraMap_eq]
    exact RingHom.essFiniteType_algebraMap.2 inferInstance
  · exact RingHom.essFiniteType_algebraMap.2
      (Algebra.EssFiniteType.of_isLocalization _ (Submonoid.powers (genericMatrixPolynomial k R r).det))

theorem essFiniteType_sourceHom : (sourceMap k R r).EssFiniteType := by
  rw [sourceMap, ← RingHom.comp_assoc]
  exact essFiniteType_includeLeft.comp essFiniteType_algebraMap_comp_C

theorem essFiniteType_targetHom : (targetMap k R r).EssFiniteType := by
  rw [targetMap, ← RingHom.comp_assoc]
  exact essFiniteType_includeRight.comp essFiniteType_algebraMap_comp_C

theorem essFiniteType_algebraMap_fractionRing_comp {A : Type u} [CommRing A] (g : R →+* A) (hg : g.EssFiniteType)
    (P : Ideal A) [P.IsPrime] :
    ((algebraMap (A ⧸ P) (FractionRing (A ⧸ P))).comp ((Ideal.Quotient.mk P).comp g)).EssFiniteType := by
  refine RingHom.EssFiniteType.comp (hg.comp
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).essFiniteType) ?_
  exact RingHom.essFiniteType_algebraMap.2
    (Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors (A ⧸ P)))

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

theorem isSeparableHom_algebraMap_fractionRing_comp {D : Type u} [CommRing D] [IsDomain D] (g : R →+* D) (hg : IsSeparableHom g) :
    IsSeparableHom ((algebraMap D (FractionRing D)).comp g) := by
  letI : Algebra R D := g.toAlgebra
  have hD : IsSeparableOver R D := hg
  have hcomp : (algebraMap D (FractionRing D)).comp g = algebraMap R (FractionRing D) :=
    (IsScalarTower.algebraMap_eq R D (FractionRing D)).symm
  rw [hcomp, isSeparableHom_algebraMap_iff]
  refine isSeparableOver_of_fractionField (F := FractionRing R) ?_ ?_
  · exact (IsFractionRing.injective D (FractionRing D)).comp hD.1
  · intro K' _ _ _ _ _
    have hred : IsReduced (D ⊗[R] K') := isReduced_of_isSeparableOver_fractionField (F := FractionRing R) hD
    letI : Algebra (D ⊗[R] K') (FractionRing D ⊗[R] K') :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R D (FractionRing D)) (AlgHom.id R K')).toRingHom.toAlgebra
    haveI : IsScalarTower D (D ⊗[R] K') (FractionRing D ⊗[R] K') :=
      IsScalarTower.of_algebraMap_eq fun d => by
        simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul]
    haveI := IsLocalization.tensorProduct_tensorProduct R K' (nonZeroDivisors D) (FractionRing D) (by
      refine RingHom.ext fun s => ?_
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.map_tmul])
    exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (D ⊗[R] K') (nonZeroDivisors D)) _ hred

instance isPrime_separableGenericPoint {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : (P : Ideal (FrameGroupoidRing k R r)).IsPrime :=
  P.2.1

def fractionMap {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    FrameGroupoidRing k R r →+* FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r))) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (P : Ideal (FrameGroupoidRing k R r)))

theorem isSeparableHom_fractionMap_comp_sourceHom {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    IsSeparableHom ((fractionMap P).comp (sourceMap k R r)) := by
  exact isSeparableHom_algebraMap_fractionRing_comp _ P.2.2.2.1

theorem isSeparableHom_fractionMap_comp_targetHom {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    IsSeparableHom ((fractionMap P).comp (targetMap k R r)) := by
  exact isSeparableHom_algebraMap_fractionRing_comp _ P.2.2.2.2

variable (k R r) in
def TargetResidueField (I : Ideal (FrameGroupoidRing k R r)) (P : separableComponents k R r I) : Type u :=
  FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r)))

variable (k R r) in
def SourceResidueField (I : Ideal (FrameGroupoidRing k R r)) (P : separableComponents k R r I) : Type u :=
  FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r)))

instance instFieldTargetResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : Field (TargetResidueField k R r I P) :=
  inferInstanceAs (Field (FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r)))))
instance instFieldSourceResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : Field (SourceResidueField k R r I P) :=
  inferInstanceAs (Field (FractionRing (FrameGroupoidRing k R r ⧸ (P : Ideal (FrameGroupoidRing k R r)))))

def sourceToTargetField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : R →+* TargetResidueField k R r I P := (fractionMap P).comp (sourceMap k R r)
def targetToTargetField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : R →+* TargetResidueField k R r I P := (fractionMap P).comp (targetMap k R r)
def sourceToSourceField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : R →+* SourceResidueField k R r I P := (fractionMap P).comp (sourceMap k R r)
def targetToSourceField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : R →+* SourceResidueField k R r I P := (fractionMap P).comp (targetMap k R r)

theorem isSeparableHom_sourceToTargetField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : IsSeparableHom (sourceToTargetField P) := by
  exact isSeparableHom_fractionMap_comp_sourceHom P
theorem isSeparableHom_targetToTargetField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : IsSeparableHom (targetToTargetField P) := by
  exact isSeparableHom_fractionMap_comp_targetHom P
theorem isSeparableHom_sourceToSourceField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : IsSeparableHom (sourceToSourceField P) := by
  exact isSeparableHom_fractionMap_comp_sourceHom P
theorem isSeparableHom_targetToSourceField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : IsSeparableHom (targetToSourceField P) := by
  exact isSeparableHom_fractionMap_comp_targetHom P

instance instAlgebraTargetResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : Algebra R (TargetResidueField k R r I P) :=
  (targetToTargetField P).toAlgebra
instance instAlgebraSourceResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) : Algebra R (SourceResidueField k R r I P) :=
  (sourceToSourceField P).toAlgebra
instance instAlgebraFractionRingTargetResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    Algebra (FractionRing R) (TargetResidueField k R r I P) :=
  (IsFractionRing.lift (K := FractionRing R) (g := targetToTargetField P) (isSeparableHom_targetToTargetField P).1).toAlgebra
instance instAlgebraFractionRingSourceResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    Algebra (FractionRing R) (SourceResidueField k R r I P) :=
  (IsFractionRing.lift (K := FractionRing R) (g := sourceToSourceField P) (isSeparableHom_sourceToSourceField P).1).toAlgebra
instance instIsScalarTowerTargetResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    IsScalarTower R (FractionRing R) (TargetResidueField k R r I P) :=
  IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap (isSeparableHom_targetToTargetField P).1 a).symm
instance instIsScalarTowerSourceResidueField {I : Ideal (FrameGroupoidRing k R r)} (P : separableComponents k R r I) :
    IsScalarTower R (FractionRing R) (SourceResidueField k R r I P) :=
  IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap (isSeparableHom_sourceToSourceField P).1 a).symm

def targetEmbedding (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) :
    TargetLocalization k R r I f →ₐ[R] ∀ P : separableComponents k R r I, TargetResidueField k R r I P :=
  { (componentEmbeddingAway k R r I hf : TargetLocalization k R r I f →+* ∀ P : separableComponents k R r I, TargetResidueField k R r I P) with
    commutes' := fun a => funext fun P => by
      show componentEmbeddingAway k R r I hf (targetAway k R r I f a) P = targetToTargetField P a
      rw [componentEmbeddingAway_targetAway]; rfl }

def sourceEmbedding (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) :
    SourceLocalization k R r I f →ₐ[R] ∀ P : separableComponents k R r I, SourceResidueField k R r I P :=
  { (componentEmbeddingAway k R r I hf : SourceLocalization k R r I f →+* ∀ P : separableComponents k R r I, SourceResidueField k R r I P) with
    commutes' := fun a => funext fun P => by
      show componentEmbeddingAway k R r I hf (sourceAway k R r I f a) P = sourceToSourceField P a
      rw [componentEmbeddingAway_sourceAway]; rfl }

theorem targetEmbedding_toTargetLocalization (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) (b : FrameGroupoidRing k R r) (P : separableComponents k R r I) :
    targetEmbedding I hf (toTargetLocalization k R r I f b) P = (fractionMap P b : TargetResidueField k R r I P) := by
  exact componentEmbeddingAway_algebraMap hf b P

theorem sourceEmbedding_toSourceLocalization (I : Ideal (FrameGroupoidRing k R r)) {f : R} (hf : f ≠ 0) (b : FrameGroupoidRing k R r) (P : separableComponents k R r I) :
    sourceEmbedding I hf (toSourceLocalization k R r I f b) P = (fractionMap P b : SourceResidueField k R r I P) := by
  exact componentEmbeddingAway_algebraMap hf b P

end

section

theorem isSeparableHom_minimalPrimes_of_eq {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ} {W : Type u}
    [CommRing W] (w : FrameGroupoidRing k R r →+* W) (σ τ : R →+* W) (hs : pointSource w = σ) (ht : pointTarget w = τ)
    (h : ∀ Q ∈ minimalPrimes W, IsSeparableHom ((Ideal.Quotient.mk Q).comp σ) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp τ)) :
    ∀ Q ∈ minimalPrimes W, IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointSource w)) ∧
      IsSeparableHom ((Ideal.Quotient.mk Q).comp (pointTarget w)) := by
  subst hs ht
  exact h

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

theorem isGroupoidPoint_closureIdeal_universalComposite {I : Ideal (FrameGroupoidRing k R r)} (hI : IsSubgroupoidAway k R r 1 I) {f : R} (hf : f ≠ 0)
    (hs : (sourceAway k R r I f).Flat) : IsPointOf (separablePart k R r I) (universalComposite k R r I f) := by
  classical
  haveI : Module.Flat R (SourceLocalization k R r I f) := hs
  let Ψ := piTensorMap (fun P : separableComponents k R r I => TargetResidueField k R r I P)
    (fun Q : separableComponents k R r I => SourceResidueField k R r I Q) (targetEmbedding I hf) (sourceEmbedding I hf)
  have hinj : Function.Injective Ψ :=
    piTensorMap_injective _ _ (componentEmbeddingAway_injective I hf) (componentEmbeddingAway_injective I hf)
  have hsu : pointSource (universalComposite k R r I f) = pointSource (universalFirst k R r I f) := by
    rw [universalComposite, pointSource_framePoint]
  have htu : pointTarget (universalComposite k R r I f) = pointTarget (universalSecond k R r I f) := by
    rw [universalComposite, pointTarget_framePoint]
  intro a ha
  rw [RingHom.mem_ker]
  apply hinj
  rw [map_zero]
  funext ⟨P, Q⟩
  let x : FrameGroupoidRing k R r →+* TargetResidueField k R r I P ⊗[FractionRing R] SourceResidueField k R r I Q :=
    ((Pi.evalRingHom _ (P, Q)).comp Ψ.toRingHom).comp (universalComposite k R r I f)
  have hxI : IsPointOf I x := fun b hb => by
    rw [RingHom.mem_ker, RingHom.comp_apply, (isGroupoidPoint_universalComposite hI f) hb, map_zero]
  have hsrc : pointSource x = Algebra.TensorProduct.includeLeftRingHom.comp (sourceToTargetField P) := by
    refine RingHom.ext fun b => ?_
    have h2 := congrArg (fun g => g b) hsu
    simp only [pointSource, RingHom.comp_apply] at h2 ⊢
    simp only [x, RingHom.comp_apply, h2]
    show Ψ (toTargetLocalization k R r I f (sourceMap k R r b) ⊗ₜ[R] 1) (P, Q) = _
    simp only [Ψ, piTensorMap_tmul, targetEmbedding_toTargetLocalization, map_one, Pi.one_apply]
    rfl
  have htgt : pointTarget x = (Algebra.TensorProduct.includeRight : SourceResidueField k R r I Q →ₐ[FractionRing R] _).toRingHom.comp (targetToSourceField Q) := by
    refine RingHom.ext fun b => ?_
    have h2 := congrArg (fun g => g b) htu
    simp only [pointTarget, RingHom.comp_apply] at h2 ⊢
    simp only [x, RingHom.comp_apply, h2]
    show Ψ (1 ⊗ₜ[R] toSourceLocalization k R r I f (targetMap k R r b)) (P, Q) = _
    simp only [Ψ, piTensorMap_tmul, sourceEmbedding_toSourceLocalization, map_one, Pi.one_apply]
    rfl
  have hL0 : (targetToTargetField P).EssFiniteType := by
    have h := essFiniteType_algebraMap_fractionRing_comp (targetMap k R r) essFiniteType_targetHom
      (P : Ideal (FrameGroupoidRing k R r))
    exact h
  have hL0' : (sourceToSourceField Q).EssFiniteType := by
    have h := essFiniteType_algebraMap_fractionRing_comp (sourceMap k R r) essFiniteType_sourceHom
      (Q : Ideal (FrameGroupoidRing k R r))
    exact h
  have hL : Algebra.EssFiniteType R (TargetResidueField k R r I P) := hL0
  have hL' : Algebra.EssFiniteType R (SourceResidueField k R r I Q) := hL0'
  obtain ⟨hred, hmin⟩ := separable_tensor_of_pairs (sourceToTargetField P) (targetToTargetField P)
    (sourceToSourceField Q) (targetToSourceField Q) (isSeparableHom_sourceToTargetField P)
    (isSeparableHom_targetToTargetField P) (isSeparableHom_sourceToSourceField Q)
    (isSeparableHom_targetToSourceField Q) hL hL'
  have hnil := isNilpotent_of_mem_closureIdeal I _ x hxI
    (isSeparableHom_minimalPrimes_of_eq x _ _ hsrc htgt hmin) a ha
  exact hnil.eq_zero

theorem isGroupoidOn_closureIdeal_of_flat {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] {r : ℕ} (I : Ideal (FrameGroupoidRing k R r)) (hI : IsSubgroupoidAway k R r 1 I) (f : R)
    (hf : f ≠ 0) (hs : (sourceAway k R r I f).Flat) (ht : (targetAway k R r I f).Flat) :
    IsSubgroupoidAway k R r f (separablePart k R r I) := by
  exact isGroupoidOn_closureIdeal_of_composite hI (isGroupoidPoint_closureIdeal_universalComposite hI hf hs)

end

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
