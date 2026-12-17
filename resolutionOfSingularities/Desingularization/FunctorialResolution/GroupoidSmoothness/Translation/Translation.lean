import Desingularization.FunctorialResolution.GroupoidSmoothness.FramePoints
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

namespace Translation

section

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

abbrev localizationAlgebra (p : PrimeSpectrum A) :
    Algebra (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (Localization.AtPrime p.asIdeal) :=
  (Localization.localRingHom _ p.asIdeal (algebraMap R A) rfl).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.localizationAlgebra

instance localizationAlgebra_isScalarTower (p : PrimeSpectrum A) :
    IsScalarTower R (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (Localization.AtPrime p.asIdeal) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    show _ = Localization.localRingHom (PrimeSpectrum.comap (algebraMap R A) p).asIdeal
      p.asIdeal (algebraMap R A) rfl (algebraMap R _ x)
    erw [Localization.localRingHom_to_map]
    rw [← IsScalarTower.algebraMap_apply]

lemma localizationAlgebra_faithfullyFlat [Module.Flat R A] (p : PrimeSpectrum A) :
    Module.FaithfullyFlat (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (Localization.AtPrime p.asIdeal) := by
  haveI : IsLocalHom (algebraMap (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (Localization.AtPrime p.asIdeal)) := Localization.isLocalHom_localRingHom _ _ _ _
  haveI : Module.Flat (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (Localization.AtPrime p.asIdeal) := by
    rw [Module.flat_iff_of_isLocalization (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
      (PrimeSpectrum.comap (algebraMap R A) p).asIdeal.primeCompl]
    exact Module.Flat.trans R A (Localization.AtPrime p.asIdeal)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

def localizationTensorEquiv (p : PrimeSpectrum A) :
    Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal]
        (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal ⊗[R] M) ≃ₗ[Localization.AtPrime p.asIdeal]
      Localization.AtPrime p.asIdeal ⊗[A] (A ⊗[R] M) :=
  let Rₚ := Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal
  let Aₚ := Localization.AtPrime p.asIdeal
  AlgebraTensorModule.cancelBaseChange R Rₚ Aₚ Aₚ M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R A Aₚ Aₚ M).symm

omit [Module R M] in
lemma notMem_support_iff_tensor [Module R M] (p : PrimeSpectrum R) :
    p ∉ Module.support R M ↔ Subsingleton (Localization.AtPrime p.asIdeal ⊗[R] M) := by
  rw [Module.notMem_support_iff]
  exact (IsLocalizedModule.iso p.asIdeal.primeCompl
    (TensorProduct.mk R (Localization.AtPrime p.asIdeal) M 1)).toEquiv.subsingleton_congr

lemma notMem_support_baseChange_iff [Module.Flat R A] (p : PrimeSpectrum A) :
    p ∉ Module.support A (A ⊗[R] M) ↔
      PrimeSpectrum.comap (algebraMap R A) p ∉ Module.support R M := by
  rw [notMem_support_iff_tensor, notMem_support_iff_tensor,
    ← (localizationTensorEquiv (R := R) (M := M) p).toEquiv.subsingleton_congr]
  haveI := localizationAlgebra_faithfullyFlat (R := R) p
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _

lemma mem_freeLocus_baseChange_iff [Module.Flat R A] [Module.Finite R M] (p : PrimeSpectrum A) :
    p ∈ Module.freeLocus A (A ⊗[R] M) ↔
      PrimeSpectrum.comap (algebraMap R A) p ∈ Module.freeLocus R M := by
  constructor
  · intro h
    rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime p.asIdeal)] at h
    rw [Module.mem_freeLocus_iff_tensor _
      (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)]
    haveI := localizationAlgebra_faithfullyFlat (R := R) p
    haveI : Module.Free (Localization.AtPrime p.asIdeal)
        (Localization.AtPrime p.asIdeal ⊗[Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal]
          (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal ⊗[R] M)) :=
      Module.Free.of_equiv (localizationTensorEquiv (R := R) (M := M) p).symm
    haveI : Module.Flat (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal)
        (Localization.AtPrime (PrimeSpectrum.comap (algebraMap R A) p).asIdeal ⊗[R] M) :=
      Module.Flat.of_flat_tensorProduct _ _ (Localization.AtPrime p.asIdeal)
    exact Module.free_of_flat_of_isLocalRing
  · intro h
    exact Module.comap_freeLocus_le h

end

section

variable {R T S : Type*} [CommRing R] [CommRing T] [CommRing S] [Algebra R T] [Algebra R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

def tensorCommLeft : S ⊗[R] T ≃ₗ[S] T ⊗[R] S :=
  { (Algebra.TensorProduct.comm R S T).toLinearEquiv with
    map_smul' := fun s x ↦ by
      change (Algebra.TensorProduct.comm R S T) (s • x) = s • (Algebra.TensorProduct.comm R S T) x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1 }

instance flat_tensor_right [Module.Flat R T] : Module.Flat S (T ⊗[R] S) :=
  Module.Flat.of_linearEquiv (tensorCommLeft (R := R) (T := T) (S := S)).symm

def h1CotangentBaseChangeEquiv [Module.Flat R T] :
    (T ⊗[R] S) ⊗[S] Algebra.H1Cotangent R S ≃ₗ[T ⊗[R] S] Algebra.H1Cotangent T (T ⊗[R] S) := by
  refine LinearEquiv.ofBijective
    ((Algebra.H1Cotangent.map R T S (T ⊗[R] S)).liftBaseChange (T ⊗[R] S)) ?_
  let H := Algebra.H1Cotangent R S
  let E : T ⊗[R] H ≃ₗ[R] (T ⊗[R] S) ⊗[S] H :=
    TensorProduct.comm R T H ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange R S S H T).symm.restrictScalars R ≪≫ₗ
      (TensorProduct.comm S H (S ⊗[R] T)).restrictScalars R ≪≫ₗ
      (AlgebraTensorModule.congr (tensorCommLeft (R := R) (T := T) (S := S)) (LinearEquiv.refl S H)).restrictScalars R
  have key : ∀ z, (Algebra.H1Cotangent.map R T S (T ⊗[R] S)).liftBaseChange (T ⊗[R] S) (E z) =
      Algebra.tensorH1CotangentOfFlat R S T z := by
    intro z
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t h =>
      rw [Algebra.tensorH1CotangentOfFlat_tmul]
      simp [E, tensorCommLeft, LinearMap.liftBaseChange_tmul]
      change (algebraMap T (T ⊗[R] S) t) • _ = _
      exact algebraMap_smul _ _ _
  have hE : ((Algebra.H1Cotangent.map R T S (T ⊗[R] S)).liftBaseChange (T ⊗[R] S)) =
      (Algebra.tensorH1CotangentOfFlat R S T) ∘ E.symm := by
    funext y
    obtain ⟨z, rfl⟩ := E.surjective y
    simp [key]
  rw [hE]
  exact (Algebra.tensorH1CotangentOfFlat R S T).bijective.comp E.symm.bijective

theorem mem_smoothLocus_tensor_iff [Module.Flat R T] [Algebra.FinitePresentation R S]
    (Q : PrimeSpectrum (T ⊗[R] S)) :
    Q ∈ Algebra.smoothLocus T (T ⊗[R] S) ↔
      PrimeSpectrum.comap (algebraMap S (T ⊗[R] S)) Q ∈ Algebra.smoothLocus R S := by
  rw [Algebra.smoothLocus_eq_compl_support_inter, Algebra.smoothLocus_eq_compl_support_inter,
    Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_compl_iff]
  refine and_congr ?_ ?_
  · rw [← (h1CotangentBaseChangeEquiv (R := R) (T := T) (S := S)).support_eq]
    exact notMem_support_baseChange_iff Q
  · rw [Module.freeLocus_congr (KaehlerDifferential.tensorKaehlerEquiv R T S (T ⊗[R] S)).symm]
    exact mem_freeLocus_baseChange_iff Q

end

section

variable {B B' L L' : Type*} [CommRing B] [CommRing B'] [CommRing L] [CommRing L']
  [Algebra B L] [Algebra B' L']

theorem formallySmooth_transport (e : B ≃+* B') (φ : L ≃+* L')
    (h : ∀ b, φ (algebraMap B L b) = algebraMap B' L' (e b)) (H : Algebra.FormallySmooth B L) :
    Algebra.FormallySmooth B' L' := by
  letI : Algebra B' B := e.symm.toRingHom.toAlgebra
  letI : Algebra B' L := ((algebraMap B L).comp e.symm.toRingHom).toAlgebra
  haveI : IsScalarTower B' B L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI := H
  haveI : Algebra.FormallySmooth B' B :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e.symm) (fun _ ↦ rfl) : B' ≃ₐ[B'] B)
  haveI : Algebra.FormallySmooth B' L := Algebra.FormallySmooth.comp B' B L
  exact Algebra.FormallySmooth.of_equiv
    (AlgEquiv.ofRingEquiv (f := φ) (fun x ↦ (h (e.symm x)).trans (by simp)) : L ≃ₐ[B'] L')

variable {C C' : Type*} [CommRing C] [CommRing C'] [Algebra B C] [Algebra B' C']

theorem mem_smoothLocus_transport (e : B ≃+* B') (φ : C ≃+* C')
    (h : ∀ b, φ (algebraMap B C b) = algebraMap B' C' (e b)) (P : PrimeSpectrum C)
    (hP : P ∈ Algebra.smoothLocus B C) :
    PrimeSpectrum.comap φ.symm.toRingHom P ∈ Algebra.smoothLocus B' C' := by
  have hM : P.asIdeal.primeCompl.map φ.toMonoidHom =
      (PrimeSpectrum.comap φ.symm.toRingHom P).asIdeal.primeCompl := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [Ideal.primeCompl] using hy
    · intro hx
      exact ⟨φ.symm x, by simpa [Ideal.primeCompl] using hx, by simp⟩
  have hP' : Algebra.FormallySmooth B (Localization.AtPrime P.asIdeal) := hP
  refine formallySmooth_transport e
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P.asIdeal)
      (Localization.AtPrime (PrimeSpectrum.comap φ.symm.toRingHom P).asIdeal) φ hM) (fun b ↦ ?_) hP'
  rw [IsScalarTower.algebraMap_apply B C (Localization.AtPrime P.asIdeal),
    IsScalarTower.algebraMap_apply B' C' (Localization.AtPrime (PrimeSpectrum.comap φ.symm.toRingHom P).asIdeal),
    IsLocalization.ringEquivOfRingEquiv_eq, h]

end

section

theorem matrix_map_inv {D D' : Type*} [CommRing D] [CommRing D'] (φ : D →+* D') {n : ℕ}
    (M : Matrix (Fin n) (Fin n) D) (hM : IsUnit M.det) : (M⁻¹).map φ = (M.map φ)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hM, Matrix.map_one _ φ.map_zero φ.map_one]

theorem matrix_map_map {D D' D'' : Type*} [CommRing D] [CommRing D'] [CommRing D''] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) D) (φ : D →+* D') (ψ : D' →+* D'') :
    (M.map φ).map ψ = M.map (ψ.comp φ) := by
  ext i j
  rfl

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

theorem isPointOf_comp {I : Ideal (FrameGroupoidRing k R r)} {D D' : Type u} [CommRing D] [CommRing D']
    {x : FrameGroupoidRing k R r →+* D} (hx : IsPointOf I x) (φ : D →+* D') : IsPointOf I (φ.comp x) := by
  intro a ha
  have h := RingHom.mem_ker.mp (hx ha)
  exact RingHom.mem_ker.mpr (by simp [h])

variable (I : Ideal (FrameGroupoidRing k R r)) (f : R)

def universalPoint : FrameGroupoidRing k R r →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp (Ideal.Quotient.mk (separablePart k R r I))

@[simp] theorem pointSource_universalPoint : pointSource (universalPoint I f) = sourceAway k R r I f := rfl
@[simp] theorem pointTarget_universalPoint : pointTarget (universalPoint I f) = targetAway k R r I f := rfl

theorem isPointOf_universalPoint : IsPointOf (separablePart k R r I) (universalPoint I f) := by
  intro a ha
  rw [RingHom.mem_ker, universalPoint, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

theorem isUnit_sourceAway_targetAway : IsUnit (sourceAway k R r I f f) ∧ IsUnit (targetAway k R r I f f) := by
  have e : sourceAway k R r I f f * targetAway k R r I f f =
      algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f)
        (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f)) := by
    simp only [sourceAway, targetAway, RingHom.comp_apply, map_mul]
  have h0 : IsUnit (algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f)
      (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [← e] at h0
  exact ⟨isUnit_of_mul_isUnit_left h0, isUnit_of_mul_isUnit_right h0⟩

variable {I f}

def liftPoint {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D) (hx : IsPointOf (separablePart k R r I) x)
    (hs : IsUnit (pointSource x f)) (ht : IsUnit (pointTarget x f)) : SeparablePartAway k R r I f →+* D :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
    (g := Ideal.Quotient.lift _ x fun a ha ↦ RingHom.mem_ker.mp (hx ha)) (by
      rw [Ideal.Quotient.lift_mk, map_mul]; exact hs.mul ht)

@[simp] theorem liftPoint_comp_universalPoint {D : Type u} [CommRing D] (x : FrameGroupoidRing k R r →+* D)
    (hx : IsPointOf (separablePart k R r I) x) (hs : IsUnit (pointSource x f)) (ht : IsUnit (pointTarget x f)) :
    (liftPoint x hx hs ht).comp (universalPoint I f) = x := by
  refine RingHom.ext fun a ↦ ?_
  simp only [liftPoint, universalPoint, RingHom.comp_apply, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

theorem separablePartAway_ext {D : Type u} [CommRing D] {φ ψ : SeparablePartAway k R r I f →+* D}
    (h : φ.comp (universalPoint I f) = ψ.comp (universalPoint I f)) : φ = ψ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f)))
  apply Ideal.Quotient.ringHom_ext
  rw [RingHom.comp_assoc, RingHom.comp_assoc]
  exact h

theorem separablePartAway_ext' {D : Type u} [CommRing D] {φ ψ : SeparablePartAway k R r I f →+* D}
    (hs : φ.comp (sourceAway k R r I f) = ψ.comp (sourceAway k R r I f))
    (ht : φ.comp (targetAway k R r I f) = ψ.comp (targetAway k R r I f))
    (hm : (pointMatrix (universalPoint I f)).map φ = (pointMatrix (universalPoint I f)).map ψ) : φ = ψ := by
  apply separablePartAway_ext
  apply point_ext
  · rw [pointSource_comp, pointSource_comp, pointSource_universalPoint, hs]
  · rw [pointTarget_comp, pointTarget_comp, pointTarget_universalPoint, ht]
  · rw [pointMatrix_comp, pointMatrix_comp, hm]

theorem targetAway_algebraMap_eq_sourceAway : ∀ c : k, targetAway k R r I f (algebraMap k R c) = sourceAway k R r I f (algebraMap k R c) := by
  intro c
  have h := pointSource_pointTarget_algebraMap (universalPoint I f) c
  rw [pointSource_universalPoint, pointTarget_universalPoint] at h
  exact h.symm

variable (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I))
include hgrp

def identityArrow {D : Type u} [CommRing D] (τ : R →+* D) (hτ : IsUnit (τ f)) : SeparablePartAway k R r I f →+* D :=
  liftPoint (framePoint τ τ (fun _ ↦ rfl) (1 : Matrix (Fin r) (Fin r) D) (by simp))
    (hgrp.1 D _ (by simpa using hτ) (by simp) (by simp)) (by simpa using hτ) (by simpa using hτ)

theorem identityArrow_comp_universalPoint {D : Type u} [CommRing D] (τ : R →+* D) (hτ : IsUnit (τ f)) :
    (identityArrow hgrp τ hτ).comp (universalPoint I f) = framePoint τ τ (fun _ ↦ rfl) (1 : Matrix (Fin r) (Fin r) D) (by simp) := by
  exact liftPoint_comp_universalPoint _ _ _ _

@[simp] theorem identityArrow_comp_sourceAway {D : Type u} [CommRing D] (τ : R →+* D) (hτ : IsUnit (τ f)) :
    (identityArrow hgrp τ hτ).comp (sourceAway k R r I f) = τ := by
  have h := congrArg pointSource (identityArrow_comp_universalPoint hgrp τ hτ)
  rwa [pointSource_comp, pointSource_universalPoint, pointSource_framePoint] at h

@[simp] theorem identityArrow_comp_targetAway {D : Type u} [CommRing D] (τ : R →+* D) (hτ : IsUnit (τ f)) :
    (identityArrow hgrp τ hτ).comp (targetAway k R r I f) = τ := by
  have h := congrArg pointTarget (identityArrow_comp_universalPoint hgrp τ hτ)
  rwa [pointTarget_comp, pointTarget_universalPoint, pointTarget_framePoint] at h

@[simp] theorem pointMatrix_identityArrow {D : Type u} [CommRing D] (τ : R →+* D) (hτ : IsUnit (τ f)) :
    (pointMatrix (universalPoint I f)).map (identityArrow hgrp τ hτ) = 1 := by
  have h := congrArg pointMatrix (identityArrow_comp_universalPoint hgrp τ hτ)
  rwa [pointMatrix_comp, pointMatrix_framePoint] at h

theorem comp_identityArrow {D D' : Type u} [CommRing D] [CommRing D'] (τ : R →+* D) (hτ : IsUnit (τ f))
    (φ : D →+* D') : φ.comp (identityArrow hgrp τ hτ) = identityArrow hgrp (φ.comp τ) (hτ.map φ) := by
  apply separablePartAway_ext'
  · rw [RingHom.comp_assoc, identityArrow_comp_sourceAway, identityArrow_comp_sourceAway]
  · rw [RingHom.comp_assoc, identityArrow_comp_targetAway, identityArrow_comp_targetAway]
  · rw [← matrix_map_map, pointMatrix_identityArrow, pointMatrix_identityArrow,
      Matrix.map_one _ φ.map_zero φ.map_one]

def inverseMap : SeparablePartAway k R r I f →+* SeparablePartAway k R r I f :=
  liftPoint (framePoint (targetAway k R r I f) (sourceAway k R r I f) (targetAway_algebraMap_eq_sourceAway (I := I) (f := f)) (pointMatrix (universalPoint I f))⁻¹
      (Matrix.isUnit_nonsing_inv_det _ (isUnit_det_pointMatrix _)))
    (hgrp.2.2 _ (universalPoint I f) _ (isUnit_sourceAway_targetAway I f).1 (isUnit_sourceAway_targetAway I f).2 (by simp) (by simp)
      (by simp [Matrix.nonsing_inv_mul _ (isUnit_det_pointMatrix _)]) (isPointOf_universalPoint I f))
    (by simpa using (isUnit_sourceAway_targetAway I f).2) (by simpa using (isUnit_sourceAway_targetAway I f).1)

theorem inverseMap_comp_universalPoint : (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp).comp (universalPoint I f) = framePoint (targetAway k R r I f) (sourceAway k R r I f)
    (targetAway_algebraMap_eq_sourceAway (I := I) (f := f)) (pointMatrix (universalPoint I f))⁻¹
      (Matrix.isUnit_nonsing_inv_det _ (isUnit_det_pointMatrix _)) := by
  exact liftPoint_comp_universalPoint _ _ _ _

@[simp] theorem inverseMap_comp_sourceAway : (inverseMap hgrp).comp (sourceAway k R r I f) = targetAway k R r I f := by
  have h := congrArg pointSource (inverseMap_comp_universalPoint hgrp)
  rwa [pointSource_comp, pointSource_universalPoint, pointSource_framePoint] at h

@[simp] theorem inverseMap_comp_targetAway : (inverseMap hgrp).comp (targetAway k R r I f) = sourceAway k R r I f := by
  have h := congrArg pointTarget (inverseMap_comp_universalPoint hgrp)
  rwa [pointTarget_comp, pointTarget_universalPoint, pointTarget_framePoint] at h

@[simp] theorem pointMatrix_inverseMap : (pointMatrix (universalPoint I f)).map (inverseMap hgrp) = (pointMatrix (universalPoint I f))⁻¹ := by
  have h := congrArg pointMatrix (inverseMap_comp_universalPoint hgrp)
  rwa [pointMatrix_comp, pointMatrix_framePoint] at h

theorem inverseMap_inverseMap : (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp) = RingHom.id _ := by
  apply separablePartAway_ext'
  · rw [RingHom.comp_assoc, inverseMap_comp_sourceAway, inverseMap_comp_targetAway, RingHom.id_comp]
  · rw [RingHom.comp_assoc, inverseMap_comp_targetAway, inverseMap_comp_sourceAway, RingHom.id_comp]
  · rw [← matrix_map_map, pointMatrix_inverseMap, matrix_map_inv _ _ (isUnit_det_pointMatrix _),
      pointMatrix_inverseMap, Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_pointMatrix _)]
    ext i j
    rfl

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}
variable (I : Ideal (FrameGroupoidRing k R r)) (f : R)

def SourceSide : Type u := SeparablePartAway k R r I f
def TargetSide : Type u := SeparablePartAway k R r I f

set_option synthInstance.maxHeartbeats 200000 in
instance instCommRingSourceSide : CommRing (SourceSide I f) := inferInstanceAs (CommRing (SeparablePartAway k R r I f))
set_option synthInstance.maxHeartbeats 200000 in
instance instCommRingTargetSide : CommRing (TargetSide I f) := inferInstanceAs (CommRing (SeparablePartAway k R r I f))
instance instAlgebraSourceSide : Algebra R (SourceSide I f) := (sourceAway k R r I f).toAlgebra
instance instAlgebraTargetSide : Algebra R (TargetSide I f) := (targetAway k R r I f).toAlgebra

abbrev ComposablePairs : Type u := TargetSide I f ⊗[R] SourceSide I f

attribute [local instance] Algebra.TensorProduct.rightAlgebra

def firstFactor : SeparablePartAway k R r I f →+* ComposablePairs I f := algebraMap (TargetSide I f) (ComposablePairs I f)
def secondFactor : SeparablePartAway k R r I f →+* ComposablePairs I f := algebraMap (SourceSide I f) (ComposablePairs I f)

theorem firstFactor_apply (x : SeparablePartAway k R r I f) :
    @Eq (ComposablePairs I f) (firstFactor I f x) ((x : TargetSide I f) ⊗ₜ[R] (1 : SourceSide I f)) := rfl
theorem secondFactor_apply (x : SeparablePartAway k R r I f) :
    @Eq (ComposablePairs I f) (secondFactor I f x) ((1 : TargetSide I f) ⊗ₜ[R] (x : SourceSide I f)) := rfl

theorem firstFactor_targetAway : (firstFactor I f).comp (targetAway k R r I f) = (secondFactor I f).comp (sourceAway k R r I f) := by
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, firstFactor_apply, secondFactor_apply]
  have h1 : (targetAway k R r I f x : TargetSide I f) = x • (1 : TargetSide I f) := by
    rw [Algebra.smul_def, mul_one]; rfl
  have h2 : (sourceAway k R r I f x : SourceSide I f) = x • (1 : SourceSide I f) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [h1, h2, TensorProduct.smul_tmul]

variable {I f}

def pairLift {D : Type u} [CommRing D] (a b : SeparablePartAway k R r I f →+* D)
    (hab : a.comp (targetAway k R r I f) = b.comp (sourceAway k R r I f)) : ComposablePairs I f →+* D :=
  letI : Algebra R D := (a.comp (targetAway k R r I f)).toAlgebra
  (Algebra.TensorProduct.productMap (R := R)
    ({ toRingHom := (a : TargetSide I f →+* D), commutes' := fun _ ↦ rfl } : TargetSide I f →ₐ[R] D)
    ({ toRingHom := (b : SourceSide I f →+* D), commutes' := fun x ↦ (RingHom.congr_fun hab x).symm } :
      SourceSide I f →ₐ[R] D)).toRingHom

@[simp] theorem pairLift_comp_firstFactor {D : Type u} [CommRing D] (a b : SeparablePartAway k R r I f →+* D)
    (hab : a.comp (targetAway k R r I f) = b.comp (sourceAway k R r I f)) : (pairLift a b hab).comp (firstFactor I f) = a := by
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, firstFactor_apply]
  letI : Algebra R D := (a.comp (targetAway k R r I f)).toAlgebra
  simp only [pairLift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  erw [Algebra.TensorProduct.productMap_apply_tmul]
  simp
  rfl

@[simp] theorem pairLift_comp_secondFactor {D : Type u} [CommRing D] (a b : SeparablePartAway k R r I f →+* D)
    (hab : a.comp (targetAway k R r I f) = b.comp (sourceAway k R r I f)) : (pairLift a b hab).comp (secondFactor I f) = b := by
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, secondFactor_apply]
  letI : Algebra R D := (a.comp (targetAway k R r I f)).toAlgebra
  simp only [pairLift, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  erw [Algebra.TensorProduct.productMap_apply_tmul]
  simp
  rfl

theorem composablePairs_ext {D : Type u} [CommRing D] {φ ψ : ComposablePairs I f →+* D}
    (hG : φ.comp (firstFactor I f) = ψ.comp (firstFactor I f)) (hH : φ.comp (secondFactor I f) = ψ.comp (secondFactor I f)) : φ = ψ := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b =>
    have e : (a ⊗ₜ[R] b : ComposablePairs I f) = firstFactor I f a * secondFactor I f b := by
      show _ = (a ⊗ₜ[R] (1 : SourceSide I f)) * ((1 : TargetSide I f) ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h1 : φ (firstFactor I f a) = ψ (firstFactor I f a) := RingHom.congr_fun hG a
    have h2 : φ (secondFactor I f b) = ψ (secondFactor I f b) := RingHom.congr_fun hH b
    rw [e, map_mul φ, map_mul ψ, h1, h2]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I))

theorem composedPoint_algebraMap_eq : ∀ c : k, (firstFactor I f).comp (sourceAway k R r I f) (algebraMap k R c) =
    (secondFactor I f).comp (targetAway k R r I f) (algebraMap k R c) := by
  intro c
  have h1 := RingHom.congr_fun (firstFactor_targetAway I f) (algebraMap k R c)
  simp only [RingHom.comp_apply] at h1 ⊢
  rw [← targetAway_algebraMap_eq_sourceAway (I := I) (f := f) c, h1, targetAway_algebraMap_eq_sourceAway]

theorem isUnit_det_pointMatrix_map (φ : SeparablePartAway k R r I f →+* ComposablePairs I f) : IsUnit ((pointMatrix (universalPoint I f)).map φ).det := by
  have h := (isUnit_det_pointMatrix (universalPoint I f)).map φ
  rw [RingHom.map_det] at h
  exact h

def composedPoint : FrameGroupoidRing k R r →+* ComposablePairs I f :=
  framePoint ((firstFactor I f).comp (sourceAway k R r I f)) ((secondFactor I f).comp (targetAway k R r I f)) composedPoint_algebraMap_eq
    ((pointMatrix (universalPoint I f)).map (secondFactor I f) * (pointMatrix (universalPoint I f)).map (firstFactor I f))
    (by rw [Matrix.det_mul]; exact (isUnit_det_pointMatrix_map _).mul (isUnit_det_pointMatrix_map _))

include hgrp in
theorem isPointOf_composedPoint : IsPointOf (separablePart k R r I) (composedPoint (I := I) (f := f)) := by
  refine hgrp.2.1 _ ((firstFactor I f).comp (universalPoint I f)) ((secondFactor I f).comp (universalPoint I f)) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (isPointOf_comp (isPointOf_universalPoint I f) _) (isPointOf_comp (isPointOf_universalPoint I f) _)
  · simpa using (isUnit_sourceAway_targetAway I f).1.map (firstFactor I f)
  · simpa using (isUnit_sourceAway_targetAway I f).2.map (firstFactor I f)
  · simpa using (isUnit_sourceAway_targetAway I f).2.map (secondFactor I f)
  · simp [firstFactor_targetAway]
  · simp [composedPoint]
  · simp [composedPoint]
  · simp [composedPoint]

def composition : SeparablePartAway k R r I f →+* ComposablePairs I f :=
  liftPoint composedPoint (isPointOf_composedPoint hgrp) (by simpa [composedPoint] using (isUnit_sourceAway_targetAway I f).1.map (firstFactor I f))
    (by simpa [composedPoint] using (isUnit_sourceAway_targetAway I f).2.map (secondFactor I f))

theorem composition_comp_universalPoint : (composition hgrp).comp (universalPoint I f) = composedPoint := by
  exact liftPoint_comp_universalPoint _ _ _ _

theorem composition_sourceAway : (composition hgrp).comp (sourceAway k R r I f) = (firstFactor I f).comp (sourceAway k R r I f) := by
  have h := congrArg pointSource (composition_comp_universalPoint hgrp)
  simp only [pointSource_comp, pointSource_universalPoint, composedPoint, pointSource_framePoint] at h
  exact h

theorem composition_targetAway : (composition hgrp).comp (targetAway k R r I f) = (secondFactor I f).comp (targetAway k R r I f) := by
  have h := congrArg pointTarget (composition_comp_universalPoint hgrp)
  simp only [pointTarget_comp, pointTarget_universalPoint, composedPoint, pointTarget_framePoint] at h
  exact h

theorem pointMatrix_composition : (pointMatrix (universalPoint I f)).map (composition hgrp) =
    (pointMatrix (universalPoint I f)).map (secondFactor I f) * (pointMatrix (universalPoint I f)).map (firstFactor I f) := by
  have h := congrArg pointMatrix (composition_comp_universalPoint hgrp)
  simp only [pointMatrix_comp, composedPoint, pointMatrix_framePoint] at h
  exact h

theorem shear_compatible : ((firstFactor I f).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp)).comp (targetAway k R r I f) =
    (composition hgrp).comp (sourceAway k R r I f) := by
  rw [RingHom.comp_assoc, inverseMap_comp_targetAway, composition_sourceAway]

def shear : ComposablePairs I f →+* ComposablePairs I f := pairLift ((firstFactor I f).comp (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp)) (composition hgrp) (shear_compatible hgrp)

@[simp] theorem shear_comp_firstFactor : (shear hgrp).comp (firstFactor I f) = (firstFactor I f).comp (inverseMap hgrp) := by
  exact pairLift_comp_firstFactor _ _ _
@[simp] theorem shear_comp_secondFactor : (shear hgrp).comp (secondFactor I f) = composition hgrp := by
  exact pairLift_comp_secondFactor _ _ _

private theorem shear_comp_composition_aux : (shear hgrp).comp (composition hgrp) = secondFactor I f := by
  apply separablePartAway_ext'
  · rw [RingHom.comp_assoc, composition_sourceAway, ← RingHom.comp_assoc, shear_comp_firstFactor,
      RingHom.comp_assoc, inverseMap_comp_sourceAway, firstFactor_targetAway]
  · rw [RingHom.comp_assoc, composition_targetAway, ← RingHom.comp_assoc, shear_comp_secondFactor,
      composition_targetAway]
  · rw [← matrix_map_map, pointMatrix_composition, Matrix.map_mul, matrix_map_map, matrix_map_map,
      shear_comp_secondFactor, shear_comp_firstFactor, pointMatrix_composition, ← matrix_map_map,
      pointMatrix_inverseMap, matrix_map_inv _ _ (isUnit_det_pointMatrix _), mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_pointMatrix_map _), mul_one]

theorem shear_shear : (shear hgrp).comp (shear hgrp) = RingHom.id _ := by
  apply composablePairs_ext
  · rw [RingHom.comp_assoc, shear_comp_firstFactor, ← RingHom.comp_assoc, shear_comp_firstFactor,
      RingHom.comp_assoc, inverseMap_inverseMap, RingHom.comp_id, RingHom.id_comp]
  · rw [RingHom.comp_assoc, shear_comp_secondFactor, shear_comp_composition_aux, RingHom.id_comp]

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}
variable {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I))

attribute [local instance] Algebra.TensorProduct.rightAlgebra

def kernelPoint {K : Type u} [Field K] (φ : SeparablePartAway k R r I f →+* K) : PrimeSpectrum (SourceSide I f) :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

def kernelPointPairs {K : Type u} [Field K] (φ : ComposablePairs I f →+* K) : PrimeSpectrum (ComposablePairs I f) :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

theorem comap_kernelPointPairs_secondFactor {K : Type u} [Field K] (φ : ComposablePairs I f →+* K) :
    PrimeSpectrum.comap (algebraMap (SourceSide I f) (ComposablePairs I f)) (kernelPointPairs φ) = kernelPoint (φ.comp (secondFactor I f)) := by
  ext x
  simp only [kernelPointPairs, kernelPoint, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
  rfl

theorem comap_kernelPointPairs {K : Type u} [Field K] (φ : ComposablePairs I f →+* K) (ψ : ComposablePairs I f →+* ComposablePairs I f) :
    PrimeSpectrum.comap ψ (kernelPointPairs φ) = kernelPointPairs (φ.comp ψ) := by
  ext x
  simp [kernelPointPairs, RingHom.mem_ker]

def shearEquiv : ComposablePairs I f ≃+* ComposablePairs I f :=
  RingEquiv.ofRingHom (shear hgrp) (shear hgrp) (shear_shear hgrp) (shear_shear hgrp)

def inverseEquiv : TargetSide I f ≃+* TargetSide I f :=
  RingEquiv.ofRingHom (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.inverseMap hgrp) (inverseMap_inverseMap hgrp) (inverseMap_inverseMap hgrp)

theorem mem_smoothLocus_shear_iff (P : PrimeSpectrum (ComposablePairs I f)) :
    P ∈ Algebra.smoothLocus (TargetSide I f) (ComposablePairs I f) ↔
      PrimeSpectrum.comap (shear hgrp) P ∈ Algebra.smoothLocus (TargetSide I f) (ComposablePairs I f) := by
  have hsym : ((shearEquiv hgrp).symm : ComposablePairs I f ≃+* ComposablePairs I f).toRingHom = shear hgrp :=
    RingHom.ext fun _ ↦ rfl
  have hcompat : ∀ b : TargetSide I f, shearEquiv hgrp (algebraMap (TargetSide I f) (ComposablePairs I f) b) =
      algebraMap (TargetSide I f) (ComposablePairs I f) (inverseEquiv hgrp b) :=
    fun b ↦ RingHom.congr_fun (shear_comp_firstFactor hgrp) b
  have hinv : ∀ Q : PrimeSpectrum (ComposablePairs I f),
      PrimeSpectrum.comap (shear hgrp) (PrimeSpectrum.comap (shear hgrp) Q) = Q := by
    intro Q
    ext x
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    rw [← RingHom.comp_apply, shear_shear, RingHom.id_apply]
  constructor
  · intro hP
    have h := mem_smoothLocus_transport (inverseEquiv hgrp) (shearEquiv hgrp) hcompat P hP
    rwa [hsym] at h
  · intro hP
    have h := mem_smoothLocus_transport (inverseEquiv hgrp) (shearEquiv hgrp) hcompat _ hP
    rwa [hsym, hinv] at h

def residueOfPoint (z : PrimeSpectrum (SourceSide I f)) : SeparablePartAway k R r I f →+* z.asIdeal.ResidueField :=
  algebraMap (SourceSide I f) z.asIdeal.ResidueField

theorem kernelPoint_residueOfPoint (z : PrimeSpectrum (SourceSide I f)) : kernelPoint (residueOfPoint z) = z := by
  apply PrimeSpectrum.ext
  exact Ideal.ker_algebraMap_residueField z.asIdeal

theorem isUnit_residueOfPoint_targetAway (z : PrimeSpectrum (SourceSide I f)) : IsUnit ((residueOfPoint z).comp (targetAway k R r I f) f) := by
  exact (isUnit_sourceAway_targetAway I f).2.map (residueOfPoint z)

def identityAt (z : PrimeSpectrum (SourceSide I f)) : SeparablePartAway k R r I f →+* z.asIdeal.ResidueField :=
  identityArrow hgrp ((residueOfPoint z).comp (targetAway k R r I f)) (isUnit_residueOfPoint_targetAway z)

theorem identityAt_comp_sourceAway (z : PrimeSpectrum (SourceSide I f)) :
    (identityAt hgrp z).comp (sourceAway k R r I f) = (residueOfPoint z).comp (targetAway k R r I f) := by
  exact identityArrow_comp_sourceAway hgrp _ _

theorem identityAt_comp_targetAway (z : PrimeSpectrum (SourceSide I f)) :
    (identityAt hgrp z).comp (targetAway k R r I f) = (residueOfPoint z).comp (targetAway k R r I f) := by
  exact identityArrow_comp_targetAway hgrp _ _

theorem pointMatrix_identityAt (z : PrimeSpectrum (SourceSide I f)) : (pointMatrix (universalPoint I f)).map (identityAt hgrp z) = 1 := by
  exact pointMatrix_identityArrow hgrp _ _

def pairsResidue (z : PrimeSpectrum (SourceSide I f)) : ComposablePairs I f →+* z.asIdeal.ResidueField :=
  pairLift (residueOfPoint z) (identityAt hgrp z) (identityAt_comp_sourceAway hgrp z).symm

theorem pairsResidue_comp_composition (z : PrimeSpectrum (SourceSide I f)) : (pairsResidue hgrp z).comp (composition hgrp) = residueOfPoint z := by
  apply separablePartAway_ext'
  · rw [RingHom.comp_assoc, composition_sourceAway, ← RingHom.comp_assoc, pairsResidue, pairLift_comp_firstFactor]
  · rw [RingHom.comp_assoc, composition_targetAway, ← RingHom.comp_assoc, pairsResidue, pairLift_comp_secondFactor,
      identityAt_comp_targetAway]
  · rw [← matrix_map_map, pointMatrix_composition, Matrix.map_mul, matrix_map_map, matrix_map_map, pairsResidue,
      pairLift_comp_secondFactor, pairLift_comp_firstFactor, pointMatrix_identityAt, one_mul]

theorem mem_smoothLocus_iff_identityAt [Module.Flat R (TargetSide I f)] [Algebra.FinitePresentation R (SourceSide I f)]
    (z : PrimeSpectrum (SourceSide I f)) :
    z ∈ Algebra.smoothLocus R (SourceSide I f) ↔ kernelPoint (identityAt hgrp z) ∈ Algebra.smoothLocus R (SourceSide I f) := by
  have h1 : PrimeSpectrum.comap (algebraMap (SourceSide I f) (ComposablePairs I f))
      (kernelPointPairs (pairsResidue hgrp z)) = kernelPoint (identityAt hgrp z) := by
    rw [comap_kernelPointPairs_secondFactor, pairsResidue, pairLift_comp_secondFactor]
  have h2 : PrimeSpectrum.comap (algebraMap (SourceSide I f) (ComposablePairs I f))
      (PrimeSpectrum.comap (shear hgrp) (kernelPointPairs (pairsResidue hgrp z))) = z := by
    rw [comap_kernelPointPairs, comap_kernelPointPairs_secondFactor, RingHom.comp_assoc, shear_comp_secondFactor,
      pairsResidue_comp_composition, kernelPoint_residueOfPoint]
  have e1 := mem_smoothLocus_tensor_iff (R := R) (T := TargetSide I f) (S := SourceSide I f)
    (PrimeSpectrum.comap (shear hgrp) (kernelPointPairs (pairsResidue hgrp z)))
  have e2 := mem_smoothLocus_tensor_iff (R := R) (T := TargetSide I f) (S := SourceSide I f)
    (kernelPointPairs (pairsResidue hgrp z))
  rw [h2] at e1
  rw [h1] at e2
  rw [← e1, ← e2]
  exact (mem_smoothLocus_shear_iff hgrp _).symm

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

theorem sourceAway_finiteType [Algebra.FiniteType k R] (I : Ideal (FrameGroupoidRing k R r)) (f : R) :
    (sourceAway k R r I f).FiniteType := by
  have h1 : (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have h2 : (MvPolynomial.C : R ⊗[k] R →+* MvPolynomial (Fin r × Fin r) (R ⊗[k] R)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  have h3 : (algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)).FiniteType := by
    have : Algebra.FinitePresentation (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r) :=
      IsLocalization.Away.finitePresentation (genericMatrixPolynomial k R r).det
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have h4 : (Ideal.Quotient.mk (separablePart k R r I)).FiniteType :=
    RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
  have h5 : (algebraMap (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f)).FiniteType := by
    have : Algebra.FinitePresentation (FrameGroupoidRing k R r ⧸ separablePart k R r I) (SeparablePartAway k R r I f) :=
      IsLocalization.Away.finitePresentation
        (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

instance instFinitePresentationSourceSideOfFiniteType [Algebra.FiniteType k R] (I : Ideal (FrameGroupoidRing k R r)) (f : R) :
    Algebra.FinitePresentation R (SourceSide I f) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  exact RingHom.FinitePresentation.of_finiteType.mp (sourceAway_finiteType I f)

variable {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I))

include hgrp in
theorem identityArrow_congr {D : Type u} [CommRing D] {τ τ' : R →+* D} (hτ : IsUnit (τ f)) (hτ' : IsUnit (τ' f))
    (h : τ = τ') : identityArrow hgrp τ hτ = identityArrow hgrp τ' hτ' := by
  subst h
  rfl

def identityAway : SeparablePartAway k R r I f →+* Localization.Away f :=
  identityArrow hgrp (algebraMap R (Localization.Away f)) (IsLocalization.Away.algebraMap_isUnit f)

def residueAway (z : PrimeSpectrum (SourceSide I f)) : Localization.Away f →+* z.asIdeal.ResidueField :=
  IsLocalization.Away.lift f (isUnit_residueOfPoint_targetAway z)

theorem identityAt_eq (z : PrimeSpectrum (SourceSide I f)) : identityAt hgrp z = (residueAway z).comp (identityAway hgrp) := by
  rw [identityAway, comp_identityArrow]
  apply identityArrow_congr
  exact (IsLocalization.Away.lift_comp (x := f) (hg := isUnit_residueOfPoint_targetAway z)).symm

def kernelPointAway {K : Type u} [Field K] (φ : Localization.Away f →+* K) : PrimeSpectrum (Localization.Away f) :=
  ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩

theorem kernelPoint_identityAt (z : PrimeSpectrum (SourceSide I f)) :
    kernelPoint (identityAt hgrp z) = PrimeSpectrum.comap (identityAway hgrp : SourceSide I f →+* Localization.Away f) (kernelPointAway (residueAway z)) := by
  ext x
  simp only [kernelPoint, kernelPointAway, identityAt_eq, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
    RingHom.mem_ker, RingHom.comp_apply]
  exact Iff.rfl

theorem isSubgroupoidAway_mul {J : Ideal (FrameGroupoidRing k R r)} (h : IsSubgroupoidAway k R r f J) (a : R) :
    IsSubgroupoidAway k R r (f * a) J := by
  unfold IsSubgroupoidAway at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ {D : Type u} [CommRing D] (g : R →+* D), IsUnit (g (f * a)) → IsUnit (g f) :=
    fun g hg ↦ isUnit_of_mul_isUnit_left (by rwa [map_mul] at hg)
  refine ⟨?_, ?_, ?_⟩
  · intro D _ x hs hst hm
    exact h1 D x (key _ hs) hst hm
  · intro D _ x y z hxs hxt hyt hxy hzs hzt hzm px py
    exact h2 D x y z (key _ hxs) (key _ hxt) (key _ hyt) hxy hzs hzt hzm px py
  · intro D _ x z hs ht hzs hzt hm px
    exact h3 D x z (key _ hs) (key _ ht) hzs hzt hm px

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}
variable {I : Ideal (FrameGroupoidRing k R r)} {f : R} (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I)) (a : R)

def sourceTargetProduct : SourceSide I f := sourceAway k R r I f a * targetAway k R r I f a

theorem isUnit_source_target_mul : (IsUnit (sourceAway k R r I (f * a) f) ∧ IsUnit (targetAway k R r I (f * a) f)) ∧
    (IsUnit (sourceAway k R r I (f * a) a) ∧ IsUnit (targetAway k R r I (f * a) a)) := by
  obtain ⟨hs, ht⟩ := isUnit_sourceAway_targetAway I (f * a)
  rw [map_mul (sourceAway k R r I (f * a))] at hs
  rw [map_mul (targetAway k R r I (f * a))] at ht
  exact ⟨⟨isUnit_of_mul_isUnit_left hs, isUnit_of_mul_isUnit_left ht⟩,
    ⟨isUnit_of_mul_isUnit_right hs, isUnit_of_mul_isUnit_right ht⟩⟩

def restrictAway : SeparablePartAway k R r I f →+* SeparablePartAway k R r I (f * a) :=
  liftPoint (universalPoint I (f * a)) (isPointOf_universalPoint I (f * a)) (isUnit_source_target_mul a).1.1 (isUnit_source_target_mul a).1.2

theorem restrictAway_universalPoint : (restrictAway (I := I) (f := f) a).comp (universalPoint I f) = universalPoint I (f * a) := by
  exact liftPoint_comp_universalPoint _ _ _ _

theorem restrictAway_sourceAway : (restrictAway (I := I) (f := f) a).comp (sourceAway k R r I f) = sourceAway k R r I (f * a) := by
  have h := congrArg pointSource (restrictAway_universalPoint (I := I) (f := f) a)
  rwa [pointSource_comp, pointSource_universalPoint, pointSource_universalPoint] at h

theorem restrictAway_targetAway : (restrictAway (I := I) (f := f) a).comp (targetAway k R r I f) = targetAway k R r I (f * a) := by
  have h := congrArg pointTarget (restrictAway_universalPoint (I := I) (f := f) a)
  rwa [pointTarget_comp, pointTarget_universalPoint, pointTarget_universalPoint] at h

theorem isUnit_restrictAway_sourceTargetProduct : IsUnit (restrictAway (I := I) (f := f) a (sourceTargetProduct a)) := by
  have h1 := RingHom.congr_fun (restrictAway_sourceAway (I := I) (f := f) a) a
  have h2 := RingHom.congr_fun (restrictAway_targetAway (I := I) (f := f) a) a
  simp only [RingHom.comp_apply] at h1 h2
  rw [sourceTargetProduct, map_mul (restrictAway (I := I) (f := f) a), h1, h2]
  exact (isUnit_source_target_mul (I := I) (f := f) a).2.1.mul (isUnit_source_target_mul (I := I) (f := f) a).2.2

def awayProductInv : Localization.Away (sourceTargetProduct (I := I) (f := f) a) →+* SeparablePartAway k R r I (f * a) :=
  IsLocalization.Away.lift (sourceTargetProduct a) (g := restrictAway a) (isUnit_restrictAway_sourceTargetProduct a)

def toAwayProduct : SeparablePartAway k R r I f →+* Localization.Away (sourceTargetProduct (I := I) (f := f) a) :=
  algebraMap (SourceSide I f) (Localization.Away (sourceTargetProduct (I := I) (f := f) a))

set_option maxHeartbeats 1000000 in
theorem awayProductInv_comp : (awayProductInv (I := I) (f := f) a).comp (toAwayProduct a) = restrictAway a := by
  exact IsLocalization.Away.lift_comp (x := sourceTargetProduct (I := I) (f := f) a)
    (hg := isUnit_restrictAway_sourceTargetProduct a)

theorem isUnit_toAwayProduct_sourceTargetProduct : IsUnit (toAwayProduct (I := I) (f := f) a (sourceAway k R r I f a)) ∧
    IsUnit (toAwayProduct (I := I) (f := f) a (targetAway k R r I f a)) := by
  have h0 : IsUnit (algebraMap (SourceSide I f) (Localization.Away (sourceTargetProduct (I := I) (f := f) a))
      (sourceTargetProduct (I := I) (f := f) a)) := IsLocalization.Away.algebraMap_isUnit _
  have h : IsUnit (toAwayProduct (I := I) (f := f) a (sourceAway k R r I f a) *
      toAwayProduct (I := I) (f := f) a (targetAway k R r I f a)) := by
    rw [← map_mul]
    exact h0
  exact ⟨isUnit_of_mul_isUnit_left h, isUnit_of_mul_isUnit_right h⟩

def awayProductPoint : FrameGroupoidRing k R r →+* Localization.Away (sourceTargetProduct (I := I) (f := f) a) :=
  (toAwayProduct a).comp (universalPoint I f)

theorem isUnit_pointSource_awayProductPoint : IsUnit (pointSource (awayProductPoint (I := I) (f := f) a) (f * a)) := by
  rw [awayProductPoint, pointSource_comp, pointSource_universalPoint, RingHom.comp_apply,
    map_mul (sourceAway k R r I f), map_mul (toAwayProduct (I := I) (f := f) a)]
  exact ((isUnit_sourceAway_targetAway I f).1.map _).mul (isUnit_toAwayProduct_sourceTargetProduct a).1

theorem isUnit_pointTarget_awayProductPoint : IsUnit (pointTarget (awayProductPoint (I := I) (f := f) a) (f * a)) := by
  rw [awayProductPoint, pointTarget_comp, pointTarget_universalPoint, RingHom.comp_apply,
    map_mul (targetAway k R r I f), map_mul (toAwayProduct (I := I) (f := f) a)]
  exact ((isUnit_sourceAway_targetAway I f).2.map _).mul (isUnit_toAwayProduct_sourceTargetProduct a).2

def awayProductMap : SeparablePartAway k R r I (f * a) →+* Localization.Away (sourceTargetProduct (I := I) (f := f) a) :=
  liftPoint (f := f * a) (awayProductPoint a) (isPointOf_comp (isPointOf_universalPoint I f) _) (isUnit_pointSource_awayProductPoint a) (isUnit_pointTarget_awayProductPoint a)

theorem awayProductMap_universalPoint : (awayProductMap (I := I) (f := f) a).comp (universalPoint I (f * a)) = awayProductPoint a := by
  exact liftPoint_comp_universalPoint _ _ _ _

theorem awayProductInv_awayProductMap : (awayProductInv (I := I) (f := f) a).comp (awayProductMap a) = RingHom.id _ := by
  apply separablePartAway_ext
  rw [RingHom.comp_assoc, awayProductMap_universalPoint, awayProductPoint, ← RingHom.comp_assoc,
    awayProductInv_comp, restrictAway_universalPoint, RingHom.id_comp]

theorem awayProductMap_awayProductInv : (awayProductMap (I := I) (f := f) a).comp (awayProductInv a) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (sourceTargetProduct (I := I) (f := f) a))
  have e1 : (awayProductMap (I := I) (f := f) a).comp (restrictAway a) = toAwayProduct a := by
    apply separablePartAway_ext
    rw [RingHom.comp_assoc, restrictAway_universalPoint, awayProductMap_universalPoint, awayProductPoint]
  change ((awayProductMap a).comp (awayProductInv a)).comp (toAwayProduct a) = (RingHom.id _).comp (toAwayProduct a)
  rw [RingHom.comp_assoc, awayProductInv_comp, e1, RingHom.id_comp]

def awayProductEval : Localization.Away (sourceTargetProduct (I := I) (f := f) a) ≃+* SourceSide I (f * a) :=
  RingEquiv.ofRingHom (awayProductInv a) (awayProductMap a) (awayProductInv_awayProductMap a) (awayProductMap_awayProductInv a)

theorem awayProductEval_comp : (awayProductEval (I := I) (f := f) a).toRingHom.comp
    (algebraMap R (Localization.Away (sourceTargetProduct (I := I) (f := f) a))) = sourceAway k R r I (f * a) := by
  have e : algebraMap R (Localization.Away (sourceTargetProduct (I := I) (f := f) a)) =
      (toAwayProduct (I := I) (f := f) a).comp (sourceAway k R r I f) := by
    rw [IsScalarTower.algebraMap_eq R (SourceSide I f)]
    rfl
  rw [e, ← RingHom.comp_assoc]
  change ((awayProductInv (I := I) (f := f) a).comp (toAwayProduct a)).comp _ = _
  rw [awayProductInv_comp, restrictAway_sourceAway]

theorem sourceAway_smooth_mul [Algebra.FiniteType k R]
    (hz : ∀ z : PrimeSpectrum (SourceSide I f), targetAway k R r I f a ∉ z.asIdeal →
      z ∈ Algebra.smoothLocus R (SourceSide I f)) :
    (sourceAway k R r I (f * a)).Smooth := by
  have hsub : ↑(PrimeSpectrum.basicOpen (sourceTargetProduct (I := I) (f := f) a)) ⊆
      Algebra.smoothLocus R (SourceSide I f) := by
    intro z hz'
    apply hz
    intro ht
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hz'
    exact z.asIdeal.mul_mem_left _ ht
  have hsm : Algebra.Smooth R (Localization.Away (sourceTargetProduct (I := I) (f := f) a)) :=
    Algebra.basicOpen_subset_smoothLocus_iff_smooth.mp hsub
  rw [← awayProductEval_comp]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr hsm)
    (RingHom.Smooth.of_bijective (f := (awayProductEval (I := I) (f := f) a).toRingHom) (awayProductEval a).bijective)

end

end Translation

open Translation

theorem smooth_of_translation {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] {r : ℕ} (I : Ideal (FrameGroupoidRing k R r)) (f : R) (hf : f ≠ 0)
    (hs : (sourceAway k R r I f).Flat) (ht : (targetAway k R r I f).Flat)
    (hgrp : IsSubgroupoidAway k R r f (separablePart k R r I))
    (hsm : ∃ Q : PrimeSpectrum (SeparablePartAway k R r I f), letI := (sourceAway k R r I f).toAlgebra;
      Q ∈ Algebra.smoothLocus R (SeparablePartAway k R r I f)) :
    ∃ g : R, g ≠ 0 ∧ (sourceAway k R r I (f * g)).Smooth ∧ (targetAway k R r I (f * g)).Smooth := by
  haveI : Module.Flat R (TargetSide I f) := ht
  obtain ⟨Q, hQ⟩ := hsm
  have key : ∀ z : PrimeSpectrum (SourceSide I f), z ∈ Algebra.smoothLocus R (SourceSide I f) ↔
      kernelPointAway (residueAway z) ∈ (PrimeSpectrum.comap (identityAway hgrp : SourceSide I f →+* Localization.Away f)) ⁻¹'
        Algebra.smoothLocus R (SourceSide I f) := by
    intro z
    rw [mem_smoothLocus_iff_identityAt hgrp z, kernelPoint_identityAt]
    rfl
  have hU : IsOpen ((PrimeSpectrum.comap (identityAway hgrp : SourceSide I f →+* Localization.Away f)) ⁻¹'
      Algebra.smoothLocus R (SourceSide I f)) :=
    (PrimeSpectrum.continuous_comap _).isOpen_preimage _ Algebra.isOpen_smoothLocus
  obtain ⟨_, ⟨g, rfl⟩, hg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open ((key Q).mp hQ) hU
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) g
  dsimp only at hbs
  have hmem : ∀ p : PrimeSpectrum (Localization.Away f),
      algebraMap R (Localization.Away f) b ∉ p.asIdeal → g ∉ p.asIdeal := by
    intro p hp hgp
    apply hp
    rw [← IsLocalization.mk'_spec (Localization.Away f) b s, hbs]
    exact p.asIdeal.mul_mem_right _ hgp
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [IsLocalization.mk'_zero] at hbs
    rw [← hbs] at hg
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hg (zero_mem _)
  have hzb : ∀ z : PrimeSpectrum (SourceSide I f), targetAway k R r I f b ∉ z.asIdeal →
      z ∈ Algebra.smoothLocus R (SourceSide I f) := by
    intro z hz
    rw [key]
    apply hsub
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    apply hmem
    show algebraMap R (Localization.Away f) b ∉ RingHom.ker (residueAway z)
    rw [RingHom.mem_ker, residueAway, IsLocalization.Away.lift_eq, RingHom.comp_apply]
    intro h0
    apply hz
    rw [← kernelPoint_residueOfPoint z]
    exact RingHom.mem_ker.mpr h0
  have hgrp' := isSubgroupoidAway_mul hgrp b
  have hsA := sourceAway_smooth_mul (I := I) (f := f) b hzb
  refine ⟨b, hb0, hsA, ?_⟩
  rw [← inverseMap_comp_sourceAway hgrp']
  exact RingHom.Smooth.comp hsA
    (RingHom.Smooth.of_bijective (f := inverseMap hgrp') (inverseEquiv hgrp').bijective)

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
