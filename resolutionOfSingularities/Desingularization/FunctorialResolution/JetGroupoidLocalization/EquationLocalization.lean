import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.JetGroupoidLocalization

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution

noncomputable section

theorem isReduced_tensor_away_iff {R R' B C : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (f : R)
    [IsLocalization.Away f R'] [CommRing B] [CommRing C] [Algebra R B] [Algebra R' B]
    [IsScalarTower R R' B] [Algebra R C] [Algebra R' C] [IsScalarTower R R' C] :
    IsReduced (B ⊗[R] C) ↔ IsReduced (B ⊗[R'] C) := by
  have e := IsLocalization.algebraTensorEquiv (Submonoid.powers f) R' B C
  constructor
  · intro _
    exact isReduced_of_injective e e.injective
  · intro _
    exact isReduced_of_injective e.symm e.symm.injective

theorem away_injective {R R' : Type u} [CommRing R] [IsDomain R] [CommRing R'] (φ : R →+* R') (f : R)
    (hf : f ≠ 0) (h : @IsLocalization.Away R _ f R' _ φ.toAlgebra) : Function.Injective φ := by
  letI := φ.toAlgebra
  haveI := h
  exact IsLocalization.injective (M := Submonoid.powers f) R' (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

theorem exists_fractionRing_equiv {R R' : Type u} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
    (φ : R →+* R') (f : R) (hf : f ≠ 0) (h : @IsLocalization.Away R _ f R' _ φ.toAlgebra) :
    ∃ e : FractionRing R' ≃+* FractionRing R,
      ∀ r : R, e (algebraMap R' (FractionRing R') (φ r)) = algebraMap R (FractionRing R) r := by
  letI := φ.toAlgebra
  haveI := h
  have hu : IsUnit (algebraMap R (FractionRing R) f) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr hf)
  let g : R' →+* FractionRing R := IsLocalization.Away.lift f hu
  letI : Algebra R' (FractionRing R) := g.toAlgebra
  have hg : ∀ r : R, g (algebraMap R R' r) = algebraMap R (FractionRing R) r := fun r =>
    IsLocalization.Away.lift_eq f hu r
  haveI : IsScalarTower R R' (FractionRing R) := IsScalarTower.of_algebraMap_eq (fun r => (hg r).symm)
  haveI : IsFractionRing R' (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isLocalization (Submonoid.powers f) R' (FractionRing R)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨(IsLocalization.algEquiv (nonZeroDivisors R') (FractionRing R') (FractionRing R)).toRingEquiv, fun r => ?_⟩
  change (IsLocalization.algEquiv (nonZeroDivisors R') (FractionRing R') (FractionRing R))
    (algebraMap R' (FractionRing R') (φ r)) = _
  rw [AlgEquiv.commutes]
  exact hg r

theorem isSepHom_comp_away_iff {R R' D : Type u} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
    [CommRing D] (φ : R →+* R') (f : R) (hf : f ≠ 0) (h : @IsLocalization.Away R _ f R' _ φ.toAlgebra)
    (ψ : R' →+* D) : IsSeparableHom (ψ.comp φ) ↔ IsSeparableHom ψ := by
  letI := φ.toAlgebra
  haveI := h
  obtain ⟨e, he⟩ := exists_fractionRing_equiv φ f hf h
  have hφ : Function.Injective φ := away_injective φ f hf h
  letI : Algebra R' D := ψ.toAlgebra
  letI : Algebra R D := (ψ.comp φ).toAlgebra
  haveI : IsScalarTower R R' D := IsScalarTower.of_algebraMap_eq' rfl
  have he' : ∀ r : R, e.symm (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (φ r) := fun r => by
    rw [← he r, RingEquiv.symm_apply_apply]
  show IsSeparableOver R D ↔ IsSeparableOver R' D
  rw [IsSeparableOver.eq_1, IsSeparableOver.eq_1]
  constructor
  · rintro ⟨hinj, hred⟩
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) x
      have hs' : φ a = x * φ s := hs.symm
      have ha0 : algebraMap R D a = 0 := by
        change ψ (φ a) = 0
        rw [hs', map_mul, show ψ x = 0 from hx, zero_mul]
      have ha : a = 0 := hinj (by rw [ha0, map_zero])
      rw [ha, map_zero] at hs'
      exact (IsLocalization.map_units R' s).mul_left_eq_zero.mp hs'.symm
    · intro K'' _ _ _
      letI : Algebra (FractionRing R) (FractionRing R') := e.symm.toRingHom.toAlgebra
      letI : Algebra (FractionRing R) K'' :=
        ((algebraMap (FractionRing R') K'').comp (algebraMap (FractionRing R) (FractionRing R'))).toAlgebra
      haveI : IsScalarTower (FractionRing R) (FractionRing R') K'' := IsScalarTower.of_algebraMap_eq' rfl
      haveI : Module.Finite (FractionRing R) (FractionRing R') :=
        Module.Finite.of_surjective (Algebra.linearMap _ _) e.symm.surjective
      haveI : FiniteDimensional (FractionRing R) K'' := Module.Finite.trans (FractionRing R') K''
      have h1 := hred K''
      letI : Algebra R K'' := ((algebraMap (FractionRing R) K'').comp (algebraMap R (FractionRing R))).toAlgebra
      letI : Algebra R' K'' := ((algebraMap (FractionRing R') K'').comp (algebraMap R' (FractionRing R'))).toAlgebra
      haveI : IsScalarTower R R' K'' := IsScalarTower.of_algebraMap_eq (fun r => by
        change algebraMap (FractionRing R') K'' (e.symm (algebraMap R (FractionRing R) r)) =
          algebraMap (FractionRing R') K'' (algebraMap R' (FractionRing R') (φ r))
        rw [he'])
      exact (isReduced_tensor_away_iff (B := D) (C := K'') f).mp h1
  · rintro ⟨hinj, hred⟩
    refine ⟨hinj.comp hφ, ?_⟩
    intro K' _ _ _
    letI : Algebra (FractionRing R') (FractionRing R) := e.toRingHom.toAlgebra
    letI : Algebra (FractionRing R') K' :=
      ((algebraMap (FractionRing R) K').comp (algebraMap (FractionRing R') (FractionRing R))).toAlgebra
    haveI : IsScalarTower (FractionRing R') (FractionRing R) K' := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Module.Finite (FractionRing R') (FractionRing R) :=
      Module.Finite.of_surjective (Algebra.linearMap _ _) e.surjective
    haveI : FiniteDimensional (FractionRing R') K' := Module.Finite.trans (FractionRing R) K'
    have h1 := hred K'
    letI : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
    letI : Algebra R' K' := ((algebraMap (FractionRing R') K').comp (algebraMap R' (FractionRing R'))).toAlgebra
    haveI : IsScalarTower R R' K' := IsScalarTower.of_algebraMap_eq (fun r => by
      change algebraMap (FractionRing R) K' (algebraMap R (FractionRing R) r) =
        algebraMap (FractionRing R) K' (e (algebraMap R' (FractionRing R') (φ r)))
      rw [he])
    exact (isReduced_tensor_away_iff (B := D) (C := K') f).mpr h1

private lemma isReduced_tensor_localizationAway {R D K : Type u} [CommRing R] [CommRing D] [Algebra R D]
    [CommRing K] [Algebra R K] (s : D) (hD : IsReduced (D ⊗[R] K)) :
    IsReduced (Localization.Away s ⊗[R] K) := by
  haveI : IsReduced ((D ⊗[R] K) ⊗[D] Localization.Away s) :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (D ⊗[R] K) (Submonoid.powers s))
      ((D ⊗[R] K) ⊗[D] Localization.Away s) hD
  let e : (D ⊗[R] K) ⊗[D] Localization.Away s ≃ₐ[D] Localization.Away s ⊗[R] K :=
    (Algebra.TensorProduct.comm D (D ⊗[R] K) (Localization.Away s)).trans
      (Algebra.TensorProduct.cancelBaseChange R D D (Localization.Away s) K)
  exact isReduced_of_injective e.symm e.symm.injective

theorem isSepOver_away {R D : Type u} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D] [Algebra R D]
    (hχ : IsSeparableOver R D) (s : D) (hs : s ≠ 0) : IsSeparableOver R (Localization.Away s) := by
  unfold IsSeparableOver at hχ ⊢
  obtain ⟨hinj, hred⟩ := hχ
  refine ⟨?_, fun K' _ _ _ => ?_⟩
  · rw [IsScalarTower.algebraMap_eq R D (Localization.Away s)]
    exact (IsLocalization.injective (Localization.Away s)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs)).comp hinj
  · letI : Algebra R K' :=
      ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
    exact isReduced_tensor_localizationAway s (hred K')

theorem isSepHom_algebraMap_comp {R D : Type u} [CommRing R] [IsDomain R] [CommRing D] [IsDomain D] (χ : R →+* D)
    (hχ : IsSeparableHom χ) (s : D) (hs : s ≠ 0) :
    IsSeparableHom ((algebraMap D (Localization.Away s)).comp χ) := by
  letI := χ.toAlgebra
  have h1 := isSepOver_away (R := R) (D := D) hχ s hs
  unfold IsSeparableHom
  convert h1 using 1
  exact Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply R D (Localization.Away s) r).symm

section

variable {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {r : ℕ}

theorem sourceHom_algebraMap (c : k) : sourceMap k R r (algebraMap k R c) = algebraMap k (FrameGroupoidRing k R r) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)]
  simp [sourceMap, MvPolynomial.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply]

theorem targetHom_algebraMap (c : k) : targetMap k R r (algebraMap k R c) = algebraMap k (FrameGroupoidRing k R r) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)]
  simp [targetMap, MvPolynomial.algebraMap_eq, Algebra.TensorProduct.algebraMap_apply]

theorem pairMap_ext (φ : R →ₐ[k] R') (f : R) (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra)
    {D : Type u} [CommRing D] {x y : FrameGroupoidRing k R' r →+* D}
    (hxy : x.comp (pairRingMap φ r) = y.comp (pairRingMap φ r)) : x = y := by
  letI := (φ : R →+* R').toAlgebra
  haveI := h
  apply groupoidPoint_hom_ext
  · have e := congrArg pointSource hxy
    rw [src_comp_pairRingMap, src_comp_pairRingMap] at e
    exact IsLocalization.ringHom_ext (Submonoid.powers f) e
  · have e := congrArg pointTarget hxy
    rw [tgt_comp_pairRingMap, tgt_comp_pairRingMap] at e
    exact IsLocalization.ringHom_ext (Submonoid.powers f) e
  · have e := congrArg pointMatrix hxy
    rwa [mat_comp_pairRingMap, mat_comp_pairRingMap] at e

variable (φ : R →ₐ[k] R') (f : R) (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra)
  {D : Type u} [CommRing D] (y : FrameGroupoidRing k R r →+* D)

def liftAway (g : R →+* D) (hg : IsUnit (g f)) : R' →+* D :=
  letI := (φ : R →+* R').toAlgebra
  haveI := h
  IsLocalization.Away.lift (S := R') f (g := g) hg

theorem liftAway_comp (g : R →+* D) (hg : IsUnit (g f)) : (liftAway φ f h g hg).comp (φ : R →+* R') = g := by
  letI := (φ : R →+* R').toAlgebra
  haveI := h
  exact IsLocalization.Away.lift_comp f hg

theorem liftAway_apply (g : R →+* D) (hg : IsUnit (g f)) (a : R) : liftAway φ f h g hg (φ a) = g a := by
  letI := (φ : R →+* R').toAlgebra
  haveI := h
  exact IsLocalization.Away.lift_eq f hg a

def liftAwayAlg (g : R →+* D) (hg : IsUnit (g f)) (hgk : ∀ c : k, g (algebraMap k R c) = y (algebraMap k _ c)) :
    @AlgHom k R' D _ _ _ _ (y.comp (algebraMap k (FrameGroupoidRing k R r))).toAlgebra :=
  letI := (y.comp (algebraMap k (FrameGroupoidRing k R r))).toAlgebra
  { liftAway φ f h g hg with
    commutes' := fun c => by
      show liftAway φ f h g hg (algebraMap k R' c) = y (algebraMap k _ c)
      rw [← φ.commutes c, liftAway_apply, hgk] }

variable {y}

theorem source_algebraMap (c : k) : pointSource y (algebraMap k R c) = y (algebraMap k _ c) := by
  rw [pointSource, RingHom.comp_apply, sourceHom_algebraMap]

theorem target_algebraMap (c : k) : pointTarget y (algebraMap k R c) = y (algebraMap k _ c) := by
  rw [pointTarget, RingHom.comp_apply, targetHom_algebraMap]

def liftPoint (hs : IsUnit (pointSource y f)) (ht : IsUnit (pointTarget y f)) : FrameGroupoidRing k R' r →+* D :=
  letI := (y.comp (algebraMap k (FrameGroupoidRing k R r))).toAlgebra
  IsLocalization.Away.lift (genericMatrixPolynomial k R' r).det
    (g := MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.productMap (liftAwayAlg φ f h y (pointSource y) hs (source_algebraMap (y := y)))
        (liftAwayAlg φ f h y (pointTarget y) ht (target_algebraMap (y := y)))).toRingHom
      (fun p => pointMatrix y p.1 p.2)) (by
      rw [RingHom.map_det]
      have e : (MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.productMap (liftAwayAlg φ f h y (pointSource y) hs (source_algebraMap (y := y)))
            (liftAwayAlg φ f h y (pointTarget y) ht (target_algebraMap (y := y)))).toRingHom
          (fun p => pointMatrix y p.1 p.2)).mapMatrix (genericMatrixPolynomial k R' r) = pointMatrix y := by
        ext i j; simp [genericMatrixPolynomial]
      rw [e, pointMatrix, genericMatrix, Matrix.map_map, ← RingHom.coe_comp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (IsLocalization.Away.algebraMap_isUnit (S := FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det).map y)

theorem source_liftPoint (hs : IsUnit (pointSource y f)) (ht : IsUnit (pointTarget y f)) :
    pointSource (liftPoint φ f h hs ht) = liftAway φ f h (pointSource y) hs := by
  ext a
  simp only [pointSource, sourceMap, RingHom.comp_apply, liftPoint]
  rw [IsLocalization.Away.lift_eq]
  simp [Algebra.TensorProduct.productMap_apply_tmul, liftAwayAlg]

theorem target_liftPoint (hs : IsUnit (pointSource y f)) (ht : IsUnit (pointTarget y f)) :
    pointTarget (liftPoint φ f h hs ht) = liftAway φ f h (pointTarget y) ht := by
  ext a
  simp only [pointTarget, targetMap, RingHom.comp_apply, liftPoint]
  rw [IsLocalization.Away.lift_eq]
  simp [Algebra.TensorProduct.productMap_apply_tmul, liftAwayAlg]

theorem matrix_liftPoint (hs : IsUnit (pointSource y f)) (ht : IsUnit (pointTarget y f)) :
    pointMatrix (liftPoint φ f h hs ht) = pointMatrix y := by
  ext i j
  simp only [pointMatrix, genericMatrix, Matrix.map_apply, liftPoint]
  rw [IsLocalization.Away.lift_eq]
  simp [genericMatrixPolynomial, pointMatrix, genericMatrix]

theorem liftPoint_comp (hs : IsUnit (pointSource y f)) (ht : IsUnit (pointTarget y f)) :
    (liftPoint φ f h hs ht).comp (pairRingMap φ r) = y := by
  apply groupoidPoint_hom_ext
  · rw [src_comp_pairRingMap, source_liftPoint, liftAway_comp]
  · rw [tgt_comp_pairRingMap, target_liftPoint, liftAway_comp]
  · rw [mat_comp_pairRingMap, matrix_liftPoint]

end

theorem smooth_of_comp_away {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] (φ : R →+* R') (f : R)
    (h : @IsLocalization.Away R _ f R' _ φ.toAlgebra) (g : R' →+* S) (hg : (g.comp φ).Smooth) : g.Smooth := by
  letI := φ.toAlgebra
  letI := g.toAlgebra
  letI : Algebra R S := (g.comp φ).toAlgebra
  haveI : IsScalarTower R R' S := IsScalarTower.of_algebraMap_eq' rfl
  haveI hs : Algebra.Smooth R S := hg
  haveI : Algebra.Smooth R R' := Algebra.Smooth.of_isLocalization_Away f
  have hφ : φ.FiniteType := (inferInstance : Algebra.FiniteType R R')
  have hfp : g.FinitePresentation :=
    RingHom.FinitePresentation.of_comp_finiteType φ hg.finitePresentation hφ
  exact RingHom.smooth_def.mpr ⟨Algebra.FormallySmooth.localization_base (Submonoid.powers f), hfp⟩

section

variable {k R R' : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing R'] [IsDomain R']
  [Algebra k R']

theorem pairMap_sourceHom (φ : R →ₐ[k] R') (r : ℕ) (a : R) : pairRingMap φ r (sourceMap k R r a) = sourceMap k R' r (φ a) := by
  rw [sourceMap, RingHom.comp_apply, RingHom.comp_apply, pairRingMap, IsLocalization.Away.lift_eq]
  simp [sourceMap]

theorem pairMap_targetHom (φ : R →ₐ[k] R') (r : ℕ) (a : R) : pairRingMap φ r (targetMap k R r a) = targetMap k R' r (φ a) := by
  rw [targetMap, RingHom.comp_apply, RingHom.comp_apply, pairRingMap, IsLocalization.Away.lift_eq]
  simp [targetMap]

variable (φ : R →ₐ[k] R') (f : R) (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra) (r : ℕ)
  (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r))
  (hE : ∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D),
      IsPointOf (separablePart k R' r I') x ↔ IsPointOf (separablePart k R r I) (x.comp (pairRingMap φ r)))

include h in
theorem isUnit_pairMap_source_mul_target : IsUnit (pairRingMap φ r (sourceMap k R r f * targetMap k R r f)) := by
  letI := (φ : R →+* R').toAlgebra
  haveI := h
  have hu : IsUnit (φ f) := IsLocalization.Away.algebraMap_isUnit f
  rw [map_mul, pairMap_sourceHom, pairMap_targetHom]
  exact (hu.map _).mul (hu.map _)

include hE in
theorem equationIdeal_le_comap : separablePart k R r I ≤ (separablePart k R' r I').comap (pairRingMap φ r) := by
  intro a ha
  have hx : IsPointOf (separablePart k R' r I') (Ideal.Quotient.mk (separablePart k R' r I')) := by
    intro b hb
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have h2 := (hE _ (Ideal.Quotient.mk (separablePart k R' r I'))).mp hx ha
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at h2
  exact Ideal.mem_comap.mpr h2

def localizedGroupoidHom : SeparablePartAway k R r I f →+* SeparablePartAway k R' r I' 1 :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))
    (g := Ideal.Quotient.lift (separablePart k R r I)
      ((algebraMap _ (SeparablePartAway k R' r I' 1)).comp ((Ideal.Quotient.mk (separablePart k R' r I')).comp (pairRingMap φ r)))
      (fun a ha => by
        show algebraMap _ (SeparablePartAway k R' r I' 1) (Ideal.Quotient.mk (separablePart k R' r I') (pairRingMap φ r a)) = 0
        rw [(Ideal.Quotient.eq_zero_iff_mem (I := separablePart k R' r I')).mpr
          (Ideal.mem_comap.mp (equationIdeal_le_comap φ r I I' hE ha)), map_zero]))
    (by
      rw [Ideal.Quotient.lift_mk]
      exact ((isUnit_pairMap_source_mul_target φ f h r).map (Ideal.Quotient.mk (separablePart k R' r I'))).map
        (algebraMap _ (SeparablePartAway k R' r I' 1)))

def universalPoint : FrameGroupoidRing k R r →+* SeparablePartAway k R r I f :=
  (algebraMap _ (SeparablePartAway k R r I f)).comp (Ideal.Quotient.mk (separablePart k R r I))

theorem isUnit_universalPoint_source_mul_target : IsUnit (universalPoint f r I (sourceMap k R r f * targetMap k R r f)) := by
  show IsUnit (algebraMap _ (SeparablePartAway k R r I f)
    (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f)))
  exact IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_source_universalPoint : IsUnit (pointSource (universalPoint f r I) f) := by
  have h2 := isUnit_universalPoint_source_mul_target f r I
  have h3 : IsUnit (universalPoint f r I (sourceMap k R r f) * universalPoint f r I (targetMap k R r f)) := by
    simpa only [map_mul] using h2
  exact isUnit_of_mul_isUnit_left h3

theorem isUnit_target_universalPoint : IsUnit (pointTarget (universalPoint f r I) f) := by
  have h2 := isUnit_universalPoint_source_mul_target f r I
  have h3 : IsUnit (universalPoint f r I (sourceMap k R r f) * universalPoint f r I (targetMap k R r f)) := by
    simpa only [map_mul] using h2
  exact isUnit_of_mul_isUnit_right h3

def universalPointAway : FrameGroupoidRing k R' r →+* SeparablePartAway k R r I f := liftPoint φ f h (isUnit_source_universalPoint f r I) (isUnit_target_universalPoint f r I)

theorem universalPointAway_comp : (universalPointAway φ f h r I).comp (pairRingMap φ r) = universalPoint f r I := by
  exact liftPoint_comp φ f h _ _

theorem universalPointAway_apply (a : FrameGroupoidRing k R r) : universalPointAway φ f h r I (pairRingMap φ r a) = universalPoint f r I a := by
  exact RingHom.congr_fun (universalPointAway_comp φ f h r I) a

include hE in
theorem equationIdeal_le_ker_universalPointAway : separablePart k R' r I' ≤ RingHom.ker (universalPointAway φ f h r I) := by
  have hp : IsPointOf (separablePart k R r I) ((universalPointAway φ f h r I).comp (pairRingMap φ r)) := by
    rw [universalPointAway_comp]
    intro a ha
    rw [RingHom.mem_ker]
    show algebraMap _ (SeparablePartAway k R r I f) (Ideal.Quotient.mk (separablePart k R r I) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  exact (hE _ (universalPointAway φ f h r I)).mpr hp

def localizedGroupoidInv : SeparablePartAway k R' r I' 1 →+* SeparablePartAway k R r I f :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (separablePart k R' r I') (sourceMap k R' r 1 * targetMap k R' r 1))
    (g := Ideal.Quotient.lift (separablePart k R' r I') (universalPointAway φ f h r I) (fun a ha => RingHom.mem_ker.mp (equationIdeal_le_ker_universalPointAway φ f h r I I' hE ha)))
    (by simp)

theorem localizedGroupoidInv_comp_hom : (localizedGroupoidInv φ f h r I I' hE).comp (localizedGroupoidHom φ f h r I I' hE) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f)))
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp [localizedGroupoidInv, localizedGroupoidHom, IsLocalization.Away.lift_eq,
    universalPointAway_apply, universalPoint]

theorem localizedGroupoidHom_comp_inv : (localizedGroupoidHom φ f h r I I' hE).comp (localizedGroupoidInv φ f h r I I' hE) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (Ideal.Quotient.mk (separablePart k R' r I') (sourceMap k R' r 1 * targetMap k R' r 1)))
  apply Ideal.Quotient.ringHom_ext
  apply pairMap_ext φ f h
  ext a
  simp [localizedGroupoidInv, localizedGroupoidHom, IsLocalization.Away.lift_eq,
    universalPointAway_apply, universalPoint]

theorem localizedGroupoidHom_bijective : Function.Bijective (localizedGroupoidHom φ f h r I I' hE) := by
  exact Function.bijective_iff_has_inverse.mpr ⟨localizedGroupoidInv φ f h r I I' hE,
    fun a => RingHom.congr_fun (localizedGroupoidInv_comp_hom φ f h r I I' hE) a,
    fun b => RingHom.congr_fun (localizedGroupoidHom_comp_inv φ f h r I I' hE) b⟩

theorem localizedGroupoidHom_comp_source : (localizedGroupoidHom φ f h r I I' hE).comp (sourceAway k R r I f) = (sourceAway k R' r I' 1).comp (φ : R →+* R') := by
  ext a
  simp [sourceAway, localizedGroupoidHom, IsLocalization.Away.lift_eq, pairMap_sourceHom]

theorem localizedGroupoidHom_comp_target : (localizedGroupoidHom φ f h r I I' hE).comp (targetAway k R r I f) = (targetAway k R' r I' 1).comp (φ : R →+* R') := by
  ext a
  simp [targetAway, localizedGroupoidHom, IsLocalization.Away.lift_eq, pairMap_targetHom]

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (I : Ideal (FrameGroupoidRing k R r))

theorem smooth_of_dvd (f₀ f : R) (hd : f₀ ∣ f) (hom : R →+* FrameGroupoidRing k R r)
    (hs : ((algebraMap _ (SeparablePartAway k R r I f₀)).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp hom)).Smooth) :
    ((algebraMap _ (SeparablePartAway k R r I f)).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp hom)).Smooth := by
  obtain ⟨c, rfl⟩ := hd
  set A := FrameGroupoidRing k R r ⧸ separablePart k R r I
  set a₀ : A := Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f₀ * targetMap k R r f₀) with ha₀
  set b : A := Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r c * targetMap k R r c) with hb
  let T := Localization.Away (algebraMap A (Localization.Away a₀) b)
  haveI h1 : IsLocalization.Away (a₀ * b) T := inferInstance
  have hab : Ideal.Quotient.mk (separablePart k R r I)
      (sourceMap k R r (f₀ * c) * targetMap k R r (f₀ * c)) = a₀ * b := by
    simp only [ha₀, hb, map_mul]; ring
  haveI h2 : IsLocalization.Away (Ideal.Quotient.mk (separablePart k R r I)
      (sourceMap k R r (f₀ * c) * targetMap k R r (f₀ * c))) T := hab ▸ h1
  let e : T ≃ₐ[A] SeparablePartAway k R r I (f₀ * c) :=
    IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk (separablePart k R r I)
      (sourceMap k R r (f₀ * c) * targetMap k R r (f₀ * c)))) T (SeparablePartAway k R r I (f₀ * c))
  have hT : (algebraMap (Localization.Away a₀) T).Smooth :=
    RingHom.Smooth.holdsForLocalizationAway T (algebraMap A (Localization.Away a₀) b)
  have key : (algebraMap A (SeparablePartAway k R r I (f₀ * c))).comp
      ((Ideal.Quotient.mk (separablePart k R r I)).comp hom) =
      (e : T →+* SeparablePartAway k R r I (f₀ * c)).comp ((algebraMap (Localization.Away a₀) T).comp
        ((algebraMap A (Localization.Away a₀)).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp hom))) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply A (Localization.Away a₀) T, AlgEquiv.commutes]
  rw [key]
  exact (hs.comp hT).comp (RingHom.Smooth.of_bijective e.bijective)

end

theorem smoothness_localizes : GroupoidSmoothnessLocalizes.{u} := by
  intro k R R' _ _ _ _ _ _ _ φ f hf h r I I' hE f₀ hd hs ht
  have hsf : (sourceAway k R r I f).Smooth := smooth_of_dvd r I f₀ f hd (sourceMap k R r) hs
  have htf : (targetAway k R r I f).Smooth := smooth_of_dvd r I f₀ f hd (targetMap k R r) ht
  have hb := RingHom.Smooth.of_bijective (localizedGroupoidHom_bijective φ f h r I I' hE)
  have e1 := RingHom.Smooth.comp hsf hb
  have e2 := RingHom.Smooth.comp htf hb
  rw [localizedGroupoidHom_comp_source] at e1
  rw [localizedGroupoidHom_comp_target] at e2
  exact ⟨smooth_of_comp_away (φ : R →+* R') f h _ e1, smooth_of_comp_away (φ : R →+* R') f h _ e2⟩

section

variable {k R R' : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [CommRing R'] [IsDomain R']
  [Algebra k R'] (φ : R →ₐ[k] R') (f : R) (hf : f ≠ 0)
  (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra) (r : ℕ)
  (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r))
  (hI : ∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D), IsPointOf I' x ↔ IsPointOf I (x.comp (pairRingMap φ r)))

include h

include hf hI in
theorem equationIdeal_le_comap_of_points : separablePart k R r I ≤ (separablePart k R' r I').comap (pairRingMap φ r) := by
  intro a ha
  rw [Ideal.mem_comap]
  rw [separablePart.eq_1] at ha ⊢
  rw [Ideal.mem_sInf] at ha ⊢
  intro P' hP'
  obtain ⟨hPp, hIP, hs, ht⟩ := hP'
  have hI0 : I ≤ P'.comap (pairRingMap φ r) := by
    have hx : IsPointOf I' (Ideal.Quotient.mk P') := by
      show I' ≤ RingHom.ker _
      rw [Ideal.mk_ker]; exact hIP
    have := (hI _ (Ideal.Quotient.mk P')).mp hx
    have h2 : I ≤ RingHom.ker ((Ideal.Quotient.mk P').comp (pairRingMap φ r)) := this
    rwa [← RingHom.comap_ker, Ideal.mk_ker] at h2
  have hinj : Function.Injective (Ideal.quotientMap P' (pairRingMap φ r) le_rfl) :=
    Ideal.quotientMap_injective
  have hsep : ∀ (m : R →+* FrameGroupoidRing k R r) (m' : R' →+* FrameGroupoidRing k R' r),
      (∀ a, pairRingMap φ r (m a) = m' (φ a)) →
      IsSeparableHom ((Ideal.Quotient.mk P').comp m') →
      IsSeparableHom ((Ideal.Quotient.mk (P'.comap (pairRingMap φ r))).comp m) := by
    intro m m' hm hsm
    refine isSeparableHom_of_comp _ _ hinj (((Ideal.Quotient.mk P').comp m').comp (φ : R →+* R')) ?_
      ((isSepHom_comp_away_iff (φ : R →+* R') f hf h _).mpr hsm)
    ext a
    simp [Ideal.quotientMap_mk, hm]
  have hmem : P'.comap (pairRingMap φ r) ∈ separableComponents k R r I := by
    rw [separableComponents.eq_1]
    exact ⟨Ideal.IsPrime.comap _, hI0, hsep _ _ (pairMap_sourceHom φ r) hs,
      hsep _ _ (pairMap_targetHom φ r) ht⟩
  exact ha hmem

omit h in
private theorem tmul_mul_pow_eq_map_aux {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') (f : R) (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra)
    (c : R' ⊗[k] R') : ∃ (d : R ⊗[k] R) (N : ℕ), c * (φ f ⊗ₜ[k] φ f) ^ N = Algebra.TensorProduct.map φ φ d := by
  letI := (φ : R →+* R').toAlgebra
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul x y =>
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f x
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj f y
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.coe_toRingHom] at ha hb
    refine ⟨(a * f ^ m) ⊗ₜ (b * f ^ n), n + m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.map_tmul]
    congr 1
    · rw [map_mul, map_pow, ← ha, pow_add, mul_assoc]
    · rw [map_mul, map_pow, ← hb, pow_add, mul_assoc, mul_comm (φ f ^ n)]
  | add c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, N₁, e₁⟩ := ih₁
    obtain ⟨d₂, N₂, e₂⟩ := ih₂
    refine ⟨d₁ * (f ⊗ₜ f) ^ N₂ + d₂ * (f ⊗ₜ f) ^ N₁, N₁ + N₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, Algebra.TensorProduct.map_tmul, ← e₁, ← e₂]
    ring

omit h in
private theorem mvPolynomial_mul_pow_eq_map_aux {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') (f : R) (h : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra)
    {σ : Type*} (p : MvPolynomial σ (R' ⊗[k] R')) :
    ∃ (q : MvPolynomial σ (R ⊗[k] R)) (N : ℕ),
      p * MvPolynomial.C (φ f ⊗ₜ[k] φ f) ^ N = MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨d, N, e⟩ := tmul_mul_pow_eq_map_aux φ f h c
    exact ⟨MvPolynomial.C d, N, by rw [MvPolynomial.map_C, ← map_pow, ← map_mul, e]; rfl⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, N₁, e₁⟩ := ih₁
    obtain ⟨q₂, N₂, e₂⟩ := ih₂
    refine ⟨q₁ * MvPolynomial.C (f ⊗ₜ f) ^ N₂ + q₂ * MvPolynomial.C (f ⊗ₜ f) ^ N₁, N₁ + N₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← e₁, ← e₂, MvPolynomial.map_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul]
    ring
  | mul_X p n ih =>
    obtain ⟨q, N, e⟩ := ih
    exact ⟨q * MvPolynomial.X n, N, by rw [map_mul, MvPolynomial.map_X, ← e]; ring⟩

theorem exists_pow_mul_eq_pairMap (b : FrameGroupoidRing k R' r) :
    ∃ (a : FrameGroupoidRing k R r) (n : ℕ), b * pairRingMap φ r (sourceMap k R r f * targetMap k R r f) ^ n = pairRingMap φ r a := by
  obtain ⟨m, p, hp⟩ := IsLocalization.Away.surj (genericMatrixPolynomial k R' r).det b
  obtain ⟨q, N, hq⟩ := mvPolynomial_mul_pow_eq_map_aux φ f h p
  have hmap : ∀ q : MvPolynomial (Fin r × Fin r) (R ⊗[k] R), pairRingMap φ r (algebraMap _ _ q) =
      algebraMap _ (FrameGroupoidRing k R' r) (MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom q) := by
    intro q
    rw [pairRingMap, IsLocalization.Away.lift_eq]
    rfl
  have hdet : algebraMap _ (FrameGroupoidRing k R' r) (genericMatrixPolynomial k R' r).det =
      pairRingMap φ r (algebraMap _ (FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det) := by
    have hm : (MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom).mapMatrix (genericMatrixPolynomial k R r) =
        genericMatrixPolynomial k R' r := by
      ext i j
      simp [genericMatrixPolynomial]
    rw [hmap, RingHom.map_det (MvPolynomial.map (Algebra.TensorProduct.map φ φ).toRingHom), hm]
  have hu : pairRingMap φ r (sourceMap k R r f * targetMap k R r f) =
      algebraMap (MvPolynomial (Fin r × Fin r) (R' ⊗[k] R')) (FrameGroupoidRing k R' r) (MvPolynomial.C (φ f ⊗ₜ[k] φ f)) := by
    simp only [sourceMap, targetMap, RingHom.comp_apply]
    rw [← map_mul, ← map_mul, hmap, MvPolynomial.map_C]
    simp
  have hv : IsUnit (algebraMap _ (FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det) :=
    IsLocalization.Away.algebraMap_isUnit _
  refine ⟨algebraMap _ _ q * ((hv.unit⁻¹ : (FrameGroupoidRing k R r)ˣ) : FrameGroupoidRing k R r) ^ m, N, ?_⟩
  have key : pairRingMap φ r (algebraMap _ _ q) = b * pairRingMap φ r (algebraMap _ (FrameGroupoidRing k R r)
      (genericMatrixPolynomial k R r).det) ^ m * pairRingMap φ r (sourceMap k R r f * targetMap k R r f) ^ N := by
    rw [hmap, ← hq, map_mul, map_pow, ← hp, hdet, hu]
  have hinv : pairRingMap φ r (algebraMap _ (FrameGroupoidRing k R r) (genericMatrixPolynomial k R r).det) *
      pairRingMap φ r ((hv.unit⁻¹ : (FrameGroupoidRing k R r)ˣ) : FrameGroupoidRing k R r) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  have e₂ : pairRingMap φ r (algebraMap _ (FrameGroupoidRing k R r) q *
      ((hv.unit⁻¹ : (FrameGroupoidRing k R r)ˣ) : FrameGroupoidRing k R r) ^ m) =
      pairRingMap φ r (algebraMap _ (FrameGroupoidRing k R r) q) *
        pairRingMap φ r ((hv.unit⁻¹ : (FrameGroupoidRing k R r)ˣ) : FrameGroupoidRing k R r) ^ m := by
    rw [map_mul, map_pow]
  rw [e₂, key]
  calc b * pairRingMap φ r (sourceMap k R r f * targetMap k R r f) ^ N
      = b * pairRingMap φ r (sourceMap k R r f * targetMap k R r f) ^ N * 1 ^ m := by ring
    _ = _ := by rw [← hinv]; ring

include hf hI in
theorem equationIdeal_eq_map : separablePart k R' r I' = (separablePart k R r I).map (pairRingMap φ r) := by
  apply le_antisymm
  · intro b hb
    obtain ⟨a, n, hab⟩ := exists_pow_mul_eq_pairMap φ f h r b
    have hu : IsUnit (pairRingMap φ r (sourceMap k R r f * targetMap k R r f)) :=
      isUnit_pairMap_source_mul_target φ f h r
    have hau : a * (sourceMap k R r f * targetMap k R r f) ∈ separablePart k R r I := by
      rw [separablePart.eq_1, Ideal.mem_sInf]
      intro P hP
      by_cases huP : sourceMap k R r f * targetMap k R r f ∈ P
      · exact P.mul_mem_left a huP
      refine P.mul_mem_right _ ?_
      have hP' := hP
      rw [separableComponents.eq_1] at hP'
      obtain ⟨hPp, hIP, hs, ht⟩ := hP'
      set u := sourceMap k R r f * targetMap k R r f with hu_def
      have hū : Ideal.Quotient.mk P u ≠ 0 := by
        rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
      have hle : Submonoid.powers (Ideal.Quotient.mk P u) ≤ nonZeroDivisors (FrameGroupoidRing k R r ⧸ P) :=
        powers_le_nonZeroDivisors_of_noZeroDivisors hū
      haveI : IsDomain (Localization.Away (Ideal.Quotient.mk P u)) :=
        IsLocalization.isDomain_localization hle
      have hinjE : Function.Injective (algebraMap (FrameGroupoidRing k R r ⧸ P)
          (Localization.Away (Ideal.Quotient.mk P u))) :=
        IsLocalization.injective _ hle
      let y : FrameGroupoidRing k R r →+* Localization.Away (Ideal.Quotient.mk P u) :=
        (algebraMap _ _).comp (Ideal.Quotient.mk P)
      have hyu : IsUnit (y u) := IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk P u)
      have hyu' : IsUnit (y (sourceMap k R r f) * y (targetMap k R r f)) := by
        rw [← map_mul]; exact hyu
      have hs' : IsUnit (pointSource y f) := isUnit_of_mul_isUnit_left hyu'
      have ht' : IsUnit (pointTarget y f) := isUnit_of_mul_isUnit_right hyu'
      let ψ₀ := liftPoint φ f h hs' ht'
      have hψ : ψ₀.comp (pairRingMap φ r) = y := liftPoint_comp φ f h hs' ht'
      have hψa : ∀ z, ψ₀ (pairRingMap φ r z) = y z := fun z => by
        rw [← RingHom.comp_apply, hψ]
      haveI : (RingHom.ker ψ₀).IsPrime := RingHom.ker_isPrime ψ₀
      have hyP : I ≤ RingHom.ker y := by
        intro z hz
        rw [RingHom.mem_ker]
        show algebraMap _ _ (Ideal.Quotient.mk P z) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hz), map_zero]
      have hI'P : I' ≤ RingHom.ker ψ₀ := by
        have : IsPointOf I (ψ₀.comp (pairRingMap φ r)) := by
          rw [hψ]; exact hyP
        exact (hI _ ψ₀).mpr this
      have hkinj : Function.Injective (RingHom.kerLift ψ₀) := RingHom.kerLift_injective ψ₀
      have hsep : ∀ (m : R →+* FrameGroupoidRing k R r) (m' : R' →+* FrameGroupoidRing k R' r),
          (ψ₀.comp m').comp (φ : R →+* R') = y.comp m →
          IsSeparableHom ((Ideal.Quotient.mk P).comp m) →
          IsSeparableHom ((Ideal.Quotient.mk (RingHom.ker ψ₀)).comp m') := by
        intro m m' hm hsm
        have h1 : IsSeparableHom ((algebraMap _ (Localization.Away (Ideal.Quotient.mk P u))).comp
            ((Ideal.Quotient.mk P).comp m)) := isSepHom_algebraMap_comp _ hsm _ hū
        have h2 : ((RingHom.kerLift ψ₀).comp ((Ideal.Quotient.mk (RingHom.ker ψ₀)).comp m')).comp
            (φ : R →+* R') = (algebraMap _ (Localization.Away (Ideal.Quotient.mk P u))).comp
            ((Ideal.Quotient.mk P).comp m) := by
          rw [← RingHom.comp_assoc, ← RingHom.comp_assoc]
          have : (RingHom.kerLift ψ₀).comp (Ideal.Quotient.mk (RingHom.ker ψ₀)) = ψ₀ := by
            ext z; exact RingHom.kerLift_mk ψ₀ z
          rw [this, hm]
        rw [← h2] at h1
        exact isSeparableHom_of_comp _ _ hkinj _ rfl
          ((isSepHom_comp_away_iff (φ : R →+* R') f hf h _).mp h1)
      have hcomp : ψ₀.comp (sourceMap k R' r) = pointSource ψ₀ := rfl
      have hcompt : ψ₀.comp (targetMap k R' r) = pointTarget ψ₀ := rfl
      have hmemP : RingHom.ker ψ₀ ∈ separableComponents k R' r I' := by
        rw [separableComponents.eq_1]
        refine ⟨inferInstance, hI'P, hsep _ _ ?_ hs, hsep _ _ ?_ ht⟩
        · rw [hcomp, source_liftPoint, liftAway_comp]; rfl
        · rw [hcompt, target_liftPoint, liftAway_comp]; rfl
      have hb0 : ψ₀ b = 0 := by
        rw [separablePart.eq_1, Ideal.mem_sInf] at hb
        exact (RingHom.mem_ker).mp (hb hmemP)
      have hya : y a = 0 := by
        rw [← hψa, ← hab, map_mul ψ₀, hb0, zero_mul]
      have : Ideal.Quotient.mk P a = 0 := hinjE (by rw [map_zero]; exact hya)
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hb' : b = pairRingMap φ r (a * (sourceMap k R r f * targetMap k R r f)) * ↑(hu.unit ^ (n + 1))⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_mul (pairRingMap φ r) a, ← hab,
        pow_succ, mul_assoc]
    rw [hb']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hau)
  · rw [Ideal.map_le_iff_le_comap]
    exact equationIdeal_le_comap_of_points φ f hf h r I I' hI

end

theorem equations_localize : GroupoidPointsLocalize.{u} := by
  intro k R R' _ _ _ _ _ _ _ φ f hf h r I I' hI D _ x
  rw [equationIdeal_eq_map φ f hf h r I I' hI]
  show Ideal.map (pairRingMap φ r) (separablePart k R r I) ≤ RingHom.ker x ↔
    separablePart k R r I ≤ RingHom.ker (x.comp (pairRingMap φ r))
  rw [Ideal.map_le_iff_le_comap, RingHom.comap_ker]

end

end Desingularization.FunctorialResolution.JetGroupoidLocalization
