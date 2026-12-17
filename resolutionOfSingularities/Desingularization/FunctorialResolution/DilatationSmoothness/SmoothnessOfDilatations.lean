import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.DilatationSmoothness.Dilatations
import Desingularization.FunctorialResolution.FormalTubes.DilatationSmoothness
namespace Desingularization.FunctorialResolution.DilatationSmoothness

open scoped TensorProduct

noncomputable section

universe u v

def DilatationMapSmoothOverLine : Prop :=
  ∀ (k A A' : Type u) [Field k] [CommRing A] [CommRing A'] (σ : Polynomial k →+* A) (φ : A →+* A')
    (n : ℕ) (I : Ideal A) (I' : Ideal A') (hn : σ Polynomial.X ^ n ∈ I) (h : I ≤ I'.comap φ),
    σ Polynomial.X ∈ nonZeroDivisors A → φ (σ Polynomial.X) ∈ nonZeroDivisors A' →
    σ.Smooth → (φ.comp σ).Smooth → φ.Smooth →
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk I).comp σ) (lift_vanishes_on_span_pow σ n I hn)).Smooth →
    (Ideal.Quotient.lift _ ((Ideal.Quotient.mk I').comp (φ.comp σ))
      (lift_vanishes_on_span_pow (φ.comp σ) n I' (by rw [RingHom.comp_apply, ← map_pow]; exact h hn))).Smooth →
    (Ideal.quotientMap I' φ h).Smooth →
    (dilatationMap φ (σ Polynomial.X) n I I' h).Smooth

section

variable {A A' : Type u} [CommRing A] [CommRing A']

theorem dilatationMap_smooth_of_smooth (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A) (hφ : φ.Smooth) :
    (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map).Smooth := by
  letI := φ.toAlgebra
  haveI : Algebra.Smooth A A' := hφ
  let e := dilatationBaseChange T n I A'
  have key : dilatationMap φ T n I (I.map φ) Ideal.le_comap_map =
      e.toRingHom.comp (algebraMap (dilatation T n I) (dilatation T n I ⊗[A] A')) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    show Localization.awayMap φ T x.1 = (dilatationBaseChangeMap T n I A' (x ⊗ₜ 1)).1
    rw [dilatationBaseChangeMap_tmul, map_one, mul_one]
    rfl
  rw [key]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance)
    (RingHom.Smooth.of_bijective e.bijective)

end

section

variable {A A' : Type u} [CommRing A] [CommRing A']

lemma map_invSelf_of_map_eq {B B' : Type*} [CommRing B] [CommRing B'] {t : B} {t' : B'}
    (χ : Localization.Away t →+* Localization.Away t')
    (hχ : χ (algebraMap B _ t) = algebraMap B' _ t') :
    χ (IsLocalization.Away.invSelf t) = IsLocalization.Away.invSelf t' := by
  have h1 : algebraMap B (Localization.Away t) t * IsLocalization.Away.invSelf t = 1 := IsLocalization.Away.mul_invSelf t
  have h2 : algebraMap B' (Localization.Away t') t' * IsLocalization.Away.invSelf t' = 1 := IsLocalization.Away.mul_invSelf t'
  have h3 := congrArg χ h1
  rw [map_mul, map_one, hχ] at h3
  calc χ (IsLocalization.Away.invSelf t)
      = χ (IsLocalization.Away.invSelf t) * (algebraMap B' (Localization.Away t') t' * IsLocalization.Away.invSelf t') := by
        rw [h2, mul_one]
    _ = (algebraMap B' (Localization.Away t') t' * χ (IsLocalization.Away.invSelf t)) * IsLocalization.Away.invSelf t' := by ring
    _ = IsLocalization.Away.invSelf t' := by rw [h3, one_mul]

lemma dilatation_mono (T : A) (n : ℕ) {I₁ I₂ : Ideal A} (hI : I₁ ≤ I₂) : dilatation T n I₁ ≤ dilatation T n I₂ := by
  show FormalTubes.dilatation T I₁ n ≤ FormalTubes.dilatation T I₂ n
  unfold FormalTubes.dilatation
  exact Algebra.adjoin_mono fun x ⟨w, hw, hx⟩ => ⟨w, hI hw, hx⟩

lemma parameter_mem_nonZeroDivisors_dilatation (T : A) (n : ℕ) (I : Ideal A) :
    algebraMap A (dilatation T n I) T ∈ nonZeroDivisors (dilatation T n I) := by
  have hu : algebraMap A (Localization.Away T) T ∈ nonZeroDivisors (Localization.Away T) :=
    (IsLocalization.Away.algebraMap_isUnit T).mem_nonZeroDivisors
  refine ⟨fun x hx => Subtype.ext (hu.1 x.1 (congrArg Subtype.val hx)),
    fun x hx => Subtype.ext (hu.2 x.1 (congrArg Subtype.val hx))⟩

variable (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A) (I' : Ideal A')

abbrev dilatationOfMap := dilatation (φ T) n (I.map φ)

abbrev dilatationParameter : dilatationOfMap φ T n I :=
  @algebraMap (dilatation T n I) (dilatationOfMap φ T n I) _ _ (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map).toAlgebra
    (algebraMap A (dilatation T n I) T)

abbrev relativeIdeal : Ideal (dilatationOfMap φ T n I) := I'.map (algebraMap A' (dilatationOfMap φ T n I))

lemma dilatationParameter_val : (dilatationParameter φ T n I).1 = algebraMap A' (Localization.Away (φ T)) (φ T) := by
  exact awayMap_algebraMap φ T T

def transitivityMap : Localization.Away (dilatationParameter φ T n I) →+* Localization.Away (φ T) :=
  IsLocalization.Away.lift (S := Localization.Away (dilatationParameter φ T n I)) (dilatationParameter φ T n I)
    (g := (dilatationOfMap φ T n I).val.toRingHom)
    (by
      show IsUnit (dilatationParameter φ T n I).1
      rw [dilatationParameter_val]
      exact IsLocalization.Away.algebraMap_isUnit _)

lemma transitivityMap_algebraMap (e : dilatationOfMap φ T n I) : transitivityMap φ T n I (algebraMap _ _ e) = e.1 := by
  exact IsLocalization.Away.lift_eq (dilatationParameter φ T n I) _ e

lemma transitivityMap_invSelf : transitivityMap φ T n I (IsLocalization.Away.invSelf (dilatationParameter φ T n I)) =
    IsLocalization.Away.invSelf (φ T) := by
  apply map_invSelf_of_map_eq
  rw [transitivityMap_algebraMap, dilatationParameter_val]

lemma transitivityMap_injective : Function.Injective (transitivityMap φ T n I) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (dilatationParameter φ T n I) x
  have h1 : transitivityMap φ T n I (algebraMap _ _ a) = 0 := by
    rw [← ha, map_mul, hx, zero_mul]
  rw [transitivityMap_algebraMap] at h1
  have h2 : a = 0 := Subtype.ext h1
  rw [h2, map_zero] at ha
  have hu : IsUnit (algebraMap (dilatationOfMap φ T n I) (Localization.Away (dilatationParameter φ T n I))
      (dilatationParameter φ T n I) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow k
  exact hu.mul_left_eq_zero.mp ha

lemma dilatationMap_val {I₁ : Ideal A} {I₂ : Ideal A'} (h₁ : I₁ ≤ I₂.comap φ) (x : dilatation T n I₁) :
    (dilatationMap φ T n I₁ I₂ h₁ x).1 = Localization.awayMap φ T x.1 := rfl

variable {I'} (h : I ≤ I'.comap φ)
include h

lemma transitivityMap_mem {x : Localization.Away (dilatationParameter φ T n I)} (hx : x ∈ dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I')) :
    transitivityMap φ T n I x ∈ dilatation (φ T) n I' := by
  have hI' : I.map φ ≤ I' := Ideal.map_le_iff_le_comap.mpr h
  let S' : Subring (Localization.Away (dilatationParameter φ T n I)) :=
    (dilatation (φ T) n I').toSubring.comap (transitivityMap φ T n I)
  have hS : ∀ e : dilatationOfMap φ T n I, algebraMap _ (Localization.Away (dilatationParameter φ T n I)) e ∈ S' := by
    intro e
    show transitivityMap φ T n I (algebraMap _ _ e) ∈ dilatation (φ T) n I'
    rw [transitivityMap_algebraMap]
    exact dilatation_mono (φ T) n hI' e.2
  refine dilatation_le (dilatationParameter φ T n I) n (relativeIdeal φ T n I I') S' hS ?_ hx
  rw [relativeIdeal, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, mem_dilatationIdeal]
  show transitivityMap φ T n I _ ∈ dilatation (φ T) n I'
  rw [map_mul, map_pow, transitivityMap_algebraMap, transitivityMap_invSelf]
  exact generator_mul_parameterInvPow_mem_dilatation (φ T) n I' ha

lemma exists_transitivityMap_eq {y : Localization.Away (φ T)} (hy : y ∈ dilatation (φ T) n I') :
    ∃ x ∈ dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I'), transitivityMap φ T n I x = y := by
  let S' : Subring (Localization.Away (φ T)) :=
    (dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I')).toSubring.map (transitivityMap φ T n I)
  have hS : ∀ a : A', algebraMap A' (Localization.Away (φ T)) a ∈ S' := by
    intro a
    refine ⟨algebraMap _ _ (algebraMap A' (dilatationOfMap φ T n I) a), Subalgebra.algebraMap_mem _ _, ?_⟩
    exact transitivityMap_algebraMap φ T n I _
  have hI : I' ≤ dilatationIdeal (φ T) n S' hS := by
    intro a ha
    rw [mem_dilatationIdeal]
    refine ⟨algebraMap _ _ (algebraMap A' (dilatationOfMap φ T n I) a) *
      parameterInvPow (dilatationParameter φ T n I) n,
      generator_mul_parameterInvPow_mem_dilatation _ n _ (Ideal.mem_map_of_mem _ ha), ?_⟩
    show transitivityMap φ T n I _ = _
    rw [map_mul, map_pow, transitivityMap_algebraMap, transitivityMap_invSelf]
    rfl
  obtain ⟨x, hx, rfl⟩ := dilatation_le (φ T) n I' S' hS hI hy
  exact ⟨x, hx, rfl⟩

def transitivityEquiv : dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I') ≃+* dilatation (φ T) n I' :=
  RingEquiv.ofBijective
    (((transitivityMap φ T n I).comp (dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I')).val.toRingHom).codRestrict _
      (fun x => transitivityMap_mem φ T n I h x.2))
    ⟨fun x y hxy => Subtype.ext (transitivityMap_injective φ T n I (congrArg Subtype.val hxy)), by
      rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ := exists_transitivityMap_eq φ T n I h hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩

lemma transitivityEquiv_val (x : dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I')) :
    (transitivityEquiv φ T n I h x).1 = transitivityMap φ T n I x.1 := rfl

lemma dilatation_smooth_trans
    (hs : letI := (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map).toAlgebra
      Algebra.Smooth (dilatation T n I) (dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I'))) :
    (dilatationMap φ T n I I' h).Smooth := by
  set_option synthInstance.maxHeartbeats 400000 in
  letI := (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map).toAlgebra
  have key : dilatationMap φ T n I I' h = (transitivityEquiv φ T n I h).toRingHom.comp
      (algebraMap (dilatation T n I) (dilatation (dilatationParameter φ T n I) n (relativeIdeal φ T n I I'))) := by
    refine RingHom.ext fun x => Subtype.ext ?_
    show Localization.awayMap φ T x.1 = transitivityMap φ T n I
      (algebraMap (dilatationOfMap φ T n I) _ (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map x))
    rw [transitivityMap_algebraMap]
    rfl
  rw [key]
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr hs)
    (RingHom.Smooth.of_bijective (transitivityEquiv φ T n I h).bijective)

end

section

variable {A A' : Type u} [CommRing A] [CommRing A']

lemma dilatation_eq_adjoin (T : A) (n : ℕ) (I : Ideal A) (s : Set A) (hs : Ideal.span s = I) :
    dilatation T n I = Algebra.adjoin A ((fun a => algebraMap A (Localization.Away T) a * parameterInvPow T n) '' s) := by
  apply le_antisymm
  · show FormalTubes.dilatation T I n ≤ _
    unfold FormalTubes.dilatation
    apply Algebra.adjoin_le
    rintro x ⟨w, hw, rfl⟩
    rw [← hs] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) hx
  · apply Algebra.adjoin_le
    rintro x ⟨a, ha, rfl⟩
    exact generator_mul_parameterInvPow_mem_dilatation T n I (hs ▸ Ideal.subset_span ha)

lemma dilatation_noetherian [IsNoetherianRing A] (T : A) (n : ℕ) (I : Ideal A) :
    IsNoetherianRing (dilatation T n I) := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  have hfg : (dilatation T n I).FG := by
    refine ⟨s.image fun a => algebraMap A (Localization.Away T) a * parameterInvPow T n, ?_⟩
    rw [Finset.coe_image, dilatation_eq_adjoin T n I _ hs]
  haveI : Algebra.FiniteType A (dilatation T n I) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing A _

lemma span_pow_le_comap_relativeIdeal (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A) {I' : Ideal A'} (h : I ≤ I'.comap φ)
    (hTn : T ^ n ∈ I) :
    Ideal.span {algebraMap A (dilatation T n I) T ^ n} ≤
      (relativeIdeal φ T n I I').comap (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow]
  have hT : dilatationMap φ T n I (I.map φ) Ideal.le_comap_map (algebraMap A (dilatation T n I) T) =
      algebraMap A' (dilatationOfMap φ T n I) (φ T) := Subtype.ext (awayMap_algebraMap φ T T)
  rw [hT, ← map_pow, ← map_pow φ]
  exact Ideal.mem_map_of_mem _ (h hTn)

def DilatationSmoothOfSmoothAlgebra : Prop :=
  ∀ (D E : Type u) [CommRing D] [CommRing E] [Algebra D E] (T : D) (n : ℕ) (J : Ideal E)
    (h : Ideal.span {T ^ n} ≤ J.comap (algebraMap D E)),
    IsNoetherianRing D → T ∈ nonZeroDivisors D → Algebra.Smooth D E →
    (Ideal.quotientMap J (algebraMap D E) h).Smooth → Algebra.Smooth D (dilatation (algebraMap D E T) n J)

def DilatationQuotientBaseChange : Prop :=
  ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A)
    (I' : Ideal A') (h : I ≤ I'.comap φ) (hTn : T ^ n ∈ I), IsNoetherianRing A → φ.Smooth →
    (Ideal.quotientMap I' φ h).Smooth →
    (Ideal.quotientMap (relativeIdeal φ T n I I') (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map)
      (span_pow_le_comap_relativeIdeal φ T n I h hTn)).Smooth

def DilatationMapSmooth : Prop :=
  ∀ (A A' : Type u) [CommRing A] [CommRing A'] (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A)
    (I' : Ideal A') (h : I ≤ I'.comap φ), IsNoetherianRing A → T ∈ nonZeroDivisors A → T ^ n ∈ I →
    φ.Smooth → (Ideal.quotientMap I' φ h).Smooth → (dilatationMap φ T n I I' h).Smooth

theorem dilatationMap_smooth_of_smooth_algebra (hK : DilatationSmoothOfSmoothAlgebra.{u}) (hQ : DilatationQuotientBaseChange.{u}) : DilatationMapSmooth.{u} := by
  intro A A' _ _ φ T n I I' h hA hT hTn hφ hI'
  haveI := dilatation_noetherian T n I
  letI := (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map).toAlgebra
  have hE : Algebra.Smooth (dilatation T n I) (dilatationOfMap φ T n I) :=
    dilatationMap_smooth_of_smooth φ T n I hφ
  have hq := hQ A A' φ T n I I' h hTn hA hφ hI'
  exact dilatation_smooth_trans φ T n I h
    (hK (dilatation T n I) (dilatationOfMap φ T n I) (algebraMap A _ T) n (relativeIdeal φ T n I I')
      (span_pow_le_comap_relativeIdeal φ T n I h hTn) inferInstance
      (parameter_mem_nonZeroDivisors_dilatation T n I) hE hq)

end

section

variable {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') (T : A) (n : ℕ) (I : Ideal A)
  {I' : Ideal A'}

abbrev SourceQuotient := dilatation T n I ⧸ Ideal.span {algebraMap A (dilatation T n I) T ^ n}

abbrev TargetQuotient (I' : Ideal A') := dilatationOfMap φ T n I ⧸ relativeIdeal φ T n I I'

lemma algebraMap_mem_span_parameter_pow {a : A} (ha : a ∈ I) :
    algebraMap A (dilatation T n I) a ∈ Ideal.span {algebraMap A (dilatation T n I) T ^ n} := by
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, generator_mul_parameterInvPow_mem_dilatation T n I ha⟩, Subtype.ext ?_⟩
  show algebraMap A _ a * parameterInvPow T n * (algebraMap A (Localization.Away T) T) ^ n = algebraMap A _ a
  rw [mul_assoc, mul_comm (parameterInvPow T n), parameter_pow_mul_parameterInvPow, mul_one]

def sourceQuotientMap : A ⧸ I →+* SourceQuotient T n I :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk _).comp (algebraMap A (dilatation T n I)))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (algebraMap_mem_span_parameter_pow T n I ha))

def targetQuotientMap (I' : Ideal A') : A' ⧸ I' →+* TargetQuotient φ T n I I' :=
  Ideal.Quotient.lift I' ((Ideal.Quotient.mk _).comp (algebraMap A' (dilatationOfMap φ T n I)))
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))

lemma dilatationMap_algebraMap (a : A) : dilatationMap φ T n I (I.map φ) Ideal.le_comap_map (algebraMap A _ a) =
    algebraMap A' (dilatationOfMap φ T n I) (φ a) := by
  exact Subtype.ext (awayMap_algebraMap φ T a)

variable (h : I ≤ I'.comap φ) (hTn : T ^ n ∈ I)

abbrev dilatationQuotientMap : SourceQuotient T n I →+* TargetQuotient φ T n I I' :=
  Ideal.quotientMap (relativeIdeal φ T n I I') (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map) (span_pow_le_comap_relativeIdeal φ T n I h hTn)

lemma dilatationQuotientMap_sourceQuotientMap (b : A ⧸ I) :
    dilatationQuotientMap φ T n I h hTn (sourceQuotientMap T n I b) = targetQuotientMap φ T n I I' (Ideal.quotientMap I' φ h b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [sourceQuotientMap, targetQuotientMap, dilatationQuotientMap, Ideal.Quotient.lift_mk,
    Ideal.quotientMap_mk, RingHom.comp_apply, dilatationMap_algebraMap]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem dilatation_quotient_base_change : DilatationQuotientBaseChange.{u} := by
  intro A A' _ _ φ T n I I' h hTn _ hφ hq
  change (dilatationQuotientMap φ T n I h hTn).Smooth
  letI : Algebra (A ⧸ I) (SourceQuotient T n I) := (sourceQuotientMap T n I).toAlgebra
  letI : Algebra (A ⧸ I) (A' ⧸ I') := (Ideal.quotientMap I' φ h).toAlgebra
  letI : Algebra (A ⧸ I) (TargetQuotient φ T n I I') :=
    ((targetQuotientMap φ T n I I').comp (Ideal.quotientMap I' φ h)).toAlgebra
  let f : SourceQuotient T n I →ₐ[A ⧸ I] TargetQuotient φ T n I I' :=
    { dilatationQuotientMap φ T n I h hTn with
      commutes' := fun b => dilatationQuotientMap_sourceQuotientMap φ T n I h hTn b }
  let g : (A' ⧸ I') →ₐ[A ⧸ I] TargetQuotient φ T n I I' :=
    { targetQuotientMap φ T n I I' with commutes' := fun _ => rfl }
  let Φ := Algebra.TensorProduct.productMap f g
  letI : Algebra A A' := φ.toAlgebra
  haveI : Algebra.Smooth A A' := hφ
  let e := dilatationBaseChange T n I A'
  letI : Algebra A (SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I')) :=
    ((algebraMap (A ⧸ I) (SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I'))).comp (Ideal.Quotient.mk I)).toAlgebra
  let F : dilatation T n I →ₐ[A] SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I') :=
    { toRingHom := (algebraMap (SourceQuotient T n I) (SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I'))).comp
        (Ideal.Quotient.mk _)
      commutes' := fun a => by
        show (Ideal.Quotient.mk _ (algebraMap A (dilatation T n I) a)) ⊗ₜ[A ⧸ I] (1 : A' ⧸ I') =
          algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I a)
        rw [Algebra.TensorProduct.algebraMap_apply]
        rfl }
  let G : A' →ₐ[A] SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I') :=
    { toRingHom := (Algebra.TensorProduct.includeRight :
          (A' ⧸ I') →ₐ[A ⧸ I] SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I')).toRingHom.comp (Ideal.Quotient.mk I')
      commutes' := fun a => by
        show (1 : SourceQuotient T n I) ⊗ₜ[A ⧸ I] (Ideal.Quotient.mk I' (φ a)) =
          algebraMap (A ⧸ I) _ (Ideal.Quotient.mk I a)
        rw [Algebra.TensorProduct.algebraMap_apply']
        rfl }
  let Ψ₀ : dilatationOfMap φ T n I →+* SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I') :=
    (Algebra.TensorProduct.productMap F G).toRingHom.comp e.symm.toRingHom
  have heA : ∀ a : A', e.symm (algebraMap A' (dilatationOfMap φ T n I) a) = 1 ⊗ₜ a := by
    intro a
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    show algebraMap A' (Localization.Away (φ T)) a = (dilatationBaseChangeMap T n I A' (1 ⊗ₜ a)).1
    rw [dilatationBaseChangeMap_tmul, OneMemClass.coe_one, map_one, one_mul]
    rfl
  have heD : ∀ d : dilatation T n I, e.symm (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map d) = d ⊗ₜ 1 := by
    intro d
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    show Localization.awayMap φ T d.1 = (dilatationBaseChangeMap T n I A' (d ⊗ₜ 1)).1
    rw [dilatationBaseChangeMap_tmul, map_one, mul_one]
    rfl
  have hker : relativeIdeal φ T n I I' ≤ RingHom.ker Ψ₀ := by
    rw [relativeIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    show Algebra.TensorProduct.productMap F G (e.symm _) = 0
    rw [heA, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    show (1 : SourceQuotient T n I) ⊗ₜ[A ⧸ I] (Ideal.Quotient.mk I' a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.tmul_zero]
  let Ψ : TargetQuotient φ T n I I' →+* SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I') :=
    Ideal.Quotient.lift _ Ψ₀ fun a ha => hker ha
  have hleft : ∀ x, Ψ (Φ x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s q =>
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective s
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul]
      have h1 : Ψ (f (Ideal.Quotient.mk _ d)) = (Ideal.Quotient.mk _ d) ⊗ₜ[A ⧸ I] (1 : A' ⧸ I') := by
        show Algebra.TensorProduct.productMap F G (e.symm (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map d)) = _
        rw [heD, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
        rfl
      have h2 : Ψ (g (Ideal.Quotient.mk _ a)) = (1 : SourceQuotient T n I) ⊗ₜ[A ⧸ I] (Ideal.Quotient.mk _ a) := by
        show Algebra.TensorProduct.productMap F G (e.symm (algebraMap A' (dilatationOfMap φ T n I) a)) = _
        rw [heA, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
        rfl
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hright : ∀ y, Φ (Ψ y) = y := by
    intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    suffices hw : ∀ w, Φ (Algebra.TensorProduct.productMap F G w) = Ideal.Quotient.mk _ (e w) by
      have := hw (e.symm z)
      rw [AlgEquiv.apply_symm_apply] at this
      exact this
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul d a =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul]
      have h1 : Φ (F d) = Ideal.Quotient.mk _ (dilatationMap φ T n I (I.map φ) Ideal.le_comap_map d) := by
        show Algebra.TensorProduct.productMap f g ((Ideal.Quotient.mk _ d) ⊗ₜ[A ⧸ I] (1 : A' ⧸ I')) = _
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
        rfl
      have h2 : Φ (G a) = Ideal.Quotient.mk _ (algebraMap A' (dilatationOfMap φ T n I) a) := by
        show Algebra.TensorProduct.productMap f g ((1 : SourceQuotient T n I) ⊗ₜ[A ⧸ I] (Ideal.Quotient.mk _ a)) = _
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
        rfl
      rw [h1, h2, ← map_mul]
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have hbij : Function.Bijective Φ :=
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  have key : dilatationQuotientMap φ T n I h hTn =
      Φ.toRingHom.comp (algebraMap (SourceQuotient T n I) (SourceQuotient T n I ⊗[A ⧸ I] (A' ⧸ I'))) := by
    refine RingHom.ext fun s => ?_
    show _ = Algebra.TensorProduct.productMap f g (s ⊗ₜ[A ⧸ I] (1 : A' ⧸ I'))
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    rfl
  rw [key]
  haveI : Algebra.Smooth (A ⧸ I) (A' ⧸ I') := hq
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr inferInstance) (RingHom.Smooth.of_bijective hbij)

end

theorem dilatation_smooth_of_smooth_algebra : DilatationSmoothOfSmoothAlgebra.{u} := by
  intro D E _ _ _ T n J h hD hT hE hq
  have hq' : (letI := Ideal.Quotient.algebraQuotientOfLEComap h
      Algebra.Smooth (D ⧸ Ideal.span {T ^ n}) (E ⧸ J)) := by
    have heq : Ideal.Quotient.algebraQuotientOfLEComap h =
        (Ideal.quotientMap J (algebraMap D E) h).toAlgebra :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [heq]
    exact hq
  exact FormalTubes.smooth_dilatation_of_smooth_quotient D E T J n h hD hT hE hq'

theorem dilatationMap_smooth : DilatationMapSmooth.{u} := by
  exact dilatationMap_smooth_of_smooth_algebra dilatation_smooth_of_smooth_algebra dilatation_quotient_base_change

end

end Desingularization.FunctorialResolution.DilatationSmoothness
