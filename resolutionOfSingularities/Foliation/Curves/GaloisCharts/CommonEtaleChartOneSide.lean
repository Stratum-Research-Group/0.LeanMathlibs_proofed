import Mathlib
import Foliation.Curves.GaloisCharts.CoarseModelSeparated
import Foliation.Curves.GaloisCharts.AdjoinRootAndUnityEtale
import Foliation.Curves.GaloisCharts.GaloisChartIntegralClosure
import Foliation.Curves.GaloisCharts.AwayLocalizationFunctionField

namespace Foliation.Curves.GaloisCharts
open Polynomial

universe u

theorem eq_zeta_pow_mul_of_pow_eq_pow {F : Type u} [Field F] {m : ℕ} {ζ x r : F} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (hx : x ≠ 0)
    (h : r ^ m = x ^ m) : ∃ i : ℕ, r = ζ ^ i * x := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have h1 : (r / x) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hx)]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hx]⟩

section Side
variable {k K L L'' : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
  [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
  [Field L''] [Algebra K L''] [Algebra k L''] [IsScalarTower k K L'']
  [Algebra L L''] [IsScalarTower k L L''] [IsScalarTower K L L'']

theorem exists_etale_awaySubalgebra_integralClosureIn_of_unit_ratio [FiniteDimensional K L] [IsGalois K L] (m : ℕ) (A A₀ : Subalgebra k K) (G G' f : K)
    (hAfg : A.FG) (hAfr : HasFractionField k A) (hAic : IsIntegrallyClosed A)
    (hf : f ∈ A) (hf0 : f ≠ 0) (hA₀ : awaySubalgebra k A f = A₀) (hG0 : G ≠ 0) (hG'0 : G' ≠ 0)
    (hu : G' / G ∈ A₀) (hu' : G / G' ∈ A₀)
    (g ζ : L) (hch : IsGaloisChart k A m G g ζ (integralClosureIn k A L))
    (g' : L'') (hg' : g' ^ m = algebraMap K L'' G')
    (hgen : Algebra.adjoin K
      {r : L'' | r ^ m = algebraMap K L'' G ∨ r ^ m = algebraMap K L'' G' ∨ r ^ m = 1} = ⊤) :
    ∃ φ : awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f) →ₐ[k] integralClosureIn k A₀ L'',
      (∀ a, (φ a : L'') = algebraMap L L'' a) ∧ φ.toRingHom.Etale ∧
      ∀ Q : Ideal (awaySubalgebra k (integralClosureIn k A L) (algebraMap K L f)), Q.IsPrime →
        ∃ Q'' : Ideal (integralClosureIn k A₀ L''), Q''.IsPrime ∧ Q''.comap φ.toRingHom = Q := by
  obtain ⟨-, -, hm, hg, hζ, -, -⟩ := hch
  obtain ⟨-, hCfr, hCic, -, -⟩ := integralClosureGaloisProperties k K L A hAfg hAfr hAic
  have hfC : algebraMap K L f ∈ integralClosureIn k A L := isIntegral_algebraMap (R := A) (x := (⟨f, hf⟩ : A))
  set C := integralClosureIn k A L with hCdef
  let fC : C := ⟨algebraMap K L f, hfC⟩
  have hfL : (fC : L) ≠ 0 := (_root_.map_ne_zero _).2 hf0
  have hfC0 : fC ≠ 0 := fun h => hfL (congrArg Subtype.val h)
  set E := awaySubalgebra k C (fC : L) with hEdef

  have hEic : IsIntegrallyClosed E := by
    letI := algebraAwaySub k C fC
    haveI := isLocalization_awaySubalgebra k C fC hfL
    haveI := hCic
    exact isIntegrallyClosed_of_isLocalization (R := C) E (Submonoid.powers fC)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hfC0)
  have hEfr : HasFractionField k E := hasFractionField_awaySubalgebra k C hCfr _
  have hfi : f⁻¹ ∈ A₀ := by rw [← hA₀]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
  have hAA₀ : A ≤ A₀ := by
    rw [← hA₀]; exact fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

  have hA₀E : ∀ a ∈ A₀, algebraMap K L a ∈ E := by
    intro a ha
    rw [← hA₀] at ha
    have : awaySubalgebra k A f ≤ E.comap (IsScalarTower.toAlgHom k K L) := by
      unfold awaySubalgebra
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | hx)
      · show algebraMap K L f⁻¹ ∈ E
        rw [map_inv₀]; exact inv_mem_awaySubalgebra k C _
      · show algebraMap K L x ∈ E
        exact le_awaySubalgebra k C _ (isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A)))
    exact this ha

  have hEint : ∀ x ∈ E, IsIntegral A₀ x := by
    have : E ≤ (integralClosure A₀ L).restrictScalars k := by
      rw [hEdef]
      unfold awaySubalgebra
      rw [Algebra.adjoin_le_iff]
      rintro x (rfl | hx)
      · show IsIntegral A₀ (fC : L)⁻¹
        have : (fC : L)⁻¹ = algebraMap A₀ L ⟨f⁻¹, hfi⟩ := by
          show (algebraMap K L f)⁻¹ = algebraMap K L f⁻¹
          rw [map_inv₀]
        rw [this]; exact isIntegral_algebraMap
      · show IsIntegral A₀ x
        have hx' : IsIntegral A x := hx
        exact hx'.map_of_comp_eq (Subalgebra.inclusion hAA₀).toRingHom (RingHom.id L) (RingHom.ext fun _ => rfl)
    exact fun x hx => this hx
  have hEint'' : ∀ e : E, IsIntegral A₀ (algebraMap E L'' e) := fun e =>
    (hEint e e.2).map_of_comp_eq (RingHom.id A₀) (algebraMap L L'')
      (RingHom.ext fun a => IsScalarTower.algebraMap_apply K L L'' (a : K))

  have hm0 : m ≠ 0 := hm.ne'
  have hgL : g ≠ 0 := by
    rintro rfl
    apply hG0
    have : algebraMap K L G = 0 := by rw [← hg, zero_pow hm0]
    exact (_root_.map_eq_zero_iff _ (algebraMap K L).injective).1 this
  have hg'' : algebraMap L L'' g ≠ 0 := (_root_.map_ne_zero _).2 hgL
  have hg'0 : g' ≠ 0 := by
    rintro rfl
    apply hG'0
    have : algebraMap K L'' G' = 0 := by rw [← hg', zero_pow hm0]
    exact (_root_.map_eq_zero_iff _ (algebraMap K L'').injective).1 this
  set w : L'' := g' / algebraMap L L'' g with hwdef
  let uE : E := ⟨algebraMap K L (G' / G), hA₀E _ hu⟩
  have huE : IsUnit uE := by
    refine IsUnit.of_mul_eq_one (⟨algebraMap K L (G / G'), hA₀E _ hu'⟩ : E) (Subtype.ext ?_)
    show algebraMap K L (G' / G) * algebraMap K L (G / G') = 1
    rw [← _root_.map_mul, show G' / G * (G / G') = 1 by field_simp, _root_.map_one]
  have hwE : w ^ m = algebraMap E L'' uE := by
    show w ^ m = algebraMap L L'' (algebraMap K L (G' / G))
    rw [hwdef, div_pow, hg', ← _root_.map_pow, hg, map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply K L L'',
      ← IsScalarTower.algebraMap_apply K L L'']
  have hmE : IsUnit (m : E) := by
    have h1 : IsUnit (m : k) := (Nat.cast_ne_zero.2 hm0).isUnit
    have h2 := h1.map (algebraMap k E)
    rwa [_root_.map_natCast] at h2
  have hinj : Function.Injective (algebraMap E L'') := fun a b h =>
    Subtype.ext ((algebraMap L L'').injective h)

  set S : Subalgebra E L'' := Algebra.adjoin E ({w, 1} : Set L'') with hSdef
  have hwS : w ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hrange : ∀ y : L, ∃ a ∈ S, ∃ b : E, b ≠ 0 ∧ algebraMap L L'' y = a / algebraMap E L'' b := by
    intro y
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hEfr y
    refine ⟨algebraMap E L'' ⟨a, ha⟩, S.algebraMap_mem _, ⟨b, hb⟩, fun h => hb0 (congrArg Subtype.val h), ?_⟩
    show algebraMap L L'' (a / b) = algebraMap L L'' a / algebraMap L L'' b
    rw [map_div₀]
  have hζ'' : IsPrimitiveRoot (algebraMap L L'' ζ) m := hζ.map_of_injective (algebraMap L L'').injective
  have hT : ∀ x : L'', ∃ a ∈ S, ∃ b : E, b ≠ 0 ∧ x = a / algebraMap E L'' b := by
    intro x
    have hx : x ∈ Algebra.adjoin K
        {r : L'' | r ^ m = algebraMap K L'' G ∨ r ^ m = algebraMap K L'' G' ∨ r ^ m = 1} := by
      rw [hgen]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr | hr
      · rw [IsScalarTower.algebraMap_apply K L L'', ← hg, _root_.map_pow] at hr
        obtain ⟨i, rfl⟩ := eq_zeta_pow_mul_of_pow_eq_pow hζ'' hm hg'' hr
        rw [← _root_.map_pow, ← _root_.map_mul]
        exact hrange _
      · rw [← hg'] at hr
        obtain ⟨i, rfl⟩ := eq_zeta_pow_mul_of_pow_eq_pow hζ'' hm hg'0 hr
        obtain ⟨a, ha, b, hb0, hab⟩ := hrange (ζ ^ i * g)
        refine ⟨a * w, S.mul_mem ha hwS, b, hb0, ?_⟩
        have hb : algebraMap E L'' b ≠ 0 := (_root_.map_ne_zero_iff _ hinj).2 hb0
        have e1 : algebraMap L L'' ζ ^ i * g' = algebraMap L L'' (ζ ^ i * g) * w := by
          rw [hwdef, _root_.map_mul, _root_.map_pow]; field_simp
        rw [e1, hab]; field_simp
      · rw [← one_pow m] at hr
        obtain ⟨i, rfl⟩ := eq_zeta_pow_mul_of_pow_eq_pow hζ'' hm one_ne_zero hr
        rw [mul_one, ← _root_.map_pow]
        exact hrange _
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply K L L'']; exact hrange _
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb0, rfl⟩ := hx
      obtain ⟨a', ha', b', hb0', rfl⟩ := hy
      have hb : algebraMap E L'' b ≠ 0 := (_root_.map_ne_zero_iff _ hinj).2 hb0
      have hb' : algebraMap E L'' b' ≠ 0 := (_root_.map_ne_zero_iff _ hinj).2 hb0'
      refine ⟨a * algebraMap E L'' b' + a' * algebraMap E L'' b,
        S.add_mem (S.mul_mem ha (S.algebraMap_mem _)) (S.mul_mem ha' (S.algebraMap_mem _)),
        b * b', mul_ne_zero hb0 hb0', ?_⟩
      rw [_root_.map_mul, div_add_div _ _ hb hb']
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb0, rfl⟩ := hx
      obtain ⟨a', ha', b', hb0', rfl⟩ := hy
      refine ⟨a * a', S.mul_mem ha ha', b * b', mul_ne_zero hb0 hb0', ?_⟩
      rw [_root_.map_mul, div_mul_div_comm]

  haveI := hEic
  have hcore : Algebra.Etale E (integralClosure E L'') :=
    adjoinRootAndUnityEtaleIntegralClosure E L'' hinj m hmE uE huE w 1 hwE (one_pow m) (fun x => by
      obtain ⟨a, ha, b, hb0, rfl⟩ := hT x
      exact ⟨a, ha, _, S.algebraMap_mem b, (_root_.map_ne_zero_iff _ hinj).2 hb0, rfl⟩)

  have hcar : ∀ x : L'', x ∈ integralClosure E L'' ↔ x ∈ integralClosureIn k A₀ L'' := by
    intro x
    change IsIntegral E x ↔ IsIntegral A₀ x
    constructor
    · intro hx
      let θ : E →+* integralClosure A₀ L'' :=
        (algebraMap E L'').codRestrict (integralClosure A₀ L'') hEint''
      have h1 : IsIntegral (integralClosure A₀ L'') x :=
        hx.map_of_comp_eq θ (RingHom.id L'') (RingHom.ext fun _ => rfl)
      let C := integralClosure A₀ L''
      letI aAC : Algebra A₀ C := C.algebra
      letI aCL : Algebra C L'' := C.toAlgebra
      let aAL : Algebra A₀ L'' := inferInstance
      letI : @IsScalarTower A₀ C L'' aAC.toSMul aCL.toSMul aAL.toSMul :=
        @IsScalarTower.of_algebraMap_eq A₀ C L'' A₀.toCommSemiring C.toCommSemiring inferInstance
          aAC aCL aAL (fun _ => rfl)
      letI : Algebra.IsIntegral A₀ C := integralClosure.algebraIsIntegral
      exact isIntegral_trans (R := A₀) (A := C) x h1
    · intro hx
      let θ : A₀ →+* E :=
        ((algebraMap K L).comp (algebraMap A₀ K)).codRestrict E.toSubsemiring (fun a => hA₀E a a.2)
      exact hx.map_of_comp_eq θ (RingHom.id L'')
        (RingHom.ext fun a => (IsScalarTower.algebraMap_apply K L L'' (a : K)).symm)
  let e : integralClosure E L'' ≃+* integralClosureIn k A₀ L'' :=
    { toFun := fun x => ⟨x, (hcar x).1 x.2⟩, invFun := fun x => ⟨x, (hcar x).2 x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl,
      map_add' := fun _ _ => rfl }
  let φ : E →ₐ[k] integralClosureIn k A₀ L'' :=
    ((IsScalarTower.toAlgHom k L L'').comp E.val).codRestrict (integralClosureIn k A₀ L'') (fun e => hEint'' e)
  have hcomp : φ.toRingHom = (e : integralClosure E L'' →+* integralClosureIn k A₀ L'').comp
      (algebraMap E (integralClosure E L'')) := RingHom.ext fun _ => rfl
  refine ⟨φ, fun _ => rfl, ?_, ?_⟩
  · rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.2 hcore)
      (RingHom.Etale.of_bijective e.bijective)
  · intro Q hQ
    have hinj2 : Function.Injective (algebraMap E (integralClosure E L'')) := fun a b h =>
      hinj (congrArg Subtype.val h)
    obtain ⟨Q', -, hQ', hQ'c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integralClosure E L'') Q ⊥
      (Ideal.comap_bot_le_of_injective _ hinj2)
    haveI := hQ'
    refine ⟨Q'.comap (e.symm : integralClosureIn k A₀ L'' →+* integralClosure E L''), inferInstance, ?_⟩
    rw [Ideal.comap_comap, ← hQ'c]
    rfl

end Side

end Foliation.Curves.GaloisCharts
