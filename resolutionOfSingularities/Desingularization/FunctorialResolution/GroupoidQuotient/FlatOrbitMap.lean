import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GeneralLinearTorsor.FurtherLocalization
universe u

namespace Desingularization.FunctorialResolution.GroupoidQuotient

open MvPolynomial GeneralLinearTorsor

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ} {f : R}

lemma flat_kerLift_of_flat_localization {L N : ℕ} {κ : Fin L → MvPolynomial (Fin r × Fin r) R}
    {ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)} {p : R} (hf : f ≠ 0) (hfp : f * p ≠ 0)
    {c₀ : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f} {c : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r (f * p)}
    (H : EquivariantCoordinates c κ N ρ) (hcφ : c = (localizeFurther (k := k) p).comp c₀) {s₀ : MatrixCoordinateLocalization R r f}
    (hfl : ((algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀)).comp (invariantImageInclusion c₀).toRingHom).Flat)
    (hγ : ∀ (q : Ideal (MatrixCoordinateLocalization R r (f * p))) [q.IsPrime], twistedResidueMap (k := k) q (localizeFurther (k := k) p s₀) ≠ 0)
    (T : Type u) [CommRing T] [Algebra k T] [Algebra (MatrixCoordinateLocalization R r f) T] [Algebra (Localization.Away s₀) T]
    [IsScalarTower (MatrixCoordinateLocalization R r f) (Localization.Away s₀) T] [IsScalarTower k (MatrixCoordinateLocalization R r f) T]
    [IsLocalization.Away (algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀)
      (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (C p))) T] :
    (RingHom.kerLift c.toRingHom).Flat := by
  classical
  subst hcφ
  letI : Algebra (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) := (localizeFurther (k := k) p).toRingHom.toAlgebra
  haveI hB : IsLocalization.Away (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) (MatrixCoordinateLocalization R r (f * p)) := localizeFurther_isLocalization (k := k) p hf hfp
  haveI hT : IsLocalization.Away ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀) T := IsLocalization.Away.mul (Localization.Away s₀) T s₀ _
  have hprodT : IsUnit (algebraMap (MatrixCoordinateLocalization R r f) T ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hprodT
  have hcpT : IsUnit (algebraMap (MatrixCoordinateLocalization R r f) T (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p))) := isUnit_of_mul_isUnit_left hprodT
  have hs₀T : IsUnit (algebraMap (MatrixCoordinateLocalization R r f) T s₀) := isUnit_of_mul_isUnit_right hprodT
  
  let ls₀ : (MatrixCoordinateLocalization R r (f * p)) →+* T := IsLocalization.Away.lift (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) hcpT
  have hls₀ : ∀ a : MatrixCoordinateLocalization R r f, ls₀ (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) a) = algebraMap (MatrixCoordinateLocalization R r f) T a :=
    fun a => IsLocalization.Away.lift_eq _ hcpT a
  let ls : (MatrixCoordinateLocalization R r (f * p)) →ₐ[k] T :=
    { ls₀ with
      commutes' := fun a => by
        have h1 : algebraMap k (MatrixCoordinateLocalization R r (f * p)) a = algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) (algebraMap k (MatrixCoordinateLocalization R r f) a) :=
          ((localizeFurther (k := k) p).commutes a).symm
        change ls₀ (algebraMap k (MatrixCoordinateLocalization R r (f * p)) a) = algebraMap k T a
        rw [h1, hls₀, ← IsScalarTower.algebraMap_apply] }
  
  letI : Algebra (MatrixCoordinateLocalization R r (f * p)) T := ls₀.toAlgebra
  haveI : IsScalarTower (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) T := IsScalarTower.of_algebraMap_eq (fun a => (hls₀ a).symm)
  haveI : IsLocalization (Submonoid.powers (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) ⊔ Submonoid.powers s₀) T := by
    refine IsLocalization.of_le (Submonoid.powers ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀)) _ ?_ ?_
    · rw [Submonoid.powers_le]
      exact Submonoid.mul_mem _ (Submonoid.mem_sup_left (Submonoid.mem_powers _))
        (Submonoid.mem_sup_right (Submonoid.mem_powers _))
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submonoid.mem_sup.mp hx
      obtain ⟨m, rfl⟩ := hy
      obtain ⟨n, rfl⟩ := hz
      rw [map_mul, map_pow, map_pow]
      exact (hcpT.pow m).mul (hs₀T.pow n)
  haveI : IsLocalization (Submonoid.map (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)))
      (Submonoid.powers (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) ⊔ Submonoid.powers s₀)) T :=
    IsLocalization.isLocalization_of_submonoid_le (MatrixCoordinateLocalization R r (f * p)) T (Submonoid.powers (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p))) _ le_sup_left
  have hlsflat : ls.Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.map (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)))
      (Submonoid.powers (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) ⊔ Submonoid.powers s₀)))
  
  have hker : RingHom.ker ((localizeFurther (k := k) p).comp c₀).toRingHom = RingHom.ker c₀.toRingHom :=
    RingHom.ker_comp_of_injective c₀.toRingHom (localizeFurther_injective (k := k) p hf hfp)
  let e : (MvPolynomial (Fin L) k ⧸ RingHom.ker c₀.toRingHom) ≃+*
      (MvPolynomial (Fin L) k ⧸ RingHom.ker ((localizeFurther (k := k) p).comp c₀).toRingHom) :=
    Ideal.quotEquivOfEq hker.symm
  have hST : (algebraMap (Localization.Away s₀) T).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat T (Submonoid.powers
      (algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀) (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)))))
  have hcompeq : (ls.comp (invariantImageInclusion ((localizeFurther (k := k) p).comp c₀))).toRingHom.comp
      e.toRingHom = (algebraMap (Localization.Away s₀) T).comp
        ((algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀)).comp (invariantImageInclusion c₀).toRingHom) := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x => ?_
    change ls₀ (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) (c₀ x)) =
      algebraMap (Localization.Away s₀) T (algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀) (c₀ x))
    rw [hls₀, ← IsScalarTower.algebraMap_apply]
  have hflat₁ := RingHom.Flat.comp (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
    (hcompeq ▸ RingHom.Flat.comp hfl hST)
  have hcompflat : (ls.comp (invariantImageInclusion ((localizeFurther (k := k) p).comp c₀))).Flat := by
    have hid : (((ls.comp (invariantImageInclusion ((localizeFurther (k := k) p).comp c₀))).toRingHom.comp
        e.toRingHom).comp e.symm.toRingHom) =
        (ls.comp (invariantImageInclusion ((localizeFurther (k := k) p).comp c₀))).toRingHom :=
      RingHom.ext fun y => congrArg (ls.comp (invariantImageInclusion ((localizeFurther (k := k) p).comp c₀)))
        (e.apply_symm_apply y)
    rw [hid] at hflat₁
    exact hflat₁
  
  have hres : ∀ (q : Ideal (MatrixCoordinateLocalization R r (f * p))) [q.IsPrime],
      ∃ x' : T →ₐ[k] ResidueFieldAtPrime q, x'.comp ls = twistedResidueMap (k := k) q := by
    intro q _
    let g : (MatrixCoordinateLocalization R r f) →+* ResidueFieldAtPrime q :=
      (twistedResidueMap (k := k) q).toRingHom.comp (localizeFurther (k := k) p).toRingHom
    have hg : IsUnit (g ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀)) := by
      have hgm : g ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀) = g (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * g s₀ := map_mul g _ _
      rw [hgm]
      refine IsUnit.mul ?_ (isUnit_iff_ne_zero.mpr (hγ q))
      exact (IsLocalization.Away.algebraMap_isUnit (S := MatrixCoordinateLocalization R r (f * p)) (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p))).map
        (twistedResidueMap (k := k) q)
    let x₀ : T →+* ResidueFieldAtPrime q := IsLocalization.Away.lift ((algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p)) * s₀) hg
    have hx₀ : ∀ a : MatrixCoordinateLocalization R r f, x₀ (algebraMap (MatrixCoordinateLocalization R r f) T a) = g a :=
      fun a => IsLocalization.Away.lift_eq _ hg a
    have hext : x₀.comp ls₀ = (twistedResidueMap (k := k) q).toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C p))) (RingHom.ext fun a => ?_)
      change x₀ (ls₀ (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * p)) a)) = twistedResidueMap (k := k) q (localizeFurther (k := k) p a)
      rw [hls₀, hx₀]
      rfl
    refine ⟨{ x₀ with commutes' := fun a => ?_ }, ?_⟩
    · change x₀ (algebraMap k T a) = algebraMap k (ResidueFieldAtPrime q) a
      rw [IsScalarTower.algebraMap_apply k (MatrixCoordinateLocalization R r f) T, hx₀]
      change twistedResidueMap (k := k) q (localizeFurther (k := k) p (algebraMap k (MatrixCoordinateLocalization R r f) a)) = _
      rw [AlgHom.commutes, AlgHom.commutes]
    · exact AlgHom.ext fun b => DFunLike.congr_fun hext b
  exact flat_kerLift_of_flat_factorization H ls hlsflat hcompflat hres

theorem flat_orbit_map_over_dense_open : FlatOrbitMapOverDenseOpen.{u} := by
  intro k R _ _ _ _ _ r L N κ ρ f hf hρ hequiv
  classical
  let c₀ : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f :=
    MvPolynomial.aeval fun i => orbitCoordinateValue f κ N i
  obtain ⟨s₀, hs₀, hfl⟩ := exists_flat_localization_invariantImageInclusion (k := k) hf c₀
  
  haveI hloc : IsLocalization.Away (denominator R r f) (MatrixCoordinateLocalization R r f) := Localization.isLocalization
  obtain ⟨⟨P, m⟩, hPm⟩ := IsLocalization.surj (Submonoid.powers (denominator R r f)) s₀
  have hP : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hPm
    have hmu : IsUnit (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (m : MatrixPolynomialRing R r)) :=
      IsLocalization.map_units _ m
    exact hs₀ ((hmu.mul_left_eq_zero).mp hPm)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hP
  
  have hfa : f * MvPolynomial.coeff d P ≠ 0 := mul_ne_zero hf hd
  refine ⟨f * MvPolynomial.coeff d P, hfa, dvd_mul_right f _, fun c hc => ?_⟩
  generalize ha : MvPolynomial.coeff d P = a at hfa c hc
  have H : EquivariantCoordinates c κ N ρ := by
    unfold EquivariantCoordinates
    refine ⟨hρ, fun D _ _ σ g g₀ hu => hequiv D σ g g₀ ?_, hc⟩
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hcφ : c = (localizeFurther (k := k) a).comp c₀ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [hc i, AlgHom.comp_apply]
    simp only [c₀, MvPolynomial.aeval_X, localizeFurther_coordinateValue]
  have hγ : ∀ (q : Ideal (MatrixCoordinateLocalization R r (f * a))) [q.IsPrime],
      twistedResidueMap (k := k) q (localizeFurther (k := k) a s₀) ≠ 0 := by
    intro q _ h0
    have h1 : twistedResidueMap (k := k) q (localizeFurther (k := k) a
        (s₀ * algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (m : MatrixPolynomialRing R r))) =
        twistedResidueMap (k := k) q (localizeFurther (k := k) a
          (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) P)) := by
      rw [hPm]
    simp only [map_mul] at h1
    rw [h0, zero_mul, localizeFurther_algebraMap, twistedResidueMap_algebraMap] at h1
    have h2 := IsFractionRing.injective (QuotientByPrime q) (FractionRing (QuotientByPrime q))
      (h1.symm.trans (map_zero _).symm)
    have h3 := congrArg (MvPolynomial.coeff d) h2
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, ha, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem, RingHom.comp_apply] at h3
    letI : Algebra (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * a)) := (localizeFurther (k := k) a).toRingHom.toAlgebra
    haveI := localizeFurther_isLocalization (k := k) (r := r) a hf hfa
    have hu : IsUnit (algebraMap (MatrixCoordinateLocalization R r f) (MatrixCoordinateLocalization R r (f * a))
        (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C a))) :=
      IsLocalization.Away.algebraMap_isUnit _
    change IsUnit (localizeFurther (k := k) a _) at hu
    rw [localizeFurther_algebraMap] at hu
    exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem q h3 hu)
  exact flat_kerLift_of_flat_localization (p := a) hf hfa H hcφ hfl hγ
    (Localization.Away (algebraMap (MatrixCoordinateLocalization R r f) (Localization.Away s₀)
      (algebraMap (MatrixPolynomialRing R r) (MatrixCoordinateLocalization R r f) (MvPolynomial.C a))))

end

end Desingularization.FunctorialResolution.GroupoidQuotient
