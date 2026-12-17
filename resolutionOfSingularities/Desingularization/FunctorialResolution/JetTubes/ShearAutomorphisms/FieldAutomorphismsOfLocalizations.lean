import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

open MvPolynomial Polynomial

noncomputable section

section

variable {k : Type u} [Field k] {P K : Type u} [CommRing P] [IsDomain P] [Algebra k P] [Field K] [Algebra k K]
  (j : P →ₐ[k] K) (hj : @IsFractionRing P _ K _ j.toRingHom.toAlgebra)

include hj

theorem isUnit_image_denominator (d : P) (hd : d ≠ 0) : IsUnit (j d) := by
  letI : Algebra P K := j.toRingHom.toAlgebra
  haveI : IsFractionRing P K := hj
  have hinj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  refine isUnit_iff_ne_zero.mpr fun h => hd (hinj ?_)
  show j d = algebraMap P K 0
  rw [h, map_zero]

def awayToField (d : P) (hd : d ≠ 0) : Localization.Away d →ₐ[k] K :=
  IsLocalization.Away.liftAlgHom (S := Localization.Away d) d (isUnit_image_denominator j hj d hd)

theorem awayToField_algebraMap (d : P) (hd : d ≠ 0) (p : P) :
    awayToField j hj d hd (algebraMap P (Localization.Away d) p) = j p := by
  simp [awayToField, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift, IsLocalization.lift_eq]

def fieldAutOfAwayAut (d : P) (hd : d ≠ 0) (e : Localization.Away d ≃ₐ[k] Localization.Away d) : K ≃ₐ[k] K :=
  letI : Algebra P K := j.toRingHom.toAlgebra
  haveI : IsFractionRing P K := hj
  letI : Algebra (Localization.Away d) K := (awayToField j hj d hd).toRingHom.toAlgebra
  haveI : IsScalarTower P (Localization.Away d) K :=
    IsScalarTower.of_algebraMap_eq (fun p => (awayToField_algebraMap j hj d hd p).symm)
  haveI : IsFractionRing (Localization.Away d) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers d) (Localization.Away d) K
  AlgEquiv.ofRingEquiv (f := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv) (fun c => by
    have h1 : algebraMap k K c = algebraMap (Localization.Away d) K (algebraMap k (Localization.Away d) c) :=
      ((awayToField j hj d hd).commutes c).symm
    rw [h1, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp)

theorem fieldAutOfAwayAut_awayToField (d : P) (hd : d ≠ 0) (e : Localization.Away d ≃ₐ[k] Localization.Away d)
    (a : Localization.Away d) :
    fieldAutOfAwayAut j hj d hd e (awayToField j hj d hd a) = awayToField j hj d hd (e a) := by
  letI : Algebra P K := j.toRingHom.toAlgebra
  haveI : IsFractionRing P K := hj
  letI : Algebra (Localization.Away d) K := (awayToField j hj d hd).toRingHom.toAlgebra
  haveI : IsScalarTower P (Localization.Away d) K :=
    IsScalarTower.of_algebraMap_eq (fun p => (awayToField_algebraMap j hj d hd p).symm)
  haveI : IsFractionRing (Localization.Away d) K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers d) (Localization.Away d) K
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) e.toRingEquiv a

theorem ringHom_ext_fractionField {B : Type*} [CommRing B] {f g : K →+* B} (h : ∀ p, f (j p) = g (j p)) : f = g := by
  letI : Algebra P K := j.toRingHom.toAlgebra
  haveI : IsFractionRing P K := hj
  exact IsLocalization.ringHom_ext (nonZeroDivisors P) (RingHom.ext fun p => h p)

end

theorem algHom_ext_away_mvPolynomial {k : Type u} [Field k] {σ : Type*} (d : MvPolynomial σ k) {B : Type*} [CommRing B] [Algebra k B]
    {f g : Localization.Away d →ₐ[k] B}
    (h : ∀ v, f (algebraMap (MvPolynomial σ k) (Localization.Away d) (X v)) =
      g (algebraMap (MvPolynomial σ k) (Localization.Away d) (X v))) : f = g := by
  have h1 : f.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away d)) =
      g.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away d)) :=
    MvPolynomial.algHom_ext fun v => by simpa using h v
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  exact RingHom.ext fun p => DFunLike.congr_fun h1 p

theorem isFractionRing_of_ringEquiv {P P' K : Type*} [CommRing P] [IsDomain P] [CommRing P'] [IsDomain P'] [Field K] [Algebra P K]
    [Algebra P' K] [IsFractionRing P' K] (e : P ≃+* P') (he : ∀ p, algebraMap P' K (e p) = algebraMap P K p) :
    IsFractionRing P K := by
  have hK : ∀ p, algebraMap P K p = algebraMap P' K (e p) := fun p => (he p).symm
  have hinj : Function.Injective (algebraMap P K) := by
    intro x y hxy
    rw [hK, hK] at hxy
    exact e.injective (IsFractionRing.injective P' K hxy)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.mpr fun h0 => nonZeroDivisors.ne_zero hy (hinj ?_)
    rw [h0, map_zero]
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors P') z
    have hb : e.symm (b : P') ∈ nonZeroDivisors P :=
      mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero b.2 (by simpa using congrArg e h0)
    refine ⟨⟨e.symm a, ⟨e.symm b, hb⟩⟩, ?_⟩
    simp only [hK, RingEquiv.apply_symm_apply]
    exact hab
  · intro x y hxy
    exact ⟨1, by rw [hinj hxy]⟩

theorem mem_integralClosure_map {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (I : Ideal A) {x : A}
    (hx : x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I) : f x ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet (I.map f) := by
  have hsub : ∀ p ∈ reesAlgebra I, Polynomial.map f p ∈ reesAlgebra (I.map f) := by
    intro p hp
    rw [mem_reesAlgebra_iff] at hp ⊢
    intro i
    rw [Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f (hp i)
  let φ : reesAlgebra I →+* reesAlgebra (I.map f) :=
    ((Polynomial.mapRingHom f).comp (reesAlgebra I).val.toRingHom).codRestrict (reesAlgebra (I.map f))
      (fun p => hsub p.1 p.2)
  have hx' : IsIntegral (reesAlgebra I) (Polynomial.monomial 1 x) := hx
  have h2 := IsIntegral.map_of_comp_eq φ (Polynomial.mapRingHom f) (by ext p : 1; rfl) hx'
  show IsIntegral (reesAlgebra (I.map f)) (Polynomial.monomial 1 (f x))
  simpa [Polynomial.map_monomial] using h2

theorem mem_integralClosure_map_equiv_iff {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (I : Ideal A) (y : B) :
    y ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet (I.map (e : A →+* B)) ↔ e.symm y ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I := by
  constructor
  · intro hy
    have h2 := mem_integralClosure_map (e.symm : B →+* A) _ hy
    rwa [Ideal.map_of_equiv] at h2
  · intro hy
    have h2 := mem_integralClosure_map (e : A →+* B) I hy
    simpa using h2

end

end Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms
