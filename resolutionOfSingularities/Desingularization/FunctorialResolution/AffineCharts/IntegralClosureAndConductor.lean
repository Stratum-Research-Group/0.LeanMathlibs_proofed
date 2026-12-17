import Mathlib
import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
import Desingularization.HironakaResolution.Blowup.AffineBlowup
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.AffineCharts

variable {A : Type u} [CommRing A]

abbrev spanIdeal {m : ℕ} (c : Fin m → A) : Ideal A := Ideal.span (Set.range c)

abbrev spanGen {m : ℕ} (c : Fin m → A) (i : Fin m) : ↥(spanIdeal c) := ⟨c i, Ideal.subset_span ⟨i, rfl⟩⟩

abbrev ChartRing {m : ℕ} (c : Fin m → A) (i : Fin m) : Type u :=
  HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (spanIdeal c)) (Desingularization.Blowup.reesGenerator (spanIdeal c) (spanGen c i))

abbrev chartSubalgebra {m : ℕ} (c : Fin m → A) (i : Fin m) : Subalgebra A (Localization.Away (c i)) :=
  Algebra.adjoin A (Set.range fun l => (algebraMap A (Localization.Away (c i)) (c l)) *
    (IsLocalization.Away.invSelf (c i) : Localization.Away (c i)))

theorem isFractionRing_of_isArtinianRing {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsArtinianRing S]
    (hinj : Function.Injective (algebraMap R S))
    (h : ∀ s : S, ∃ x y : R, y ∈ nonZeroDivisors R ∧ IsUnit (algebraMap R S y) ∧
      s * algebraMap R S y = algebraMap R S x) :
    IsFractionRing R S := by
  have hnzd : ∀ y : R, y ∈ nonZeroDivisors R → ∀ w : S, algebraMap R S y * w = 0 → w = 0 := by
    intro y hy w hw
    obtain ⟨x', y', -, hu', hw'⟩ := h w
    have h0 : algebraMap R S (y * x') = 0 := by
      rw [map_mul, ← hw', ← mul_assoc, hw, zero_mul]
    have hx' : x' = 0 := (mem_nonZeroDivisors_iff.mp hy).1 x' (hinj (by rw [h0, map_zero]))
    rw [hx', map_zero] at hw'
    exact hu'.mul_left_eq_zero.mp hw'
  have hunit : ∀ y : R, y ∈ nonZeroDivisors R → IsUnit (algebraMap R S y) := fun y hy =>
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      ⟨hnzd y hy, fun w hw => hnzd y hy w (by rw [mul_comm]; exact hw)⟩
  refine (isLocalization_iff (M := nonZeroDivisors R) (S := S)).mpr
    ⟨fun y => hunit y y.2, fun z => ?_, fun {x y} hxy => ⟨1, by rw [hinj hxy]⟩⟩
  obtain ⟨x, y, hy, -, hz⟩ := h z
  exact ⟨(x, ⟨y, hy⟩), hz⟩

theorem isFractionRing_chartSubalgebra (h1 : Desingularization.FunctorialResolution.Ingredients.TotalFractionRingArtinianReduced.{u}) [IsReduced A] [IsNoetherianRing A] {m : ℕ}
    (c : Fin m → A) (i : Fin m) :
    IsFractionRing (chartSubalgebra c i) (FractionRing (Localization.Away (c i))) := by
  have : IsArtinianRing (FractionRing (Localization.Away (c i))) := (h1 (Localization.Away (c i))).1
  have hinjL : Function.Injective (algebraMap (Localization.Away (c i)) (FractionRing (Localization.Away (c i)))) :=
    IsFractionRing.injective _ _
  have hcoe : ∀ r : chartSubalgebra c i, algebraMap (chartSubalgebra c i) (FractionRing (Localization.Away (c i))) r =
      algebraMap (Localization.Away (c i)) (FractionRing (Localization.Away (c i))) (r : Localization.Away (c i)) :=
    fun r => rfl
  have hcoeA : ∀ a : A, ((algebraMap A (chartSubalgebra c i) a : chartSubalgebra c i) : Localization.Away (c i)) =
      algebraMap A (Localization.Away (c i)) a := fun a => rfl
  have hu : ∀ j : ℕ, IsUnit (algebraMap A (Localization.Away (c i)) (c i ^ j)) := fun j =>
    IsLocalization.map_units (Localization.Away (c i)) (⟨c i ^ j, j, rfl⟩ : Submonoid.powers (c i))
  apply isFractionRing_of_isArtinianRing
  · intro x y hxy
    apply Subtype.ext
    apply hinjL
    rw [← hcoe, ← hcoe, hxy]
  · intro s
    obtain ⟨⟨p1, p2⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors (Localization.Away (c i))) s
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers (c i)) p1
    obtain ⟨⟨b, ⟨_, k, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (c i)) (p2 : Localization.Away (c i))
    simp only at hs ha hb
    have hL : algebraMap A (Localization.Away (c i)) (b * c i ^ n) = (p2 : Localization.Away (c i)) *
        (algebraMap A (Localization.Away (c i)) (c i ^ k) * algebraMap A (Localization.Away (c i)) (c i ^ n)) := by
      rw [map_mul, ← hb, mul_assoc]
    have key : ∀ z : chartSubalgebra c i, algebraMap A (chartSubalgebra c i) (b * c i ^ n) * z = 0 → z = 0 := by
      intro z hz
      have h0 : ((algebraMap A (chartSubalgebra c i) (b * c i ^ n) * z : chartSubalgebra c i) : Localization.Away (c i)) = 0 := by
        rw [hz]; rfl
      rw [Subalgebra.coe_mul, hcoeA, hL, mul_assoc] at h0
      have h0' := (mem_nonZeroDivisors_iff.mp p2.2).1 _ h0
      rw [mul_assoc] at h0'
      have h0'' := ((hu k).mul_right_eq_zero).mp h0'
      have h0''' := ((hu n).mul_right_eq_zero).mp h0''
      exact Subtype.ext h0'''
    refine ⟨algebraMap A (chartSubalgebra c i) (a * c i ^ k), algebraMap A (chartSubalgebra c i) (b * c i ^ n),
      ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩, ?_, ?_⟩
    · rw [hcoe, hcoeA, hL, map_mul, map_mul]
      exact (IsLocalization.map_units _ p2).mul (((hu k).map _).mul ((hu n).map _))
    · rw [hcoe, hcoe, hcoeA, hcoeA, map_mul (algebraMap A _) b, map_mul (algebraMap A _) a, ← hb, ← ha]
      simp only [map_mul]
      linear_combination (algebraMap (Localization.Away (c i)) (FractionRing (Localization.Away (c i)))
        (algebraMap A (Localization.Away (c i)) (c i ^ k)) *
        algebraMap (Localization.Away (c i)) (FractionRing (Localization.Away (c i)))
        (algebraMap A (Localization.Away (c i)) (c i ^ n))) * hs

theorem exists_integralClosure_ringEquiv {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S'] [Algebra R S]
    [Algebra R' S'] [IsFractionRing R S] [IsFractionRing R' S'] (e : R ≃+* R') :
    ∃ E : integralClosure R S ≃+* integralClosure R' S',
      ∀ r : R, E (algebraMap R _ r) = algebraMap R' _ (e r) := by
  let F : S ≃+* S' := IsFractionRing.ringEquivOfRingEquiv e
  have hF : ∀ r, F (algebraMap R S r) = algebraMap R' S' (e r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e
  have hF' : ∀ r', F.symm (algebraMap R' S' r') = algebraMap R S (e.symm r') := by
    intro r'
    apply F.injective
    rw [RingEquiv.apply_symm_apply, hF, RingEquiv.apply_symm_apply]
  have hint : ∀ x : S, IsIntegral R x → IsIntegral R' (F x) := fun x hx =>
    IsIntegral.map_of_comp_eq e.toRingHom F.toRingHom (RingHom.ext fun r => (hF r).symm) hx
  have hint' : ∀ x : S', IsIntegral R' x → IsIntegral R (F.symm x) := fun x hx =>
    IsIntegral.map_of_comp_eq e.symm.toRingHom F.symm.toRingHom (RingHom.ext fun r => (hF' r).symm) hx
  refine ⟨{ toFun := fun x => ⟨F x, hint x x.2⟩
            invFun := fun y => ⟨F.symm y, hint' y y.2⟩
            left_inv := fun x => Subtype.ext (F.symm_apply_apply x)
            right_inv := fun y => Subtype.ext (F.apply_symm_apply y)
            map_mul' := fun x y => Subtype.ext (map_mul F (x : S) (y : S))
            map_add' := fun x y => Subtype.ext (map_add F (x : S) (y : S)) }, fun r => Subtype.ext ?_⟩
  exact hF r

def integralClosureAlgEquivFractionRing (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [IsFractionRing R S] :
    integralClosure R S ≃ₐ[R] integralClosure R (FractionRing R) :=
  (IsLocalization.algEquiv (nonZeroDivisors R) S (FractionRing R)).mapIntegralClosure

def IsLocallyNormal (S : Type u) [CommRing S] : Prop :=
  ∀ (p : Ideal S) [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)

theorem IsLocallyNormal.of_ringEquiv {S S' : Type u} [CommRing S] [CommRing S'] (e : S ≃+* S') (h : IsLocallyNormal S) :
    IsLocallyNormal S' := by
  intro p' hp'
  have : (p'.comap (e : S →+* S')).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨hd, hi⟩ := h (p'.comap (e : S →+* S'))
  have H : (p'.comap (e : S →+* S')).primeCompl.map e.toMonoidHom = p'.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      show e.symm y ∉ p'.comap (e : S →+* S')
      rw [Ideal.mem_comap]
      simpa using hy
  let E := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (p'.comap (e : S →+* S')))
    (Localization.AtPrime p') e H
  exact ⟨E.symm.injective.isDomain E.symm, IsIntegrallyClosed.of_equiv E⟩

theorem finite_integralClosure_of_ringEquiv (h2 : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u}) (k : Type u) [Field k] [PerfectField k] {R R' : Type u}
    [CommRing R] [IsReduced R] [Algebra k R] [Algebra.FiniteType k R] [CommRing R'] (e : R' ≃+* R) :
    Module.Finite R' (integralClosure R' (FractionRing R')) := by
  letI : Algebra k R' := (e.symm.toRingHom.comp (algebraMap k R)).toAlgebra
  have : IsReduced R' := isReduced_of_injective e e.injective
  let e' : R ≃ₐ[k] R' := { e.symm with commutes' := fun r => rfl }
  have : Algebra.FiniteType k R' := Algebra.FiniteType.equiv inferInstance e'
  exact h2 k R'

theorem isLocallyNormal_integralClosure_of_ringEquiv (h3 : Desingularization.FunctorialResolution.Ingredients.NormalizationIsNormal.{u}) {R R' : Type u} [CommRing R] [IsReduced R]
    [IsNoetherianRing R] [CommRing R'] (e : R' ≃+* R) :
    IsLocallyNormal (integralClosure R' (FractionRing R')) := by
  have : IsReduced R' := isReduced_of_injective e e.injective
  have : IsNoetherianRing R' := isNoetherianRing_of_ringEquiv R e.symm
  intro p hp
  exact h3 R' p

theorem exists_nonZeroDivisor_conductor [IsReduced A] [IsNoetherianRing A]
    (hfin : Module.Finite A (integralClosure A (FractionRing A))) (I : Ideal A)
    (hs : ∃ s ∈ I, s ∈ nonZeroDivisors A) :
    ∃ t ∈ I, t ∈ nonZeroDivisors A ∧ ∀ x ∈ integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) t * x := by
  classical
  obtain ⟨s0, hs0I, hs0⟩ := hs
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A (FractionRing A))
  have hsurj := fun g : integralClosure A (FractionRing A) =>
    IsLocalization.surj (nonZeroDivisors A) (g : FractionRing A)
  choose p hp using hsurj
  let d : A := ∏ g ∈ G, ((p g).2 : A)
  have hd : d ∈ nonZeroDivisors A := prod_mem fun g _ => (p g).2.2
  have key : ∀ y : integralClosure A (FractionRing A),
      ∃ a : A, algebraMap A (FractionRing A) a = algebraMap A (FractionRing A) d * (y : FractionRing A) := by
    intro y
    have hy : y ∈ Submodule.span A (G : Set (integralClosure A (FractionRing A))) := by
      rw [hG]; trivial
    induction hy using Submodule.span_induction with
    | mem g hg =>
      refine ⟨(∏ h ∈ G.erase g, ((p h).2 : A)) * (p g).1, ?_⟩
      have hdg : d = ((p g).2 : A) * ∏ h ∈ G.erase g, ((p h).2 : A) := (Finset.mul_prod_erase G _ hg).symm
      rw [hdg, map_mul, map_mul, ← hp g]
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨r * a, ?_⟩
      rw [map_mul, ha]
      simp only [Algebra.smul_def]
      rw [show ((algebraMap A (integralClosure A (FractionRing A)) r * x :
          integralClosure A (FractionRing A)) : FractionRing A) =
          algebraMap A (FractionRing A) r * (x : FractionRing A) from rfl]
      ring
  refine ⟨s0 * d, I.mul_mem_right d hs0I, mul_mem hs0 hd, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := key ⟨x, hx⟩
  refine ⟨s0 * a, ?_⟩
  rw [map_mul, ha, map_mul]
  ring

end Desingularization.FunctorialResolution.AffineCharts
