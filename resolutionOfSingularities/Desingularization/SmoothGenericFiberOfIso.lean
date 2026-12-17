import Desingularization.NormalizationInGenericFiber

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

theorem smoothGenericFibreOfIso : SmoothGenericFibreOfIso.{u} := by
  intro A _ _ _ Y V h ρ hiso hsm
  unfold HasSmoothGenericFibre at hsm ⊢
  set i := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) with hi
  set U := genericFibre h with hU
  have key : ∀ z : Spec (CommRingCat.of (FractionRing A)), i z ≠ IsLocalRing.closedPoint A := by
    intro z hz
    have hbot : (i z).asIdeal = ⊥ := by
      have : z.asIdeal.IsPrime := z.2
      change Ideal.comap (algebraMap A (FractionRing A)) z.asIdeal = ⊥
      rw [Ideal.eq_bot_of_prime z.asIdeal]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective A (FractionRing A))
    rw [hz] at hbot
    exact IsDiscreteValuationRing.not_a_field A hbot
  have hrange : Set.range (pullback.fst h i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    show h (pullback.fst h i p) ∈ ({IsLocalRing.closedPoint A}ᶜ : Set _)
    have hp : h (pullback.fst h i p) = i (pullback.snd h i p) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [hp]
    exact key _
  let g' := IsOpenImmersion.lift U.ι (pullback.fst h i) hrange
  have hg' : g' ≫ U.ι = pullback.fst h i := IsOpenImmersion.lift_fac _ _ _
  let m : pullback (ρ ≫ h) i ⟶ pullback h i :=
    pullback.lift (pullback.fst (ρ ≫ h) i ≫ ρ) (pullback.snd (ρ ≫ h) i)
      (by rw [Category.assoc, pullback.condition])
  have hm1 : m ≫ pullback.fst h i = pullback.fst (ρ ≫ h) i ≫ ρ := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd h i = pullback.snd (ρ ≫ h) i := pullback.lift_snd _ _ _
  have hs : IsPullback (pullback.fst (ρ ≫ h) i) (m ≫ pullback.snd h i) (ρ ≫ h) i := by
    rw [hm2]; exact IsPullback.of_hasPullback _ _
  have htop : IsPullback (pullback.fst (ρ ≫ h) i) m ρ (pullback.fst h i) :=
    IsPullback.of_bot hs hm1.symm (IsPullback.of_hasPullback h i)
  rw [← hg'] at htop
  have hleft := IsPullback.of_right' htop (isPullback_morphismRestrict ρ U).flip
  have hmiso : IsIso m :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := MorphismProperty.isomorphisms Scheme)
      hleft hiso
  rw [← hm2]
  infer_instance

end Desingularization.ResidueCharZero
