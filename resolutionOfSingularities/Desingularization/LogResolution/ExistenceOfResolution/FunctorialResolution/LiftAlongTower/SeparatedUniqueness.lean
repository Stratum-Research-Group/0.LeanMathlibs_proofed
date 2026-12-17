import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.GenericPointMorphism
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.SeparatedUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_dominant (D : Type u) [CommRing D] [IsDomain D] : IsDominant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D) := by
  constructor
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro z
  obtain ⟨y0⟩ : Nonempty (Spec (CommRingCat.of (FractionRing D))) := inferInstance
  have hy : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).base y0).asIdeal = ⊥ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism, Spec.map_base]
    change Ideal.comap (algebraMap D (FractionRing D)) y0.asIdeal = ⊥
    have := y0.isPrime
    have h0 : y0.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [h0, ← RingHom.ker_eq_comap_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    exact (IsFractionRing.injective D (FractionRing D)) (by rw [ha, map_zero])
  have hle : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).base y0).asIdeal ≤ z.asIdeal := by rw [hy]; exact bot_le
  have hsp : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).base y0 ⤳ z := (PrimeSpectrum.le_iff_specializes _ _).1 hle
  exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self y0))
    (specializes_iff_mem_closure.1 hsp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_app_top_isUnit (D : Type u) [CommRing D] [IsDomain D] (z : Γ(Spec (CommRingCat.of D), ⊤)) (hz : z ≠ 0) :
    IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).appTop z) := by
  have e : (Scheme.ΓSpecIso (CommRingCat.of (FractionRing D))).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).appTop z) =
      algebraMap D (FractionRing D) ((Scheme.ΓSpecIso (CommRingCat.of D)).hom z) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]; rfl
  have h1 : (Scheme.ΓSpecIso (CommRingCat.of D)).hom z ≠ 0 := by
    intro h0
    apply hz
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of D)).inv.hom h0
    simpa using this
  have h2 : algebraMap D (FractionRing D) ((Scheme.ΓSpecIso (CommRingCat.of D)).hom z) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective D (FractionRing D))).2 h1
  have h3 : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing D))).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D).appTop z)) := by
    rw [e]; exact IsUnit.mk0 _ h2
  exact (isUnit_map_iff
    (Scheme.ΓSpecIso (CommRingCat.of (FractionRing D))).commRingCatIsoToRingEquiv _).1 h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.eq_of_comp_separated {X Y : Scheme.{u}} (s : X ⟶ Y) [IsSeparated s] (Ob : X.Opens) [IsOpenImmersion (Ob.ι ≫ s)]
    (t : Γ(Y, ⊤)) (hO : X.basicOpen (s.appTop t) ≤ Ob) {D : Type u} [CommRing D] [IsDomain D]
    (f g : Spec (CommRingCat.of D) ⟶ X) (h : f ≫ s = g ≫ s) (ht : (f ≫ s).appTop t ≠ 0) : f = g := by
  refine ext_of_isDominant_of_isSeparated s h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D) ?_
  have hr : ∀ F : Spec (CommRingCat.of (FractionRing D)) ⟶ X, F ≫ s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ f ≫ s →
      Set.range F.base ⊆ Set.range Ob.ι.base := by
    intro F hF
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply hO
    have h1 : F ⁻¹ᵁ X.basicOpen (s.appTop t) = ⊤ := by
      rw [Scheme.preimage_basicOpen_top]
      apply Scheme.basicOpen_of_isUnit
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hF, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism_app_top_isUnit D _ ht
    have : y ∈ F ⁻¹ᵁ X.basicOpen (s.appTop t) := by rw [h1]; trivial
    exact this
  have hf := hr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ f) (Category.assoc _ _ _)
  have hg := hr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.genericPointMorphism D ≫ g) (by rw [Category.assoc, h])
  have e1 := IsOpenImmersion.lift_fac Ob.ι _ hf
  have e2 := IsOpenImmersion.lift_fac Ob.ι _ hg
  have hl : IsOpenImmersion.lift Ob.ι _ hf = IsOpenImmersion.lift Ob.ι _ hg := by
    rw [← cancel_mono (Ob.ι ≫ s), ← Category.assoc, ← Category.assoc, e1, e2, Category.assoc,
      Category.assoc, h]
  rw [← e1, ← e2, hl]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.SeparatedUniqueness
