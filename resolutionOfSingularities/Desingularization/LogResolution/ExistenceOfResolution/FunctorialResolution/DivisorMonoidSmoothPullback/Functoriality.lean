import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.Functoriality
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap (m : Associates A) : Associates B := Associates.mk (φ (Quot.out m))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk (a : A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ (Associates.mk a) = Associates.mk (φ a) :=
  Associates.mk_eq_mk_iff_associated.2 ((Associates.mk_quot_out a).map φ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.mk_mem_divisorMonoid_iff {R : Type u} [CommRing R] (F a : R) : Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid F ↔ ∃ n : ℕ, a ∣ F ^ n := by
  show (∃ n : ℕ, Associates.mk a ∣ Associates.mk F ^ n) ↔ _
  simp only [← Associates.mk_pow, Associates.mk_dvd_mk]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom (F : A) (F' : B) (u : B) (hU : IsUnit u) (hu : φ F = u * F') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid F →* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid F' where
  toFun m := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ m.1, by
    obtain ⟨a, ha⟩ := Associates.mk_surjective m.1
    have hm := m.2
    rw [← ha] at hm ⊢
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.mk_mem_divisorMonoid_iff]
    obtain ⟨n, hn⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.mk_mem_divisorMonoid_iff F a).1 hm
    refine ⟨n, ?_⟩
    have h1 : φ a ∣ φ (F ^ n) := map_dvd φ hn
    rw [map_pow, hu, mul_pow] at h1
    exact (IsUnit.dvd_mul_left (hU.pow n)).1 h1⟩
  map_one' := by
    apply Subtype.ext
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ 1 = 1
    rw [← Associates.mk_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk, map_one, Associates.mk_one]
  map_mul' m n := by
    apply Subtype.ext
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ (m.1 * n.1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ m.1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap φ n.1
    obtain ⟨a, ha⟩ := Associates.mk_surjective m.1
    obtain ⟨b, hb⟩ := Associates.mk_surjective n.1
    rw [← ha, ← hb, Associates.mk_mul_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk, map_mul, Associates.mk_mul_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_mk (F : A) (F' : B) (u : B) (hU : IsUnit u) (hu : φ F = u * F') (a : A)
    (h : Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid F) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom φ F F' u hU hu ⟨Associates.mk a, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryMonoid F') : Associates B) = Associates.mk (φ a) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk φ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_bijective (F : A) (F' : B) (u : B) (hU : IsUnit u) (hu : φ F = u * F')
    (hsurj : ∀ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid F', ∃ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid F, ∃ w : Bˣ, a = w * φ b)
    (hrefl : ∀ b b' : A, Associated (φ b) (φ b') → Associated b b') :
    Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom φ F F' u hU hu) := by
  constructor
  · rintro ⟨m, hm⟩ ⟨n, hn⟩ h
    obtain ⟨a, rfl⟩ := Associates.mk_surjective m
    obtain ⟨b, rfl⟩ := Associates.mk_surjective n
    have h' := congrArg Subtype.val h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_mk, Associates.mk_eq_mk_iff_associated] at h'
    exact Subtype.ext (Associates.mk_eq_mk_iff_associated.2 (hrefl a b h'))
  · rintro ⟨m, hm⟩
    obtain ⟨a, rfl⟩ := Associates.mk_surjective m
    obtain ⟨b, hb, w, hw⟩ := hsurj a ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.mk_mem_divisorMonoid_iff F' a).1 hm)
    refine ⟨⟨Associates.mk b, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.mk_mem_divisorMonoid_iff F b).2 hb⟩, Subtype.ext ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_mk, Associates.mk_eq_mk_iff_associated, hw]
    exact ⟨w, mul_comm _ _⟩

end

end

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.stalkMap_germ_eq_unit_mul {V V' : Scheme.{u}} (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V) (v : Γ(V', ⊤))
    (hvf : g.appTop f = v * f') (y : V') :
    (g.stalkMap y).hom (V.presheaf.germ ⊤ (g.base y) trivial f) =
      V'.presheaf.germ ⊤ y trivial v * V'.presheaf.germ ⊤ y trivial f' := by
  have h := g.germ_stalkMap_apply ⊤ y trivial f
  rw [← map_mul, ← hvf]
  exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p) {V V' : Scheme.{u}} [IsNoetherian V]
    [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V) (hsm : Smooth g)
    (hv : ∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f')
    (y : V') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f (g.base y) ≃* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V' f' y :=
  MulEquiv.ofBijective
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom (g.stalkMap y).hom _ _ _ (hv.choose_spec.1.map (V'.presheaf.germ ⊤ y trivial).hom)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.stalkMap_germ_eq_unit_mul f f' g _ hv.choose_spec.2 y))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidHom_bijective _ _ _ _ _ _ (hS V V' f f' g hsm hv hV hV' y).1 (hS V V' f f' g hsm hv hV hV' y).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv_mk (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p) {V V' : Scheme.{u}} [IsNoetherian V]
    [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V) (hsm : Smooth g)
    (hv : ∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f')
    (y : V') (a : V.presheaf.stalk (g.base y)) (h : Associates.mk a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f (g.base y)) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y ⟨Associates.mk a, h⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V' f' y) : Associates _) =
      Associates.mk ((g.stalkMap y).hom a) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.associatesMap_mk _ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidTypes_eq_of_smooth_surjective (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p) {V V' : Scheme.{u}} [IsNoetherian V]
    [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V) (hsm : Smooth g) (hsu : Surjective g)
    (hv : ∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f') (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V' f' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f := by
  funext M _
  apply propext
  constructor
  · rintro ⟨hM, y, ⟨e⟩⟩
    exact ⟨hM, g.base y, ⟨e.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y).symm⟩⟩
  · rintro ⟨hM, x, ⟨e⟩⟩
    obtain ⟨y, rfl⟩ := hsu.surj x
    exact ⟨hM, y, ⟨e.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y)⟩⟩

end

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.centerIdeal_eq_map_of_smooth (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids.{u} p) (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (hR : R.IsAdmissible)
    {V V' : Scheme.{u}} [IsNoetherian V] [IsNoetherian V'] (f : Γ(V, ⊤)) (f' : Γ(V', ⊤)) (g : V' ⟶ V)
    (hsm : Smooth g) (hsu : Surjective g) (hv : ∃ v : Γ(V', ⊤), IsUnit v ∧ g.appTop f = v * f')
    (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V f) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.IsToroidalPair p V' f') (y : V') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V' f' y = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f (g.base y)).map (g.stalkMap y).hom := by
  have htyp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidTypes_eq_of_smooth_surjective p hS f f' g hsm hsu hv hV hV'
  have hK : R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V' f' y) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y) '' R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f (g.base y)) :=
    hR.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) _ _ ((hT V f hV).1 _) ((hT V' f' hV').1 y)
      ⟨(hT V f hV).1 _, _, ⟨MulEquiv.refl _⟩⟩
      ⟨(hT V' f' hV').1 y, g.base y, ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y).symm⟩⟩ _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal
  rw [htyp, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro a' ⟨ha', hK'⟩
    rw [hK] at hK'
    obtain ⟨⟨m, hm⟩, hmK, hme⟩ := hK'
    obtain ⟨b, rfl⟩ := Associates.mk_surjective m
    have h1 := congrArg Subtype.val hme
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv_mk, Associates.mk_eq_mk_iff_associated] at h1
    obtain ⟨w, hw⟩ := h1
    rw [← hw]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨b, ⟨hm, hmK⟩, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨hb, hbK⟩, rfl⟩
    apply Ideal.subset_span
    have hmem : Associates.mk ((g.stalkMap y).hom b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V' f' y := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv_mk p hS f f' g hsm hv hV hV' y b hb]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv p hS f f' g hsm hv hV hV' y ⟨Associates.mk b, hb⟩).2
    refine ⟨hmem, ?_⟩
    rw [hK]
    exact ⟨_, hbK, Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.divisorMonoidEquiv_mk p hS f f' g hsm hv hV hV' y b hb)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.smooth_functoriality_of_components (p : ℕ) [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IdealSheafOfStalksProperties.{u}) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.StrictBoundaryPullback.{u} p)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricBoundaryMonoids.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSmoothFunctorial.{u} p := by
  intro R hR V V' _ _ f f' g hsm hsu hv hV hV'
  rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R V f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f) from rfl, (hG V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f) (hL R hR V f hV)).2.2 V' g]
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.idealSheafOfStalks V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V' f') = _
  congr 1
  funext y
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.centerIdeal_eq_map_of_smooth p hS hT R hR f f' g hsm hsu hv hV hV' y

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoidSmoothPullback.Functoriality
