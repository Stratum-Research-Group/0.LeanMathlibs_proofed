import Mathlib
import Desingularization.Statements
import Together.FFinite.Statement
import Together.FFinite.StatementB
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteness

open AlgebraicGeometry CategoryTheory

universe u

namespace Together.FFinite

noncomputable def bridgeSectionsMap {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (V : X.affineOpens) : R →+* Γ(X, V.1) :=
  (f.appLE ⊤ V.1 (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem bridgeSectionsMap_finiteType {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] (V : X.affineOpens) :
    (bridgeSectionsMap f V).FiniteType := by
  have h1 : (f.appLE ⊤ V.1 (by simp)).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_›
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V (by simp)
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem fFiniteNoetherianOfLocallyOfFiniteType : FFiniteNoetherianOfLocallyOfFiniteType.{u} := by
  intro R _ p _ _ hF X f _
  refine ⟨p, inferInstance, fun V hV => ?_⟩
  have : Nonempty V.1 := ⟨⟨hV.some, hV.some_mem⟩⟩
  have : CharP Γ(X, V.1) p :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.charP_of_ringHom
      (p := p) (bridgeSectionsMap f V)
  exact ⟨this,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_finiteType
      (p := p) (bridgeSectionsMap f V) (bridgeSectionsMap_finiteType f V) hF⟩

theorem fFiniteNoetherianOfSpec : FFiniteNoetherianOfSpec.{u} := by
  intro A _ p _ _ hF
  exact fFiniteNoetherianOfLocallyOfFiniteType A p hF _ (𝟙 (Spec (CommRingCat.of A)))

theorem bridge_awayMap_frobenius_finite {A : Type u} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (r : A) (B' : Type u) [CommRing B'] [Algebra A B'] [IsLocalization.Away r B'] [CharP B' p]
    (hB' : (frobenius B' p).Finite) : (Localization.awayMap (frobenius A p) r).Finite := by
  let B := Localization.Away r
  let C := Localization.Away (frobenius A p r)
  let e1 : B ≃ₐ[A] B' := IsLocalization.algEquiv (Submonoid.powers r) B B'
  have : CharP B p := charP_of_injective_ringHom (f := (e1.symm : B' →+* B)) e1.symm.injective p
  have hfB : (frobenius B p).Finite := by
    have heq : frobenius B p =
        ((e1.symm : B' →+* B).comp (frobenius B' p)).comp (e1 : B →+* B') := by
      ext y
      simp [frobenius_def]
    rw [heq]
    refine RingHom.Finite.comp (RingHom.Finite.comp ?_ hB') ?_
    · exact RingHom.Finite.of_surjective _ e1.symm.surjective
    · exact RingHom.Finite.of_surjective _ e1.surjective
  have hu : IsUnit (algebraMap A C r) := by
    have h1 : IsUnit (algebraMap A C (frobenius A p r)) :=
      IsLocalization.Away.algebraMap_isUnit (frobenius A p r)
    have h1' : IsUnit (algebraMap A C r ^ p) := by
      rw [← map_pow]
      exact h1
    exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).1 h1'
  let φ : B →+* C := IsLocalization.Away.lift r hu
  have hφ : φ.comp (algebraMap A B) = algebraMap A C := IsLocalization.Away.lift_comp r hu
  have hsplit : Localization.awayMap (frobenius A p) r = φ.comp (frobenius B p) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext a
    have h2 : (Localization.awayMap (frobenius A p) r) (algebraMap A B a) =
        algebraMap A C (frobenius A p a) := IsLocalization.map_eq (S := B) (Q := C) _ a
    have hφa : φ (algebraMap A B a) = algebraMap A C a := congrArg (fun g : A →+* C => g a) hφ
    show Localization.awayMap (frobenius A p) r (algebraMap A B a) =
      φ (frobenius B p (algebraMap A B a))
    rw [h2]
    show algebraMap A C (a ^ p) = φ (algebraMap A B a ^ p)
    rw [map_pow, map_pow, hφa]
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (frobenius A p r)) z
    obtain ⟨n, hn⟩ := s.2
    have hs : (s : A) ∈ Submonoid.powers r := ⟨p * n, by rw [← hn]; exact pow_mul r p n⟩
    obtain ⟨v, hv⟩ := IsLocalization.map_units B (⟨s, hs⟩ : Submonoid.powers r)
    refine ⟨algebraMap A B a * ↑v⁻¹, ?_⟩
    have hφs : φ (algebraMap A B s) = algebraMap A C s := congrArg (fun g : A →+* C => g s) hφ
    have hφa : φ (algebraMap A B a) = algebraMap A C a := congrArg (fun g : A →+* C => g a) hφ
    have hvs : φ ↑v⁻¹ * algebraMap A C s = 1 := by
      rw [← hφs, ← map_mul, show (algebraMap A B s) = ↑v from hv.symm, Units.inv_mul, map_one]
    calc φ (algebraMap A B a * ↑v⁻¹) = algebraMap A C a * φ ↑v⁻¹ := by rw [map_mul, hφa]
      _ = z * algebraMap A C s * φ ↑v⁻¹ := by rw [hz]
      _ = z * (φ ↑v⁻¹ * algebraMap A C s) := by ring
      _ = z := by rw [hvs, mul_one]
  rw [hsplit]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective φ hsurj) hfB

theorem fFiniteNoetherianOfAffineCover : FFiniteNoetherianOfAffineCover.{u} := by
  intro p _ X hcov
  refine ⟨p, inferInstance, fun V hV => ?_⟩
  have : Nonempty V.1 := ⟨⟨hV.some, hV.some_mem⟩⟩
  choose U hxU hU using hcov
  have h0 : ((p : ℕ) : Γ(X, V.1)) = 0 := by
    refine TopCat.Presheaf.section_ext X.sheaf V.1 _ _ fun x hx => ?_
    obtain ⟨hc, -⟩ := hU x
    change (X.presheaf.germ V.1 x hx).hom ((p : ℕ) : Γ(X, V.1)) = (X.presheaf.germ V.1 x hx).hom 0
    rw [map_natCast, map_zero, ← map_natCast (X.presheaf.germ (U x).1 x (hxU x)).hom p, CharP.cast_eq_zero, map_zero]
  have hcV : CharP Γ(X, V.1) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 h0
  refine ⟨hcV, ?_⟩
  have key : ∀ x : V.1, ∃ f : Γ(X, V.1), x.1 ∈ X.basicOpen f ∧
      ∃ g : Γ(X, (U x.1).1), X.basicOpen f = X.basicOpen g := by
    intro x
    obtain ⟨f, g, hfg, hx⟩ := exists_basicOpen_le_affine_inter V.2 (U x.1).2 x.1 ⟨x.2, hxU x.1⟩
    exact ⟨f, hx, g, hfg⟩
  choose f hxf g hfg using key
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [← IsAffineOpen.self_le_iSup_basicOpen_iff V.2]
    intro y hy
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨⟨f ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, hxf ⟨y, hy⟩⟩
  refine RingHom.finite_ofLocalizationSpan (frobenius Γ(X, V.1) p) (Set.range f) hspan ?_
  rintro ⟨_, x, rfl⟩
  let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen (f x)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (f x))).op).hom.toAlgebra
  have : IsLocalization.Away (f x) Γ(X, X.basicOpen (f x)) :=
    IsAffineOpen.isLocalization_of_eq_basicOpen V.2 (f x) (homOfLE (X.basicOpen_le (f x))) rfl
  have : Nonempty (X.basicOpen (f x)) := ⟨⟨x.1, hxf x⟩⟩
  have : CharP Γ(X, X.basicOpen (f x)) p :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.charP_of_ringHom
      (p := p) (algebraMap Γ(X, V.1) Γ(X, X.basicOpen (f x)))
  refine bridge_awayMap_frobenius_finite p (f x) Γ(X, X.basicOpen (f x)) ?_
  have hW : ∀ W : X.Opens, W = X.basicOpen (g x) → ∀ [CharP Γ(X, W) p],
      (frobenius Γ(X, W) p).Finite := by
    intro W hW _
    subst hW
    obtain ⟨hc, hFU⟩ := hU x.1
    let _ : Algebra Γ(X, (U x.1).1) Γ(X, X.basicOpen (g x)) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le (g x))).op).hom.toAlgebra
    have : IsLocalization.Away (g x) Γ(X, X.basicOpen (g x)) :=
      IsAffineOpen.isLocalization_of_eq_basicOpen (U x.1).2 (g x)
        (homOfLE (X.basicOpen_le (g x))) rfl
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_isLocalization
      (p := p) (Submonoid.powers (g x)) hFU
  exact hW _ (hfg x)

end Together.FFinite
