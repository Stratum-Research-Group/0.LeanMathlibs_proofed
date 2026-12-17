import Foliation.Algebra.EssentiallyEtaleTransStatement

universe u

namespace Foliation.Algebra

open TensorProduct

section

lemma formallyEtale_of_essentiallyEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : EssentiallyEtale A B) : Algebra.FormallyEtale A B := by
  obtain ⟨E, _, _, _, q, _, ⟨e⟩⟩ := h
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale A (Localization.AtPrime q) :=
    Algebra.FormallyEtale.comp A E _
  exact Algebra.FormallyEtale.of_equiv e

lemma essentiallyEtale_of_isLocalization_formallyEtale {A T C : Type u} [CommRing A] [CommRing T] [CommRing C]
    [Algebra A T] [Algebra T C] [Algebra A C] [IsScalarTower A T C]
    [Algebra.FinitePresentation A T] (Q : Ideal T) [Q.IsPrime] [IsLocalization.AtPrime C Q]
    [Algebra.FormallyEtale A C] : EssentiallyEtale A C := by
  let eQ : Localization.AtPrime Q ≃ₐ[T] C := IsLocalization.algEquiv Q.primeCompl _ _
  have : Algebra.IsEtaleAt A Q := Algebra.FormallyEtale.of_equiv (eQ.restrictScalars A).symm
  obtain ⟨g, hgQ, hg⟩ := Algebra.exists_etale_of_isEtaleAt (R := A) Q
  have hdisj : Disjoint (Submonoid.powers g : Set T) Q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hgQ
  let Q' : Ideal (Localization.Away g) := Q.map (algebraMap T _)
  have hQ' : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ Q ‹_› hdisj
  have hcomap : Q'.comap (algebraMap T _) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) _ ‹_› hdisj
  have hloc : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    have := IsLocalization.isLocalization_atPrime_localization_atPrime
      (M := Submonoid.powers g) Q'
    convert this using 2
    exact hcomap.symm
  have : IsScalarTower A T (Localization.AtPrime Q') := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away g) (Localization.AtPrime Q'),
      IsScalarTower.algebraMap_apply A T (Localization.Away g),
      ← IsScalarTower.algebraMap_apply T (Localization.Away g) (Localization.AtPrime Q')]
  let e : Localization.AtPrime Q' ≃ₐ[T] C := IsLocalization.algEquiv Q.primeCompl _ _
  exact ⟨Localization.Away g, inferInstance, inferInstance, hg, Q', hQ', ⟨e.restrictScalars A⟩⟩

end

open Algebra in

theorem essentiallyEtaleTrans : EssentiallyEtaleTrans := by
  intro A B C _ _ _ _ _ _ _ hAB hBC
  have hfe : Algebra.FormallyEtale A C := by
    have := formallyEtale_of_essentiallyEtale hAB
    have := formallyEtale_of_essentiallyEtale hBC
    exact Algebra.FormallyEtale.comp A B C
  obtain ⟨E, _, _, hE, q, _, ⟨e1⟩⟩ := hAB
  obtain ⟨E', _, _, hE', q', _, ⟨e2⟩⟩ := hBC

  let : Algebra E B := ((e1 : Localization.AtPrime q →+* B).comp (algebraMap E _)).toAlgebra
  have : IsScalarTower A E B := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A B a = e1 (algebraMap E _ (algebraMap A E a))
    rw [← IsScalarTower.algebraMap_apply, e1.commutes]
  have : IsLocalization q.primeCompl B :=
    IsLocalization.isLocalization_of_algEquiv q.primeCompl
      (AlgEquiv.ofRingEquiv (f := e1.toRingEquiv) (fun _ => rfl))

  let P := Algebra.Presentation.ofFinitePresentation B E'
  obtain ⟨⟨s, hs⟩, hsF⟩ := IsLocalization.exist_integer_multiples_of_finset (R := E) q.primeCompl
    (P.finite_coeffs.toFinset)
  have hsu : IsUnit (algebraMap E B s) := IsLocalization.map_units B ⟨s, hs⟩
  let : Algebra (Localization.Away s) B := (IsLocalization.Away.lift s hsu).toAlgebra
  have : IsScalarTower E (Localization.Away s) B := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq s hsu x).symm
  let : Algebra (Localization.Away s) E' :=
    ((algebraMap B E').comp (algebraMap (Localization.Away s) B)).toAlgebra
  have : IsScalarTower (Localization.Away s) B E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : P.HasCoeffs (Localization.Away s) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨x, hx⟩ := hsF a (P.finite_coeffs.mem_toFinset.2 ha)
    refine ⟨algebraMap E _ x * IsLocalization.Away.invSelf s, ?_⟩
    have h1 : algebraMap (Localization.Away s) B (IsLocalization.Away.invSelf s) *
        algebraMap E B s = 1 := by
      rw [IsScalarTower.algebraMap_apply E (Localization.Away s) B, ← _root_.map_mul, mul_comm,
        IsLocalization.Away.mul_invSelf, _root_.map_one]
    rw [_root_.map_mul, ← IsScalarTower.algebraMap_apply, hx, _root_.Algebra.smul_def]
    change algebraMap E B s * a * _ = a
    rw [mul_comm (algebraMap E B s) a, mul_assoc, mul_comm (algebraMap E B s), h1, mul_one]

  let T := P.ModelOfHasCoeffs (Localization.Away s)
  have : Algebra.FinitePresentation E (Localization.Away s) :=
    IsLocalization.Away.finitePresentation s
  have : Algebra.FinitePresentation E T := Algebra.FinitePresentation.trans E (Localization.Away s) T
  have : Algebra.FinitePresentation A T := Algebra.FinitePresentation.trans A E T
  let eqv := P.tensorModelOfHasCoeffsEquiv (Localization.Away s)

  let M1 : Submonoid (Localization.Away s) := q.primeCompl.map (algebraMap E (Localization.Away s))
  have : IsLocalization M1 B :=
    IsLocalization.isLocalization_of_submonoid_le (R := E) (S := Localization.Away s) (T := B)
      (Submonoid.powers s) q.primeCompl (Submonoid.powers_le.2 hs)
  let : Algebra T (B ⊗[Localization.Away s] T) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid T M1) (B ⊗[Localization.Away s] T) :=
    inferInstance
  let : Algebra T E' :=
    (eqv.toRingEquiv.toRingHom.comp (algebraMap T (B ⊗[Localization.Away s] T))).toAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid T M1) E' :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofRingEquiv (f := eqv.toRingEquiv) (fun _ => rfl))

  let : Algebra E' C :=
    (e2.toRingEquiv.toRingHom.comp (algebraMap E' (Localization.AtPrime q'))).toAlgebra
  have : IsLocalization.AtPrime C q' := IsLocalization.isLocalization_of_algEquiv q'.primeCompl
    (AlgEquiv.ofRingEquiv (f := e2.toRingEquiv) (fun _ => rfl))
  let : Algebra T C := ((algebraMap E' C).comp (algebraMap T E')).toAlgebra
  have : IsScalarTower T E' C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.AtPrime C (q'.comap (algebraMap T E')) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (M := Algebra.algebraMapSubmonoid T M1) (S := E') (T := C) q'

  have hBE : ∀ y : B, algebraMap E' C (algebraMap B E' y) = algebraMap B C y := fun y => by
    change e2 (algebraMap E' (Localization.AtPrime q') (algebraMap B E' y)) = _
    rw [← IsScalarTower.algebraMap_apply, e2.commutes]
  have key : ∀ x : Localization.Away s, algebraMap T C (algebraMap (Localization.Away s) T x) =
      algebraMap B C (algebraMap (Localization.Away s) B x) := fun x => by
    have h2 : algebraMap T (B ⊗[Localization.Away s] T) (algebraMap (Localization.Away s) T x) =
        algebraMap B (B ⊗[Localization.Away s] T) (algebraMap (Localization.Away s) B x) := by
      rw [Algebra.TensorProduct.right_algebraMap_apply,
        ← IsScalarTower.algebraMap_apply (Localization.Away s) B (B ⊗[Localization.Away s] T),
        Algebra.TensorProduct.algebraMap_apply']
    change algebraMap E' C (eqv (algebraMap T (B ⊗[Localization.Away s] T)
      (algebraMap (Localization.Away s) T x))) = _
    rw [h2, eqv.commutes, hBE]
  have : IsScalarTower A (Localization.Away s) B := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A E (Localization.Away s),
      ← IsScalarTower.algebraMap_apply E (Localization.Away s) B,
      ← IsScalarTower.algebraMap_apply A E B]
  have : IsScalarTower A T C := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A (Localization.Away s) T, key,
      ← IsScalarTower.algebraMap_apply A (Localization.Away s) B,
      ← IsScalarTower.algebraMap_apply A B C]
  exact essentiallyEtale_of_isLocalization_formallyEtale (q'.comap (algebraMap T E'))

end Foliation.Algebra
