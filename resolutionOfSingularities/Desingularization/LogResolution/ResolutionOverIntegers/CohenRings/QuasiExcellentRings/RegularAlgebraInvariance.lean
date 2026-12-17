import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalizationQuasiExcellenceProperties
open TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints

theorem isNoetherianRing_and_isRegularLocalRing_iff_isRegularRing (T : Type u) [CommRing T] :
    (IsNoetherianRing T ∧ ∀ (Q : Ideal T) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) ↔
      IsRegularRing T :=
  ⟨fun h => @IsRegularRing.mk _ _ h.1 (fun Q _ => h.2 Q),
   fun h => ⟨inferInstance, fun Q _ => IsRegularRing.isRegularLocalRing_localization Q⟩⟩

theorem isRegularAlgebra_of_algEquiv {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] (f : B ≃ₐ[A] B') (h : IsRegularAlgebra A B) : IsRegularAlgebra A B' := by
  obtain ⟨hfl, hfib⟩ := h
  refine ⟨Module.Flat.of_linearEquiv f.symm.toLinearEquiv, ?_⟩
  intro P _ K _ _ _ _ hK
  have h1 := (isNoetherianRing_and_isRegularLocalRing_iff_isRegularRing _).mp (hfib P K hK)
  have e : B ⊗[A] K ≃+* B' ⊗[A] K :=
    (Algebra.TensorProduct.congr f (AlgEquiv.refl : K ≃ₐ[A] K)).toRingEquiv
  exact (isNoetherianRing_and_isRegularLocalRing_iff_isRegularRing _).mpr (IsRegularRing.of_ringEquiv e)

theorem intermediateField_fg_top_of_range_eq {F F' K : Type u} [Field F] [Field F'] [Field K] [Algebra F K]
    [Algebra F' K] (hr : Set.range (algebraMap F K) = Set.range (algebraMap F' K))
    (h : (⊤ : IntermediateField F' K).FG) : (⊤ : IntermediateField F K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  have h1 : (IntermediateField.adjoin F (S : Set K)).toSubfield =
      (IntermediateField.adjoin F' (S : Set K)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield, hr]
  rw [hS] at h1
  refine eq_top_iff.mpr fun x _ => ?_
  have : x ∈ (IntermediateField.adjoin F (S : Set K)).toSubfield := by
    rw [h1]; exact IntermediateField.mem_top (F := F') (E := K) (x := x)
  exact this

theorem nonempty_tensorProduct_ringEquiv_of_baseEquiv {A A' B K : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing K]
    [Algebra A' B] [Algebra A' K] [Algebra A B] [Algebra A K] (e : A ≃+* A')
    (hB : algebraMap A B = (algebraMap A' B).comp e.toRingHom)
    (hK : algebraMap A K = (algebraMap A' K).comp e.toRingHom) :
    Nonempty (B ⊗[A] K ≃+* B ⊗[A'] K) := by
  letI : Algebra A A' := e.toRingHom.toAlgebra
  letI : Algebra A' A := e.symm.toRingHom.toAlgebra
  haveI : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq (fun x => by rw [hB]; rfl)
  haveI : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq (fun x => by rw [hK]; rfl)
  haveI : IsScalarTower A' A B := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [hB]
    show algebraMap A' B x = algebraMap A' B (e (e.symm x))
    rw [e.apply_symm_apply])
  haveI : IsScalarTower A' A K := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [hK]
    show algebraMap A' K x = algebraMap A' K (e (e.symm x))
    rw [e.apply_symm_apply])
  haveI : SMulCommClass A' A B := ⟨fun a' a b => by simp only [Algebra.smul_def]; ring⟩
  haveI : SMulCommClass A A' B := ⟨fun a a' b => by simp only [Algebra.smul_def]; ring⟩
  haveI : TensorProduct.CompatibleSMul A A' B K :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective B K e.surjective
  haveI : TensorProduct.CompatibleSMul A' A B K :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective B K e.symm.surjective
  let L := TensorProduct.equivOfCompatibleSMul A' A A' B K
  refine ⟨{ L.toEquiv with map_add' := L.map_add, map_mul' := fun x y => ?_ }⟩
  show L (x * y) = L x * L y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul b k =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul b' k' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      show (b * b') ⊗ₜ[A'] (k * k') = (b ⊗ₜ[A'] k) * (b' ⊗ₜ[A'] k')
      rw [Algebra.TensorProduct.tmul_mul_tmul]

theorem isRegularAlgebra_of_ringEquiv_base {A A' B : Type u} [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A B] [Algebra A' B] (e : A ≃+* A')
    (hB : algebraMap A B = (algebraMap A' B).comp e.toRingHom) (h : IsRegularAlgebra A B) :
    IsRegularAlgebra A' B := by
  obtain ⟨hfl, hfib⟩ := h
  constructor
  · have h1 : (algebraMap A B).Flat := RingHom.flat_algebraMap_iff.mpr hfl
    have h2 : algebraMap A' B = (algebraMap A B).comp e.symm.toRingHom := by
      rw [hB]; ext x; simp
    have h3 : (algebraMap A' B).Flat := by
      rw [h2]; exact (RingHom.Flat.of_bijective e.symm.bijective).comp h1
    exact RingHom.flat_algebraMap_iff.mp h3
  · intro P' _ K _ _ _ _ hK
    let P : Ideal A := P'.comap e
    let φ : P.ResidueField ≃+* P'.ResidueField := Ideal.residueFieldRingEquiv P P' e rfl
    have hφ : ∀ a : A, φ (algebraMap A P.ResidueField a) = algebraMap A' P'.ResidueField (e a) := by
      intro a
      rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime P) P.ResidueField,
        IsScalarTower.algebraMap_apply A' (Localization.AtPrime P') P'.ResidueField]
      show IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ _) = IsLocalRing.residue _ _
      rw [IsLocalRing.ResidueField.map_residue]
      congr 1
      exact Localization.localRingHom_to_map P P' e.toRingHom rfl a
    letI iAK : Algebra A K := ((algebraMap A' K).comp e.toRingHom).toAlgebra
    letI iPK : Algebra P.ResidueField K := ((algebraMap P'.ResidueField K).comp φ.toRingHom).toAlgebra
    haveI : IsScalarTower A P.ResidueField K := IsScalarTower.of_algebraMap_eq (fun a => by
      show algebraMap A' K (e a) = algebraMap P'.ResidueField K (φ (algebraMap A P.ResidueField a))
      rw [hφ a, ← IsScalarTower.algebraMap_apply])
    have hr : Set.range (algebraMap P.ResidueField K) = Set.range (algebraMap P'.ResidueField K) := by
      show Set.range ((algebraMap P'.ResidueField K).comp φ.toRingHom) = _
      rw [RingHom.coe_comp]
      exact φ.surjective.range_comp _
    have h1 := (isNoetherianRing_and_isRegularLocalRing_iff_isRegularRing _).mp (hfib P K (intermediateField_fg_top_of_range_eq hr hK))
    obtain ⟨e2⟩ := nonempty_tensorProduct_ringEquiv_of_baseEquiv (B := B) (K := K) e hB rfl
    exact (isNoetherianRing_and_isRegularLocalRing_iff_isRegularRing _).mpr (IsRegularRing.of_ringEquiv e2)

theorem isRegularAlgebra_of_ringEquiv {A A' B B' : Type u} [CommRing A] [CommRing A'] [CommRing B]
    [CommRing B'] [Algebra A B] [Algebra A' B'] (e : A ≃+* A') (f : B ≃+* B')
    (hc : ∀ a, f (algebraMap A B a) = algebraMap A' B' (e a)) (h : IsRegularAlgebra A B) :
    IsRegularAlgebra A' B' := by
  letI : Algebra A B' := ((algebraMap A' B').comp e.toRingHom).toAlgebra
  let fA : B ≃ₐ[A] B' := { f with commutes' := hc }
  exact isRegularAlgebra_of_ringEquiv_base e rfl (isRegularAlgebra_of_algEquiv fA h)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints
