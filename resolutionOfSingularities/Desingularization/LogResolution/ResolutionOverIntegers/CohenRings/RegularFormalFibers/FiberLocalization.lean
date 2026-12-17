import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FormalFiberRegularityProperties
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

namespace FiberLocalization

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime]

theorem residueField_exists_mul_algebraMap_eq (x : P.ResidueField) :
    ∃ a t : A, t ∉ P ∧ x * algebraMap A P.ResidueField t = algebraMap A P.ResidueField a := by
  obtain ⟨⟨y, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ P)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ P)
  refine ⟨a, t, ?_, ?_⟩
  · intro htP
    have h0 : (s : A ⧸ P) = 0 := by rw [← ht]; exact Ideal.Quotient.eq_zero_iff_mem.2 htP
    exact (mem_nonZeroDivisors_iff_ne_zero.1 s.2) h0
  · rw [IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField,
      IsScalarTower.algebraMap_apply A (A ⧸ P) P.ResidueField a, Ideal.Quotient.algebraMap_eq, ht]
    exact h

theorem isUnit_algebraMap_of_not_mem {t : A} (ht : t ∉ P) :
    IsUnit (algebraMap A (B ⊗[A] P.ResidueField) t) := by
  have h1 : algebraMap A (B ⊗[A] P.ResidueField) t =
      Algebra.TensorProduct.includeRight (algebraMap A P.ResidueField t) :=
    ((Algebra.TensorProduct.includeRight : P.ResidueField →ₐ[A] B ⊗[A] P.ResidueField).commutes t).symm
  rw [h1]
  refine IsUnit.map _ (isUnit_iff_ne_zero.2 ?_)
  rwa [Ne, Ideal.algebraMap_residueField_eq_zero]

theorem algebraMap_eq_zero_of_mem {p : A} (hp : p ∈ P) :
    algebraMap A (B ⊗[A] P.ResidueField) p = 0 := by
  have h1 : algebraMap A (B ⊗[A] P.ResidueField) p =
      Algebra.TensorProduct.includeRight (algebraMap A P.ResidueField p) :=
    ((Algebra.TensorProduct.includeRight : P.ResidueField →ₐ[A] B ⊗[A] P.ResidueField).commutes p).symm
  rw [h1, Ideal.algebraMap_residueField_eq_zero.2 hp, map_zero]

theorem exists_mul_algebraMap_eq_algebraMap (f : B ⊗[A] P.ResidueField) :
    ∃ (b : B) (t : A), t ∉ P ∧
      f * algebraMap A (B ⊗[A] P.ResidueField) t = algebraMap B (B ⊗[A] P.ResidueField) b := by
  have h1 : (1 : A) ∉ P := fun h => ‹P.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2 h)
  induction f using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, h1, by simp⟩
  | tmul b x =>
    obtain ⟨a, t, ht, h⟩ := residueField_exists_mul_algebraMap_eq P x
    refine ⟨a • b, t, ht, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul, mul_one, h,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
    simp
  | add f g hf hg =>
    obtain ⟨b1, t1, ht1, h1⟩ := hf
    obtain ⟨b2, t2, ht2, h2⟩ := hg
    refine ⟨b1 * algebraMap A B t2 + b2 * algebraMap A B t1, t1 * t2,
      ‹P.IsPrime›.mul_notMem ht1 ht2, ?_⟩
    simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply A B (B ⊗[A] P.ResidueField), ← h1, ← h2]
    ring

end FiberLocalization

namespace FiberLocalization

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime]

theorem comap_comap_algebraMap_eq (Q : Ideal (B ⊗[A] P.ResidueField)) [Q.IsPrime] :
    (Q.comap (algebraMap B (B ⊗[A] P.ResidueField))).comap (algebraMap A B) = P := by
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
  ext t
  simp only [Ideal.mem_comap]
  constructor
  · intro h
    by_contra ht
    exact ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_algebraMap_of_not_mem P ht))
  · intro h
    rw [algebraMap_eq_zero_of_mem P h]
    exact Q.zero_mem

noncomputable def tensorResidueFieldToLocalizationQuotient (Q' : Ideal B) [Q'.IsPrime] (hQ' : Q'.comap (algebraMap A B) = P) :
    B ⊗[A] P.ResidueField →ₐ[A] Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)) :=
  Algebra.TensorProduct.lift ((Ideal.Quotient.mkₐ A _).comp (IsScalarTower.toAlgHom A B _))
    (Ideal.ResidueField.liftₐ P (Algebra.ofId A _)
      (fun p hp => by
        rw [RingHom.mem_ker]
        change algebraMap A _ p = 0
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime Q') _, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem, IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q')]
        exact Ideal.mem_map_of_mem _ hp)
      (fun t ht => by
        change IsUnit (algebraMap A _ t)
        rw [IsScalarTower.algebraMap_apply A (Localization.AtPrime Q') _,
          IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q')]
        refine IsUnit.map _ (IsLocalization.map_units (Localization.AtPrime Q')
          (⟨algebraMap A B t, ?_⟩ : Q'.primeCompl))
        intro h
        apply ht
        rw [← hQ']
        exact h))
    (fun _ _ => Commute.all _ _)

theorem tensorResidueFieldToLocalizationQuotient_algebraMap (Q' : Ideal B) [Q'.IsPrime] (hQ' : Q'.comap (algebraMap A B) = P) (b : B) :
    tensorResidueFieldToLocalizationQuotient P Q' hQ' (algebraMap B (B ⊗[A] P.ResidueField) b) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime Q') b) := by
  simp [tensorResidueFieldToLocalizationQuotient, Algebra.TensorProduct.algebraMap_apply]

end FiberLocalization

theorem regularFiberOfRegularLocalizationQuotients : RegularFiberOfRegularLocalizationQuotients.{u} := by
  intro A B _ _ _ P _ h Q _
  let Q' := Q.comap (algebraMap B (B ⊗[A] P.ResidueField))
  have hQ' : Q'.comap (algebraMap A B) = P := FiberLocalization.comap_comap_algebraMap_eq P Q
  have hreg := h Q' hQ'
  let φ := FiberLocalization.tensorResidueFieldToLocalizationQuotient P Q' hQ'
  letI : Algebra (B ⊗[A] P.ResidueField) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := φ.toRingHom.toAlgebra
  have hker : ∀ z ∈ P.map (algebraMap A B), algebraMap B (B ⊗[A] P.ResidueField) z = 0 := by
    intro z hz
    have hle : P.map (algebraMap A B) ≤ RingHom.ker (algebraMap B (B ⊗[A] P.ResidueField)) :=
      Ideal.map_le_iff_le_comap.2 (fun p hp => by
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
        exact FiberLocalization.algebraMap_eq_zero_of_mem P hp)
    exact RingHom.mem_ker.1 (hle hz)
  have : IsLocalization Q.primeCompl (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      obtain ⟨b, t, ht, hb⟩ := FiberLocalization.exists_mul_algebraMap_eq_algebraMap P f
      have hunit := FiberLocalization.isUnit_algebraMap_of_not_mem (B := B) P ht
      have hbQ : b ∉ Q' := by
        intro hbQ
        have h1 : algebraMap A (B ⊗[A] P.ResidueField) t ∉ Q := fun h' =>
          ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ h' hunit)
        exact ‹Q.IsPrime›.mul_notMem hf h1 (hb ▸ hbQ)
      have hu : IsUnit (φ (algebraMap B (B ⊗[A] P.ResidueField) b)) := by
        rw [FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap]
        exact IsUnit.map _ (IsLocalization.map_units (Localization.AtPrime Q') (⟨b, hbQ⟩ : Q'.primeCompl))
      rw [← hb, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨b, s⟩, hw⟩ := IsLocalization.surj Q'.primeCompl w
      refine ⟨⟨algebraMap B _ b, ⟨algebraMap B _ (s : B), s.2⟩⟩, ?_⟩
      change Ideal.Quotient.mk _ w * φ (algebraMap B _ (s : B)) = φ (algebraMap B _ b)
      rw [FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, ← map_mul]
      exact congrArg _ hw
    · intro x y hxy
      have h0 : φ (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 hxy
      obtain ⟨b, t, ht, hb⟩ := FiberLocalization.exists_mul_algebraMap_eq_algebraMap P (x - y)
      have hb0 : Ideal.Quotient.mk (P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))
          (algebraMap B (Localization.AtPrime Q') b) = 0 := by
        rw [← FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap P Q' hQ', ← hb, map_mul, h0, zero_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_map,
        IsLocalization.mem_map_algebraMap_iff Q'.primeCompl] at hb0
      obtain ⟨⟨⟨x0, hx0⟩, s⟩, hs⟩ := hb0
      rw [← map_mul] at hs
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q'.primeCompl) hs
      have hu : (c : B) * s ∉ Q' := Q'.primeCompl.mul_mem c.2 s.2
      have hub : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s * b) = 0 := by
        apply hker
        have : (c : B) * s * b = c * x0 := by rw [← hc]; ring
        rw [this]
        exact Ideal.mul_mem_left _ _ hx0
      refine ⟨⟨algebraMap B _ ((c : B) * s), hu⟩, ?_⟩
      have key : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) = 0 := by
        have h2 : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) *
            algebraMap A (B ⊗[A] P.ResidueField) t = 0 := by
          rw [mul_assoc, hb, ← map_mul, hub]
        exact (IsUnit.mul_left_eq_zero (FiberLocalization.isUnit_algebraMap_of_not_mem P ht)).1 h2
      rw [mul_sub, sub_eq_zero] at key
      exact key
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))).symm.toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
