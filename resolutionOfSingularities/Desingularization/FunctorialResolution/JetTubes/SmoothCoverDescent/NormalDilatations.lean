import Desingularization.FunctorialResolution.FormalTubes.Dilatation
import Desingularization.FunctorialResolution.SmoothOverNormal.NormalityOfSmoothAlgebras
import Desingularization.FunctorialResolution.NormalizationBaseChange.NormalizationUnderSmoothBaseChange
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent

open Desingularization.FunctorialResolution.FormalTubes

section

variable {P : Type u} [CommRing P] (t : P) (W : Ideal P) (n : ℕ)

private theorem isLocalization_away_of_mul_pow_mem {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
    (C : Subalgebra R L) (s : R) (hu : IsUnit (algebraMap R L s))
    (hs : ∀ z : L, ∃ k : ℕ, z * algebraMap R L s ^ k ∈ C) :
    IsLocalization.Away (algebraMap R C s) L := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    simpa using hu.pow k
  · intro z
    obtain ⟨k, hk⟩ := hs z
    exact ⟨⟨⟨_, hk⟩, ⟨_, k, rfl⟩⟩, by simp⟩
  · intro a b h
    exact ⟨1, by rw [Subtype.ext h]⟩

theorem dilatation_isLocalization :
    IsLocalization.Away (algebraMap P (dilatation t W n) t) (Localization.Away t) := by
  refine isLocalization_away_of_mul_pow_mem (dilatation t W n) t
    (IsLocalization.Away.algebraMap_isUnit t) ?_
  intro z
  obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers t) z
  refine ⟨k, ?_⟩
  have hz' : z * algebraMap P (Localization.Away t) t ^ k = algebraMap P _ y := by
    rw [← map_pow]; exact hz
  rw [hz']
  exact Subalgebra.algebraMap_mem _ y

noncomputable abbrev dilatationParameter (r : ℕ) : MvPolynomial (Fin r) (dilatation t W n) :=
  MvPolynomial.C (algebraMap P (dilatation t W n) t)

private theorem isNormalDomain_localization_away_mul {A : Type u} (B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsIntegrallyClosed B] (s b : A) [IsLocalization.Away s B]
    (hb : algebraMap A B b ≠ 0) :
    IsDomain (Localization.Away (b * s)) ∧ IsIntegrallyClosed (Localization.Away (b * s)) := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hb
  have : IsDomain (Localization.Away (algebraMap A B b)) := IsLocalization.isDomain_localization hle
  have : IsIntegrallyClosed (Localization.Away (algebraMap A B b)) :=
    isIntegrallyClosed_of_isLocalization _ (Submonoid.powers _) hle
  have : IsLocalization.Away (b * s) (Localization.Away (algebraMap A B b)) := by
    rw [mul_comm]
    exact IsLocalization.Away.mul' B _ s b
  let e := IsLocalization.algEquiv (Submonoid.powers (b * s)) (Localization.Away (b * s))
    (Localization.Away (algebraMap A B b))
  exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm.toRingEquiv⟩

theorem dilatation_localization_isNormalDomain [IsDomain P] [IsIntegrallyClosed P] (ht : t ≠ 0) (r : ℕ)
    (b : MvPolynomial (Fin r) (dilatation t W n)) (hb : b ≠ 0) :
    IsDomain (Localization.Away (b * dilatationParameter t W n r)) ∧
      IsIntegrallyClosed (Localization.Away (b * dilatationParameter t W n r)) := by
  have hP : Submonoid.powers t ≤ nonZeroDivisors P := powers_le_nonZeroDivisors_of_noZeroDivisors ht
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization hP
  have : IsIntegrallyClosed (Localization.Away t) :=
    isIntegrallyClosed_of_isLocalization (Localization.Away t) (Submonoid.powers t) hP
  have : IsIntegrallyClosed (MvPolynomial (Fin r) (Localization.Away t)) :=
    Desingularization.FunctorialResolution.SmoothOverNormal.isIntegrallyClosed_mvPolynomial_fin _ r
  have := dilatation_isLocalization t W n
  let : Algebra (MvPolynomial (Fin r) (dilatation t W n)) (MvPolynomial (Fin r) (Localization.Away t)) :=
    MvPolynomial.algebraMvPolynomial
  have hloc : IsLocalization
      (Submonoid.map (MvPolynomial.C : dilatation t W n →+* MvPolynomial (Fin r) (dilatation t W n))
        (Submonoid.powers (algebraMap P (dilatation t W n) t)))
      (MvPolynomial (Fin r) (Localization.Away t)) :=
    MvPolynomial.isLocalization _ _
  rw [Submonoid.map_powers] at hloc
  have : IsLocalization.Away (dilatationParameter t W n r)
      (MvPolynomial (Fin r) (Localization.Away t)) := hloc
  have ht' : algebraMap P (dilatation t W n) t ≠ 0 := by
    intro h
    have h2 : algebraMap P (Localization.Away t) t = 0 := by
      rw [IsScalarTower.algebraMap_apply P (dilatation t W n) (Localization.Away t), h, map_zero]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).ne_zero h2
  have hs0 : dilatationParameter t W n r ≠ 0 := by
    intro h
    exact ht' ((MvPolynomial.C_eq_zero (σ := Fin r)).mp h)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) (dilatation t W n))
      (MvPolynomial (Fin r) (Localization.Away t))) :=
    IsLocalization.injective (M := Submonoid.powers (dilatationParameter t W n r)) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have hb' : algebraMap (MvPolynomial (Fin r) (dilatation t W n))
      (MvPolynomial (Fin r) (Localization.Away t)) b ≠ 0 := by
    intro h
    exact hb (hinj (h.trans (map_zero _).symm))
  exact isNormalDomain_localization_away_mul (MvPolynomial (Fin r) (Localization.Away t)) _ b hb'

end

section

theorem integralClosure_isNormalDomain {C L : Type u} [CommRing C] [CommRing L] [Algebra C L] [IsDomain L]
    [IsIntegrallyClosed L] : IsDomain (integralClosure C L) ∧ IsIntegrallyClosed (integralClosure C L) := by
  refine ⟨inferInstance, ?_⟩
  refine Desingularization.FunctorialResolution.NormalizationBaseChange.isIntegrallyClosed_of_integralClosure_range
    (integralClosure C L).val Subtype.val_injective (fun x hx => ⟨⟨x, hx⟩, rfl⟩) (fun s => s.2) ?_
  intro s hs
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  have hs' := mem_nonZeroDivisors_iff_ne_zero.mp hs
  exact fun h => hs' (Subtype.ext h)

theorem localization_isNormalDomain {D : Type u} [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (p : Ideal D) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  exact ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors⟩

theorem integralClosure_finite (k : Type u) [Field k] [PerfectField k] {C L : Type u} [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.FiniteType k C] [CommRing L] [Algebra C L] (M : Submonoid C)
    (hM : M ≤ nonZeroDivisors C) [IsLocalization M L] : Module.Finite C (integralClosure C L) := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have := Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_isDomain k C
  let φ : L →+* FractionRing C :=
    IsLocalization.map (M := M) (T := nonZeroDivisors C) (FractionRing C) (RingHom.id C) (fun x hx => hM hx)
  have hφ : Function.Injective φ := by
    intro x y hxy
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    obtain ⟨⟨a', m'⟩, rfl⟩ := IsLocalization.mk'_surjective M y
    have e1 : ∀ (a : C) (m : M), φ (IsLocalization.mk' L a m) =
        IsLocalization.mk' (FractionRing C) a ⟨m, hM m.2⟩ := fun a m => IsLocalization.map_mk' _ a m
    dsimp only at hxy ⊢
    rw [e1, e1, IsLocalization.mk'_eq_iff_eq] at hxy
    rw [IsLocalization.mk'_eq_iff_eq]
    exact congrArg _ (IsFractionRing.injective C (FractionRing C) hxy)
  let φA : L →ₐ[C] FractionRing C :=
    { φ with commutes' := fun c => IsLocalization.map_eq _ c }
  let ψ : integralClosure C L →ₐ[C] integralClosure C (FractionRing C) :=
    (φA.comp (integralClosure C L).val).codRestrict (integralClosure C (FractionRing C))
      (fun y => IsIntegral.map φA y.2)
  refine Module.Finite.of_injective ψ.toLinearMap ?_
  intro y z h
  apply Subtype.ext
  apply hφ
  exact congrArg Subtype.val h

theorem integralClosure_finiteType (k : Type u) [Field k] [PerfectField k] {C L : Type u} [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.FiniteType k C] [CommRing L] [Algebra C L] [Algebra k L] [IsScalarTower k C L]
    (M : Submonoid C) (hM : M ≤ nonZeroDivisors C) [IsLocalization M L] :
    Algebra.FiniteType k (integralClosure C L) := by
  have := integralClosure_finite k M hM (L := L)
  exact Algebra.FiniteType.trans (S := C) inferInstance (Module.Finite.finiteType _)

end

section

theorem adjoin_mul_span_le {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] (F : Set R) (c : L) :
    Algebra.adjoin R {x | ∃ a ∈ Ideal.span F, x = algebraMap R L a * c} ≤
      Algebra.adjoin R ((fun a => algebraMap R L a * c) '' F) := by
  refine Algebra.adjoin_le ?_
  rintro x ⟨a, ha, rfl⟩
  induction ha using Submodule.span_induction with
  | mem f hf => exact Algebra.subset_adjoin ⟨f, hf, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) ha

theorem adjoin_fg_of_ideal {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] [IsNoetherianRing R] (g c : L)
    (I : Ideal R) : (Algebra.adjoin R ({g} ∪ {x | ∃ a ∈ I, x = algebraMap R L a * c})).FG := by
  classical
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian I : I.FG)
  have hI : I = Ideal.span (F : Set R) := hF.symm
  subst hI
  refine ⟨insert g (F.image fun a => algebraMap R L a * c), ?_⟩
  rw [Finset.coe_insert, Finset.coe_image]
  apply le_antisymm
  · apply Algebra.adjoin_mono
    rintro x (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Ideal.subset_span ha, rfl⟩
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact Algebra.adjoin_mono (Set.subset_insert _ _) (adjoin_mul_span_le (F : Set R) c (Algebra.subset_adjoin hx))

end

section

theorem isLocalization_of_subalgebra {R : Type u} [CommRing R] (b t : R) (C : Subalgebra R (Localization.Away (b * t)))
    (hg : algebraMap R (Localization.Away (b * t)) t * IsLocalization.Away.invSelf (b * t) ∈ C) :
    IsLocalization.Away (algebraMap R C t) (Localization.Away (b * t)) := by
  refine isLocalization_away_of_mul_pow_mem C t ?_ ?_
  · have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (b * t)) (b * t)
    rw [map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  · intro z
    obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (b * t)) z
    refine ⟨k, ?_⟩
    have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (b * t)) (b * t)
    have hz' : z * algebraMap R (Localization.Away (b * t)) (b * t) ^ k = algebraMap R _ y := by
      rw [← map_pow]; exact hz
    have key : z * algebraMap R (Localization.Away (b * t)) t ^ k =
        algebraMap R _ y * (algebraMap R (Localization.Away (b * t)) t *
          IsLocalization.Away.invSelf (b * t)) ^ k := by
      calc z * algebraMap R (Localization.Away (b * t)) t ^ k
          = z * algebraMap R (Localization.Away (b * t)) t ^ k *
              (algebraMap R (Localization.Away (b * t)) (b * t) * IsLocalization.Away.invSelf (b * t)) ^ k := by
            rw [h1, one_pow, mul_one]
        _ = (z * algebraMap R (Localization.Away (b * t)) (b * t) ^ k) *
              (algebraMap R (Localization.Away (b * t)) t * IsLocalization.Away.invSelf (b * t)) ^ k := by
            ring
        _ = _ := by rw [hz']
    rw [key]
    exact C.mul_mem (C.algebraMap_mem y) (C.pow_mem hg k)

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent
