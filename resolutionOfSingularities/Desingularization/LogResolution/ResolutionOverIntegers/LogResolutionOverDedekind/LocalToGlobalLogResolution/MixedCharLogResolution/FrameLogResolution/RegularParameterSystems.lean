import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularParameterSystemExtension

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem fg_adjoin_of_finite (B : Subalgebra k K) (T : Set K) (hT : T.Finite) : (Algebra.adjoin B T).FG := by
  classical
  have hfg := Subalgebra.fg_adjoin_finset (R := B) (A := K) hT.toFinset
  rwa [Set.Finite.coe_toFinset] at hfg

theorem mem_adjoin_iff_mem_adjoin_union (B : Subalgebra k K) (T : Set K) (z : K) :
    z ∈ Algebra.adjoin B T ↔ z ∈ Algebra.adjoin k ((B : Set K) ∪ T) := by
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw => exact Algebra.subset_adjoin (Or.inr hw)
    | algebraMap b => exact Algebra.subset_adjoin (Or.inl b.2)
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem w hw =>
      rcases hw with hw | hw
      · exact (Algebra.adjoin B T).algebraMap_mem (⟨w, hw⟩ : B)
      · exact Algebra.subset_adjoin hw
    | algebraMap c =>
      exact (Algebra.adjoin B T).algebraMap_mem (⟨_, B.algebraMap_mem c⟩ : B)
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

theorem isNoetherianRing_adjoin (B : Subalgebra k K) [IsNoetherianRing B] (T : Set K) (hT : T.Finite) :
    IsNoetherianRing (Algebra.adjoin B T) := by
  have : Algebra.FiniteType B (Algebra.adjoin B T) :=
    (Subalgebra.fg_iff_finiteType _).mp (fg_adjoin_of_finite B T hT)
  exact Algebra.FiniteType.isNoetherianRing B _

theorem isNoetherianRing_adjoin_union (B : Subalgebra k K) [IsNoetherianRing B] (T : Set K) (hT : T.Finite) :
    IsNoetherianRing (Algebra.adjoin k ((B : Set K) ∪ T)) := by
  have := isNoetherianRing_adjoin B T hT
  let e : Algebra.adjoin B T ≃+* Algebra.adjoin k ((B : Set K) ∪ T) :=
    { toFun := fun z => ⟨z.1, (mem_adjoin_iff_mem_adjoin_union B T z.1).1 z.2⟩
      invFun := fun z => ⟨z.1, (mem_adjoin_iff_mem_adjoin_union B T z.1).2 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  exact isNoetherianRing_of_ringEquiv _ e

theorem isNoetherianRing_adjoinFractions (B : Subalgebra k K) [IsNoetherianRing B] (S : Set K) (hS : S.Finite) (g : K) :
    IsNoetherianRing (adjoinFractions B S g) :=
  isNoetherianRing_adjoin_union B _ (hS.image _)

end

section

theorem isRegularParameterSystem_of_range_eq {A : Type*} [CommRing A] [IsLocalRing A] {n m : ℕ} {x : Fin n → A} {y : Fin m → A}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n x) (hr : Set.range x = Set.range y) (hnm : n = m) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A m y := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨hr ▸ h1, hnm ▸ h2⟩

theorem isRegularParameterSystem_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    {n : ℕ} {x : Fin n → A} (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A n x) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem B n (fun i => e (x i)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hrng : Set.range (fun i => e (x i)) = (e : A →+* B) '' Set.range x := by
      rw [← Set.range_comp]; rfl
    rw [hrng, ← Ideal.map_span, h1]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · rw [h2, ringKrullDim_eq_of_ringEquiv e]

theorem range_append {α : Type*} {n m : ℕ} (a : Fin n → α) (b : Fin m → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, (Fin.append_left a b j).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd m j, Fin.append_left a b j⟩
    · exact ⟨Fin.natAdd n j, Fin.append_right a b j⟩

theorem isRegularParameterSystem_append_of_cons {A : Type*} [CommRing A] [IsLocalRing A] {a n : ℕ} (u : A) (p : Fin a → A) (t : Fin n → A)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (a + n + 1) (Fin.cons u (Fin.append p t))) :
    Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (a + 1 + n) (Fin.append (Fin.append p (fun _ : Fin 1 => u)) t) := by
  refine isRegularParameterSystem_of_range_eq h ?_ (by omega)
  rw [Fin.range_cons, range_append, range_append, range_append, Set.range_const]
  ext z
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
  tauto

end

theorem exists_isUnit_eq_mul_of_span_singleton_eq {A : Type*} [CommRing A] [IsLocalRing A] {a b : A}
    (h : Ideal.span {a} = Ideal.span {b}) : ∃ v : A, IsUnit v ∧ a = v * b := by
  have ha : a ∈ Ideal.span {b} := h ▸ Ideal.mem_span_singleton_self a
  have hb : b ∈ Ideal.span {a} := h ▸ Ideal.mem_span_singleton_self b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb
  by_cases hcu : IsUnit c
  · exact ⟨c, hcu, hc.symm⟩
  · have hu : IsUnit (1 - c * d) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left hcu)
    have h0 : a * (1 - c * d) = 0 := by
      have hcd : a = c * d * a := by rw [mul_assoc, hd, hc]
      linear_combination hcd
    have ha0 : a = 0 := (hu.mul_left_eq_zero).mp h0
    refine ⟨1, isUnit_one, ?_⟩
    rw [← hd, ha0]
    ring

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_isUnit_blowupStalkImage_eq_add_of_span_eq {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (I : Ideal R₁) (P : Ideal R') [P.IsPrime]
    (Q : Ideal (R₁ ⧸ I)) [Q.IsPrime] (hQ : Q.comap (Ideal.Quotient.mk I) = P.comap (Subalgebra.inclusion h))
    (gg : R₁) (uu : R') (c : ℕ) (hI : ∀ z ∈ I, ∃ κ : R₁, (z : K) = (gg : K) ^ c * (uu : K) * κ)
    (p q : R₁) (hpq : Ideal.span {quotientStalkImage I Q p} = Ideal.span {quotientStalkImage I Q q}) :
    ∃ ε a : Localization.AtPrime P, IsUnit ε ∧
      blowupStalkImage h P p = ε * blowupStalkImage h P q + blowupStalkImage h P gg ^ c * algebraMap R' (Localization.AtPrime P) uu * a := by
  obtain ⟨v, hv, hpv⟩ := exists_isUnit_eq_mul_of_span_singleton_eq hpq
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl v
  have hx : x ∈ Q.primeCompl := (IsLocalization.AtPrime.isUnit_mk'_iff _ Q x s).mp hv
  have hE : algebraMap (R₁ ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I p * s) =
      algebraMap (R₁ ⧸ I) (Localization.AtPrime Q) (x * Ideal.Quotient.mk I q) := by
    rw [map_mul, map_mul]
    have e1 : algebraMap (R₁ ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I p) = quotientStalkImage I Q p := rfl
    have e2 : algebraMap (R₁ ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I q) = quotientStalkImage I Q q := rfl
    rw [e1, e2, hpv, mul_right_comm, IsLocalization.mk'_spec]
  obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hE
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (s : R₁ ⧸ I)
  obtain ⟨x', hx'⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective (t : R₁ ⧸ I)
  have hmem : t' * (p * s' - x' * q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_mul, map_mul, hs', hx', ht', mul_sub, ht,
      sub_self]
  obtain ⟨κ, hκ⟩ := hI _ hmem
  have hunit : ∀ z : R₁, Ideal.Quotient.mk I z ∈ Q.primeCompl → IsUnit (blowupStalkImage h P z) := by
    intro z hz
    refine (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr ?_
    intro hzP
    apply hz
    have hz' : z ∈ P.comap (Subalgebra.inclusion h) := hzP
    rw [← hQ] at hz'
    exact hz'
  obtain ⟨cu, hcu⟩ := hunit t' (ht' ▸ t.2)
  obtain ⟨su, hsu⟩ := hunit s' (hs' ▸ s.2)
  refine ⟨blowupStalkImage h P x' * ↑su⁻¹, blowupStalkImage h P κ * ↑cu⁻¹ * ↑su⁻¹, (hunit x' (hx' ▸ hx)).mul su⁻¹.isUnit, ?_⟩
  have hR' : Subalgebra.inclusion h t' * (Subalgebra.inclusion h p * Subalgebra.inclusion h s' -
      Subalgebra.inclusion h x' * Subalgebra.inclusion h q) =
      Subalgebra.inclusion h gg ^ c * uu * Subalgebra.inclusion h κ := by
    apply Subtype.ext
    simpa using hκ
  have hA := congrArg (algebraMap R' (Localization.AtPrime P)) hR'
  simp only [map_mul, map_sub, map_pow] at hA
  change blowupStalkImage h P t' * (blowupStalkImage h P p * blowupStalkImage h P s' - blowupStalkImage h P x' * blowupStalkImage h P q) =
    blowupStalkImage h P gg ^ c * algebraMap R' (Localization.AtPrime P) uu * blowupStalkImage h P κ at hA
  rw [← hcu, ← hsu] at hA
  have hc1 : (cu : Localization.AtPrime P) * ↑cu⁻¹ = 1 := cu.mul_inv
  have hs1 : (su : Localization.AtPrime P) * ↑su⁻¹ = 1 := su.mul_inv
  linear_combination ((↑cu⁻¹ : Localization.AtPrime P) * ↑su⁻¹) * hA +
    ((↑su⁻¹ : Localization.AtPrime P) * blowupStalkImage h P x' * blowupStalkImage h P q - ↑su⁻¹ * ↑su * blowupStalkImage h P p) * hc1 -
    blowupStalkImage h P p * hs1

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularParameterSystemExtension
