import Mathlib

namespace Foliation.AllRanks.Global.FieldCriterion

open Module

theorem mem_freeLocus_of_ringEquiv {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] (e : R ≃+* R') (φ : M ≃+ M')
    (hφ : ∀ (r : R) (m : M), φ (r • m) = e r • φ m) (P : PrimeSpectrum R) (hP : P ∈ freeLocus R M) :
    PrimeSpectrum.comap (e.symm : R' →+* R) P ∈ freeLocus R' M' := by
  classical
  set Q := PrimeSpectrum.comap (e.symm : R' →+* R) P with hQdef
  let Rₚ := Localization.AtPrime P.asIdeal
  let Mₚ := LocalizedModule P.asIdeal.primeCompl M
  letI alg : Algebra R' Rₚ := ((algebraMap R Rₚ).comp e.symm.toRingHom).toAlgebra
  letI : Module R' Mₚ := Module.compHom Mₚ e.symm.toRingHom
  haveI : IsScalarTower R' Rₚ Mₚ := ⟨fun r' a m => by
    change (algebraMap R Rₚ (e.symm r') * a) • m = e.symm r' • (a • m)
    rw [mul_smul, algebraMap_smul]⟩
  have hmemQ : ∀ r' : R', r' ∈ Q.asIdeal.primeCompl ↔ e.symm r' ∉ P.asIdeal := fun r' => Iff.rfl
  have hsub : P.asIdeal.primeCompl.map e = Q.asIdeal.primeCompl := by
    ext r'
    rw [hmemQ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      simpa using hr
    · intro hr'
      exact ⟨e.symm r', hr', by simp⟩
  haveI : IsLocalization.AtPrime Rₚ Q.asIdeal := by
    have := IsLocalization.isLocalization_of_base_ringEquiv (S := Rₚ) P.asIdeal.primeCompl e
    show IsLocalization Q.asIdeal.primeCompl Rₚ
    rw [← hsub]
    exact this
  have hsymm : ∀ (r' : R') (m' : M'), φ.symm (r' • m') = e.symm r' • φ.symm m' := by
    intro r' m'
    apply φ.injective
    rw [hφ, RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let f : M' →ₗ[R'] Mₚ :=
    { toFun := fun m' => LocalizedModule.mkLinearMap P.asIdeal.primeCompl M (φ.symm m')
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r' m' => by
        rw [RingHom.id_apply, hsymm, map_smul]
        rfl }
  haveI : IsLocalizedModule Q.asIdeal.primeCompl f := by
    constructor
    · intro x
      have hx : e.symm (x : R') ∈ P.asIdeal.primeCompl := (hmemQ x).1 x.2
      have := (Module.End.isUnit_iff _).1
        (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap P.asIdeal.primeCompl M) ⟨e.symm x, hx⟩)
      refine (Module.End.isUnit_iff _).2 ?_
      first
        | exact this
        | (convert this using 2)
        | (convert this using 3)
    · intro y
      obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj P.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap P.asIdeal.primeCompl M) y
      refine ⟨⟨φ m, ⟨e s, (hmemQ _).2 (by rw [RingEquiv.symm_apply_apply]; exact s.2)⟩⟩, ?_⟩
      change e.symm (e (s : R)) • y = LocalizedModule.mkLinearMap P.asIdeal.primeCompl M (φ.symm (φ m))
      rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      exact hs
    · intro x₁ x₂ h
      obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
        (S := P.asIdeal.primeCompl) (f := LocalizedModule.mkLinearMap P.asIdeal.primeCompl M) h
      refine ⟨⟨e c, (hmemQ _).2 (by rw [RingEquiv.symm_apply_apply]; exact c.2)⟩, ?_⟩
      change e (c : R) • x₁ = e (c : R) • x₂
      have h1 := hφ c (φ.symm x₁)
      have h2 := hφ c (φ.symm x₂)
      rw [AddEquiv.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]
      exact congrArg φ hc
  exact (mem_freeLocus_of_isLocalization Q Rₚ Mₚ f).2 hP

open Pointwise in

theorem mem_freeLocus_of_under_eq {A B M G : Type*} [CommRing A] [CommRing B] [Algebra A B] [Group G] [_root_.Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G] [AddCommGroup M] [Module B M]
    (φ : G → M ≃+ M) (hφ : ∀ (g : G) (b : B) (m : M), φ g (b • m) = (g • b) • φ g m)
    (P₀ P : Ideal B) [hP₀ : P₀.IsPrime] [hP : P.IsPrime] (h : P₀.under A = P.under A)
    (h₀ : (⟨P₀, hP₀⟩ : PrimeSpectrum B) ∈ freeLocus B M) : (⟨P, hP⟩ : PrimeSpectrum B) ∈ freeLocus B M := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G P₀ P h
  have key := mem_freeLocus_of_ringEquiv (MulSemiringAction.toRingEquiv G B g) (φ g) (hφ g) _ h₀
  have hQ : PrimeSpectrum.comap ((MulSemiringAction.toRingEquiv G B g).symm : B →+* B) ⟨P₀, hP₀⟩ =
      ⟨P, hP⟩ := by
    ext1
    change P₀.comap ((MulSemiringAction.toRingEquiv G B g).symm : B →+* B) = P
    rw [hg, Ideal.pointwise_smul_eq_comap]
    rfl
  rwa [hQ] at key

end Foliation.AllRanks.Global.FieldCriterion
