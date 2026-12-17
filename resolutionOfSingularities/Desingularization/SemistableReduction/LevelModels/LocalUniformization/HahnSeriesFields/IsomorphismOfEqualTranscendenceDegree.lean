import Mathlib

open Algebra Cardinal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid

universe v

theorem nonempty_algEquiv_of_trdeg_eq {R : Type*} {L L' : Type v} [CommRing R] [IsDomain R] [Field L] [Field L']
    [Algebra R L] [Algebra R L'] [FaithfulSMul R L] [FaithfulSMul R L'] [IsAlgClosed L]
    [IsAlgClosed L'] (h : trdeg R L = trdeg R L') : Nonempty (L ≃ₐ[R] L') := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L'
  obtain ⟨e⟩ : Nonempty (s ≃ t) :=
    Cardinal.eq.mp (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, h])
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let e' : adjoin R (Set.range ((↑) : s → L)) ≃ₐ[R] adjoin R (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' e'.toRingEquiv) fun r => ?_⟩
  rw [IsScalarTower.algebraMap_apply R (adjoin R (Set.range ((↑) : s → L))) L,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem exists_algEquiv_comp_eq_of_injective {K : Type*} {R κ : Type v} [Field K] [CommRing R] [Field κ]
    [Algebra K R] [Algebra K κ] [IsAlgClosed κ] (hR : trdeg K R < ℵ₀) (f g : R →ₐ[K] κ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ τ : κ ≃ₐ[K] κ, ∀ r, τ (f r) = g r := by
  have : IsDomain R := hf.isDomain f.toRingHom
  have : FaithfulSMul K R := inferInstance
  have key : ∀ (φ : R →ₐ[K] κ), Function.Injective φ →
      trdeg K R + @trdeg R κ _ _ φ.toRingHom.toAlgebra = trdeg K κ := by
    intro φ hφ
    let := φ.toRingHom.toAlgebra
    have : IsScalarTower K R κ := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
    have : FaithfulSMul R κ := (faithfulSMul_iff_algebraMap_injective R κ).mpr hφ
    exact trdeg_add_eq K R
  have h : @trdeg R κ _ _ f.toRingHom.toAlgebra = @trdeg R κ _ _ g.toRingHom.toAlgebra := by
    have := (key f hf).trans (key g hg).symm
    rw [add_comm, add_comm (trdeg K R)] at this
    exact (Cardinal.add_right_inj_of_lt_aleph0 hR).mp this
  obtain ⟨e⟩ := @nonempty_algEquiv_of_trdeg_eq R κ κ _ _ _ _ f.toRingHom.toAlgebra g.toRingHom.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R κ _ _ f.toRingHom.toAlgebra).mpr hf)
    ((@faithfulSMul_iff_algebraMap_injective R κ _ _ g.toRingHom.toAlgebra).mpr hg) _ _ h
  let e' : κ ≃+* κ :=
    @AlgEquiv.toRingEquiv R κ κ _ _ _ f.toRingHom.toAlgebra g.toRingHom.toAlgebra e
  have he : ∀ r, e' (f r) = g r := fun r =>
    @AlgEquiv.commutes R κ κ _ _ _ f.toRingHom.toAlgebra g.toRingHom.toAlgebra e r
  refine ⟨AlgEquiv.ofRingEquiv (f := e') fun k => ?_, he⟩
  exact (congrArg e' (f.commutes k)).symm.trans ((he _).trans (g.commutes k))

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid
