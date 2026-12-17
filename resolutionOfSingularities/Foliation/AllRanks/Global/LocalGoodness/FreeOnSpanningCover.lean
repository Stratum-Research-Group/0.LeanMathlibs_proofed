import Mathlib

namespace Foliation.AllRanks.Global.LocalGoodness

open Module PrimeSpectrum

theorem free_localizedModule_away_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (g : R)
    (Rₚ Mₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.Away g Rₚ]
    [AddCommGroup Mₚ] [Module R Mₚ] (f : M →ₗ[R] Mₚ) [IsLocalizedModule (Submonoid.powers g) f]
    [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] :
    Module.Free (Localization.Away g) (LocalizedModule (Submonoid.powers g) M) ↔ Module.Free Rₚ Mₚ := by
  let _ := RingHomInvPair.of_ringEquiv
    (IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Rₚ).toRingEquiv
  let _ := RingHomInvPair.symm ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Rₚ).toRingEquiv :
    Localization.Away g →+* Rₚ) ((IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Rₚ).toRingEquiv.symm :
    Rₚ →+* Localization.Away g)
  set e := (IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Rₚ).toRingEquiv
  apply Module.Free.iff_of_equiv (σ := e)
  refine { __ := IsLocalizedModule.iso (Submonoid.powers g) f, map_smul' := ?_ }
  intro r x
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) r
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)).1
  simp [e, ← map_smul, ← smul_assoc]

theorem finite_and_projective_of_free_of_span_eq_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (t : Set R)
    (ht : Ideal.span t = ⊤)
    {Mₚ : ∀ (_ : t), Type*} [∀ (g : t), AddCommGroup (Mₚ g)] [∀ (g : t), Module R (Mₚ g)]
    {Rₚ : ∀ (_ : t), Type*} [∀ (g : t), CommRing (Rₚ g)] [∀ (g : t), Algebra R (Rₚ g)]
    [∀ (g : t), IsLocalization.Away g.val (Rₚ g)]
    [∀ (g : t), Module (Rₚ g) (Mₚ g)] [∀ (g : t), IsScalarTower R (Rₚ g) (Mₚ g)]
    (ϕ : ∀ (g : t), M →ₗ[R] Mₚ g) [∀ (g : t), IsLocalizedModule (Submonoid.powers g.val) (ϕ g)]
    (hfree : ∀ g : t, Module.Free (Rₚ g) (Mₚ g)) (hfin : ∀ g : t, Module.Finite (Rₚ g) (Mₚ g)) :
    Module.Finite R M ∧ Module.Projective R M := by
  have hfp : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan' (Rₚ := Rₚ) t ht ϕ (fun g ↦ by
      have := hfree g; have := hfin g; exact Module.finitePresentation_of_projective (Rₚ g) (Mₚ g))
  refine ⟨inferInstance, ?_⟩
  rw [← freeLocus_eq_univ_iff]
  refine Set.eq_univ_of_forall fun p ↦ ?_
  have : ∃ g : t, g.val ∉ p.asIdeal := by
    by_contra hcon
    push_neg at hcon
    exact p.isPrime.ne_top (top_le_iff.1 (ht ▸ Ideal.span_le.2 fun x hx ↦ hcon ⟨x, hx⟩))
  obtain ⟨g, hgp⟩ := this
  have hF : Module.Free (Localization.Away g.val) (LocalizedModule (Submonoid.powers g.val) M) :=
    (Foliation.AllRanks.Global.LocalGoodness.free_localizedModule_away_iff g.val (Rₚ g) (Mₚ g) (ϕ g)).2 (hfree g)
  have hP : Module.Projective (Localization.Away g.val) (LocalizedModule.Away g.val M) := by
    have := hF; exact Module.Projective.of_free
  have hsub := (basicOpen_subset_freeLocus_iff (M := M) (f := g.val)).2 hP
  exact hsub hgp

end Foliation.AllRanks.Global.LocalGoodness
