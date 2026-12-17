import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegralBirationalExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegrallyClosedLocalizations
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.integrallyClosed_away_local {B S : Type u} [CommRing B] [CommRing S] [Algebra B S] (P : Ideal B) [P.IsPrime]
    [IsLocalization.AtPrime S P] [IsDomain S] [IsIntegrallyClosed S] (τ : B) (hτ : τ ∈ nonZeroDivisors B)
    (x : Localization.Away τ) (hx : IsIntegral B x) (c : B) (n : ℕ)
    (hxc : x * algebraMap B (Localization.Away τ) (τ ^ n) = algebraMap B (Localization.Away τ) c) :
    ∃ s ∉ P, s * c ∈ Ideal.span {τ ^ n} := by
  classical
  let K := FractionRing S
  let αK : S →+* K := algebraMap S K
  have hαK : Function.Injective αK := IsFractionRing.injective S K
  let αS : B →+* S := algebraMap B S
  have hτS : αS τ ≠ 0 := by
    intro h0
    obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl S τ).mp h0
    have : s = 0 := (mem_nonZeroDivisors_iff.mp hτ).1 s (by rw [mul_comm]; exact hs0)
    exact hs (this ▸ P.zero_mem)
  have hu : IsUnit ((αK.comp αS) τ) := by
    rw [RingHom.comp_apply]
    exact IsUnit.mk0 _ (fun h => hτS (hαK (by rw [h, map_zero])))
  let θ : Localization.Away τ →+* K := IsLocalization.Away.lift τ hu
  have hθ : θ.comp (algebraMap B (Localization.Away τ)) = αK.comp αS := IsLocalization.lift_comp _
  have hint : IsIntegral S (θ x) := by
    obtain ⟨p, hpm, hp⟩ := hx
    refine ⟨p.map αS, hpm.map αS, ?_⟩
    rw [Polynomial.eval₂_map]
    show Polynomial.eval₂ (αK.comp αS) (θ x) p = 0
    rw [← hθ, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have e1 : αK (y * αS (τ ^ n)) = αK (αS c) := by
    have := congrArg θ hxc
    rw [map_mul] at this
    have h2 : ∀ b, θ (algebraMap B (Localization.Away τ) b) = αK (αS b) := fun b =>
      congrArg (fun f => f b) hθ
    rw [h2, h2, ← hy] at this
    rw [map_mul]; exact this
  have e2 : y * αS (τ ^ n) = αS c := hαK e1
  obtain ⟨⟨b', s⟩, hys⟩ := IsLocalization.mk'_surjective P.primeCompl y
  simp only at hys
  have e3 : αS (b' * τ ^ n) = αS (s * c) := by
    have := IsLocalization.mk'_spec S b' s
    rw [map_mul, map_mul, ← e2, ← hys, ← this]
    ring
  obtain ⟨u, hu'⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).mp e3
  refine ⟨u * s, fun hmem => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hmem with h | h
    · exact u.2 h
    · exact s.2 h
  · rw [Ideal.mem_span_singleton']
    exact ⟨u * b', by linear_combination hu'⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.integrallyClosed_away_of_localizations {B : Type u} [CommRing B] (τ : B) (hτ : τ ∈ nonZeroDivisors B)
    (hS : ∀ (P : Ideal B) [P.IsPrime], ∃ (S : Type u) (_ : CommRing S) (_ : Algebra B S)
      (_ : IsLocalization.AtPrime S P), IsDomain S ∧ IsIntegrallyClosed S)
    (x : Localization.Away τ) (hx : IsIntegral B x) : x ∈ (algebraMap B (Localization.Away τ)).range := by
  classical
  obtain ⟨⟨c, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers τ) x
  have hxc : IsLocalization.mk' (Localization.Away τ) c (⟨τ ^ n, n, rfl⟩ : Submonoid.powers τ) *
      algebraMap B (Localization.Away τ) (τ ^ n) = algebraMap B (Localization.Away τ) c :=
    IsLocalization.mk'_spec _ _ _
  let J : Ideal B :=
    { carrier := {s | s * c ∈ Ideal.span {τ ^ n}}
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, add_mul] at *; exact add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun r s hs => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *; exact Ideal.mul_mem_left _ r hs }
  have hJ : J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hne
    obtain ⟨S, _, _, _, hd, hi⟩ := hS M
    obtain ⟨s, hs, hsc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.integrallyClosed_away_local (S := S) M τ hτ _ hx c n hxc
    exact hs (hJM hsc)
  have h1 : (1 : B) ∈ J := hJ ▸ Submodule.mem_top
  have h1' : (1 : B) * c ∈ Ideal.span {τ ^ n} := h1
  rw [one_mul] at h1'
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp h1'
  refine ⟨b, ?_⟩
  have hu : IsUnit (algebraMap B (Localization.Away τ) (τ ^ n)) :=
    IsLocalization.map_units _ (⟨τ ^ n, n, rfl⟩ : Submonoid.powers τ)
  apply hu.mul_right_cancel
  rw [hxc, ← map_mul, ← hb]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.IntegrallyClosedLocalizations
