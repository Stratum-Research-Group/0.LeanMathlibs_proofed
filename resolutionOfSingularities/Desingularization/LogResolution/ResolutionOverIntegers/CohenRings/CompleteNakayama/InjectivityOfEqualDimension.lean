import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing

universe u

theorem krullDim_eq_quotient_span_singleton_add_one : KrullDimEqQuotientSpanSingletonAddOne.{u} := fun A _ _ _ _ x hx hxm => by
  have hr : x ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hx
  refine le_antisymm ?_ (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact Ideal.height_le_ringKrullDim_quotient_add_one hxm

theorem ringKrullDim_le_quotient_ker_of_isIntegral (A A' : Type u) [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.IsIntegral A A'] :
    ringKrullDim A' ≤ ringKrullDim (A ⧸ RingHom.ker (algebraMap A A')) := by
  rw [ringKrullDim_quotient]
  refine Order.krullDim_le_of_strictMono
    (fun Q : PrimeSpectrum A' => (⟨⟨Q.asIdeal.comap (algebraMap A A'), inferInstance⟩, ?_⟩ :
      PrimeSpectrum.zeroLocus (R := A) (RingHom.ker (algebraMap A A')))) ?_
  · intro a ha
    simp only [SetLike.mem_coe, RingHom.mem_ker] at ha
    show a ∈ Q.asIdeal.comap (algebraMap A A')
    simp [Ideal.mem_comap, ha, Q.asIdeal.zero_mem]
  · intro Q₁ Q₂ h
    show (Q₁.asIdeal.comap (algebraMap A A')) < Q₂.asIdeal.comap (algebraMap A A')
    exact Ideal.IsIntegral.comap_lt_comap (R := A) h

theorem injective_of_finite_eq_krullDim : InjectiveOfFiniteEqKrullDim.{u} := by
  intro A A' _ _ _ _ _ _ _ _ hdim
  rw [injective_iff_map_eq_zero]
  by_contra hne
  simp only [not_forall, exists_prop] at hne
  obtain ⟨r, hr0, hr⟩ := hne
  have h1 : ringKrullDim A' ≤ ringKrullDim (A ⧸ RingHom.ker (algebraMap A A')) :=
    ringKrullDim_le_quotient_ker_of_isIntegral A A'
  have hle : Ideal.span {r} ≤ RingHom.ker (algebraMap A A') := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]; exact hr0
  have h2 : ringKrullDim (A ⧸ RingHom.ker (algebraMap A A')) ≤ ringKrullDim (A ⧸ Ideal.span {r}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
  have hr' : r ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_ne_zero hr
  have h3 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr'
  have hA : ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span {r}) := hdim ▸ h1.trans h2
  have htop : ringKrullDim A ≠ ⊤ := ringKrullDim_ne_top
  have hbot : ringKrullDim A ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim A = n := by
    generalize ringKrullDim A = d at htop hbot
    induction d with
    | bot => exact absurd rfl hbot
    | coe e =>
      induction e with
      | top => exact absurd rfl htop
      | coe n => exact ⟨n, rfl⟩
  have h4 : ringKrullDim A + 1 ≤ ringKrullDim A := (add_le_add hA le_rfl).trans h3
  rw [hn] at h4
  have h5 : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by exact_mod_cast h4
  have h6 : n + 1 ≤ n := by exact_mod_cast h5
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
