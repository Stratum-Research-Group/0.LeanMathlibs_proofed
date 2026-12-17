import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BoundedCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def invariantRadiusSet (A : FormalFlow L) : Set ℝ≥0 := {t | t ≤ 1 ∧ A.IsContractiveOnDisc t}

theorem isContractiveOnDisc_of_le (A : FormalFlow L) {s t : ℝ≥0} (h : A.IsContractiveOnDisc t) (hst : s ≤ t) : A.IsContractiveOnDisc s := by
  intro f e
  calc ‖A.coeff e f‖₊ * s ^ e ≤ ‖A.coeff e f‖₊ * t ^ e := by gcongr
    _ ≤ _ := h f e

theorem isContractiveOnDisc_zero (A : FormalFlow L) : A.IsContractiveOnDisc 0 := by
  intro f e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, mul_one]
    simp [FormalFlow.coeff, seriesCoeff, A.τ0]
  · simp [zero_pow he.ne']

theorem zero_mem_invariantRadiusSet (A : FormalFlow L) : (0 : ℝ≥0) ∈ invariantRadiusSet A := ⟨zero_le, isContractiveOnDisc_zero A⟩

theorem invariantRadiusSet_nonempty (A : FormalFlow L) : (invariantRadiusSet A).Nonempty := ⟨0, zero_mem_invariantRadiusSet A⟩

theorem bddAbove_invariantRadiusSet (A : FormalFlow L) : BddAbove (invariantRadiusSet A) := ⟨1, fun _ h => h.1⟩

theorem isContractiveOnDisc_sSup_invariantRadiusSet (A : FormalFlow L) : A.IsContractiveOnDisc (sSup (invariantRadiusSet A)) := by
  intro f e
  have hmono : Monotone (fun x : ℝ≥0 => ‖A.coeff e f‖₊ * x ^ e) := by
    intro a b hab
    dsimp only
    gcongr
  have hc : ContinuousAt (fun x : ℝ≥0 => ‖A.coeff e f‖₊ * x ^ e) (sSup (invariantRadiusSet A)) :=
    (continuous_const.mul (continuous_pow e)).continuousAt
  rw [hmono.map_csSup_of_continuousAt hc (invariantRadiusSet_nonempty A) (bddAbove_invariantRadiusSet A)]
  apply csSup_le ((invariantRadiusSet_nonempty A).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact ht.2 f e

theorem radius_le_sSup_invariantRadiusSet (A : FormalFlow L) : A.radius ≤ sSup (invariantRadiusSet A) := min_le_right _ _

theorem radius_le_radiusBound (A : FormalFlow L) : A.radius ≤ A.cap := min_le_left _ _

theorem isContractiveOnDisc_radius (A : FormalFlow L) : A.IsContractiveOnDisc A.radius := isContractiveOnDisc_of_le A (isContractiveOnDisc_sSup_invariantRadiusSet A) (radius_le_sSup_invariantRadiusSet A)

theorem radius_le_of_not_isContractiveOnDisc (A : FormalFlow L) {t : ℝ≥0} (h : ¬ A.IsContractiveOnDisc t) : A.radius ≤ t := by
  refine (radius_le_sSup_invariantRadiusSet A).trans (csSup_le (invariantRadiusSet_nonempty A) fun s hs => ?_)
  by_contra hlt
  exact h (isContractiveOnDisc_of_le A hs.2 ((not_le.mp hlt).le))

noncomputable def coeffInField (A : FormalFlow L) (e : ℕ) (f : L) : L := PowerSeries.coeff e (A.τ f)

theorem coe_coeffInField (A : FormalFlow L) (e : ℕ) (f : L) : ((coeffInField A e f : L) : Ω) = A.coeff e f := rfl

theorem nnnorm_coeff_mul_pow_le_of_isTransportAlong {A : FormalFlow L} {L' : IntermediateField k Ω} {Q : L →ₐ[k] Ω} {hQ : Q.fieldRange = L'}
    {A' : FormalFlow L'} (hT : A.IsTransportAlong Q hQ A') (f : L) (e : ℕ)
    (hf : ‖Q f‖ = ‖(f : Ω)‖) (hc : ‖Q (coeffInField A e f)‖ = ‖A.coeff e f‖) {t : ℝ≥0} (h : A'.IsContractiveOnDisc t) :
    ‖A.coeff e f‖₊ * t ^ e ≤ ‖(f : Ω)‖₊ := by
  have hm : Q f ∈ L' := hQ ▸ (AlgHom.mem_fieldRange.mpr ⟨f, rfl⟩)
  have h1 := h ⟨Q f, hm⟩ e
  have h2 : A'.coeff e ⟨Q f, hm⟩ = Q (coeffInField A e f) := hT.2 f ⟨Q f, hm⟩ e rfl
  rw [h2] at h1
  have e1 : ‖Q (coeffInField A e f)‖₊ = ‖A.coeff e f‖₊ := NNReal.eq (by simpa using hc)
  have e2 : ‖((⟨Q f, hm⟩ : L') : Ω)‖₊ = ‖(f : Ω)‖₊ := NNReal.eq (by simpa using hf)
  rwa [e1, e2] at h1

theorem exists_finset_radius_lt_mul_of_isTransportAlong (A : FormalFlow L) (hth : 0 < A.radius) (g : ℝ≥0) (hg : 1 < g) :
    ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
      A.IsTransportAlong Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g := by
  classical
  have hlt : A.radius < A.radius * g := lt_mul_of_one_lt_right hth hg
  by_cases hcap : A.radius = A.cap
  · refine ⟨∅, fun Q L' hQ A' hT _ => ?_⟩
    calc A'.radius ≤ A'.cap := radius_le_radiusBound A'
      _ = A.radius := by rw [hT.1, hcap]
      _ < A.radius * g := hlt
  · have hths : A.radius = sSup (invariantRadiusSet A) := by
      unfold FormalFlow.radius at hcap ⊢
      rcases min_choice A.cap (sSup (invariantRadiusSet A)) with h | h
      · exact absurd h hcap
      · exact h
    have h1 : A.radius < 1 := lt_of_le_of_lt (radius_le_radiusBound A) A.cap_lt
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min h1 hlt)
    have hnf : ¬ A.IsContractiveOnDisc t := by
      intro hf
      have : t ≤ sSup (invariantRadiusSet A) :=
        le_csSup (bddAbove_invariantRadiusSet A) ⟨(ht2.trans_le (min_le_left _ _)).le, hf⟩
      exact absurd (hths ▸ this) (not_le.mpr ht1)
    simp only [FormalFlow.IsContractiveOnDisc, not_forall, not_le] at hnf
    obtain ⟨f, e, hfe⟩ := hnf
    refine ⟨{f, coeffInField A e f}, fun Q L' hQ A' hT hS => ?_⟩
    have hf := hS f (by simp)
    have hc := hS (coeffInField A e f) (by simp)
    have hnf' : ¬ A'.IsContractiveOnDisc t := fun h => absurd (nnnorm_coeff_mul_pow_le_of_isTransportAlong hT f e hf hc h) (not_le.mpr hfe)
    calc A'.radius ≤ t := radius_le_of_not_isContractiveOnDisc A' hnf'
      _ < A.radius * g := ht2.trans_le (min_le_right _ _)

theorem exists_finset_radius_le_of_isTightAt (A : FormalFlow L) (hT : A.IsTightAt A.radius) :
    ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L') (A' : FormalFlow L'),
      A.IsTransportAlong Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius := by
  classical
  obtain ⟨f, e, he, hf0, heq⟩ := hT
  refine ⟨{f, coeffInField A e f}, fun Q L' hQ A' hTr hS => ?_⟩
  have hf := hS f (by simp)
  have hc := hS (coeffInField A e f) (by simp)
  have hfpos : 0 < ‖(f : Ω)‖₊ := nnnorm_pos.mpr hf0
  refine (radius_le_sSup_invariantRadiusSet A').trans (csSup_le (invariantRadiusSet_nonempty A') fun t ht => ?_)
  have h := nnnorm_coeff_mul_pow_le_of_isTransportAlong hTr f e hf hc ht.2
  rw [← heq] at h
  have hcpos : 0 < ‖A.coeff e f‖₊ := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    rw [h0, zero_mul] at heq
    exact absurd heq.symm hfpos.ne'
  have := le_of_mul_le_mul_left h hcpos
  exact (pow_le_pow_iff_left₀ (zero_le) (zero_le) he.ne').mp this

end BoundedCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
