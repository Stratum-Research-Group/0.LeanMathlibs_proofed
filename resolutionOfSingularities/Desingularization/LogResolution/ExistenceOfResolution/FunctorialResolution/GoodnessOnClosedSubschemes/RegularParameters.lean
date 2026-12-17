import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.RegularParameters
open IsLocalRing

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.spanFinrank_span_range_le {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {n : ℕ}
    (f : Fin n → M) : (Submodule.span S (Set.range f)).spanFinrank ≤ n := by
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.regular_parameter_ne_zero {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {n : ℕ} (y : Fin n → S)
    (hy : Ideal.span (Set.range y) = maximalIdeal S) (hd : ringKrullDim S = n) (k : Fin n) : y k ≠ 0 := by
  intro h0
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := k.2; omega⟩
  have hsp : maximalIdeal S = Ideal.span (Set.range (y ∘ k.succAbove)) := by
    rw [← hy]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove k i with h | ⟨j, rfl⟩
      · rw [h, h0]; exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨j, rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal S
  rw [hsp, hd] at h1
  have h2 : (Ideal.span (Set.range (y ∘ k.succAbove))).spanFinrank ≤ n' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.spanFinrank_span_range_le _
  have h3 : ((n' + 1 : ℕ) : WithBot ℕ∞) ≤ (n' : WithBot ℕ∞) := h1.trans (by exact_mod_cast h2)
  have h4 : n' + 1 ≤ n' := by exact_mod_cast h3
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.withBot_eq_of_bounds {D : WithBot ℕ∞} {a c m : ℕ} (h0 : 0 ≤ D) (h1 : D ≤ (a : WithBot ℕ∞))
    (h2 : (m : WithBot ℕ∞) ≤ D + c) (ha : a = m - c) : D = a := by
  induction D using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe D =>
    induction D using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((a : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at h1'
      exact ENat.natCast_ne_top a (top_le_iff.mp h1')
    | coe d =>
      have h1' : d ≤ a := by exact_mod_cast h1
      have h2' : m ≤ d + c := by
        have : ((m : ℕ) : WithBot ℕ∞) ≤ ((d + c : ℕ) : WithBot ℕ∞) := by
          simpa [← WithBot.coe_add, ← ENat.natCast_add] using h2
        exact_mod_cast this
      have : d = a := by omega
      subst this; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.quotient_by_regular_parameters {R S : Type*} [CommRing R] [IsRegularLocalRing R] [CommRing S] [IsLocalRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) {m c : ℕ} (z : Fin m → R)
    (hz : Ideal.span (Set.range z) = maximalIdeal R) (hd : ringKrullDim R = m)
    (τ : Fin c → Fin m) (_hτ : Function.Injective τ)
    (hker : RingHom.ker φ = Ideal.span (Set.range (fun i => z (τ i))))
    (e : Fin (m - c) ≃ {j : Fin m // j ∉ Set.range τ}) :
    IsRegularLocalRing S ∧ ringKrullDim S = (m - c : ℕ) ∧
      Ideal.span (Set.range (fun k => φ (z (e k)))) = maximalIdeal S ∧
      ∀ j, j ∉ Set.range τ → φ (z j) ≠ 0 := by
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S φ hφ
  have hmax : Ideal.span (Set.range (fun k => φ (z (e k)))) = maximalIdeal S := by
    rw [← map_maximalIdeal_of_surjective φ hφ, ← hz, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_mono; rintro _ ⟨k, rfl⟩; exact ⟨z (e k), ⟨_, rfl⟩, rfl⟩
    · rw [Ideal.span_le]; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : j ∈ Set.range τ
      · obtain ⟨i, rfl⟩ := hj
        have h0 : φ (z (τ i)) = 0 := by
          rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span ⟨i, rfl⟩
        rw [SetLike.mem_coe, h0]; exact Ideal.zero_mem _
      · have he : e (e.symm ⟨j, hj⟩) = ⟨j, hj⟩ := e.apply_symm_apply _
        exact Ideal.subset_span ⟨e.symm ⟨j, hj⟩, by simp only [he]⟩
  have hup : ringKrullDim S ≤ ((m - c : ℕ) : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal S).trans ?_
    rw [← hmax]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.spanFinrank_span_range_le _
  have hJ : RingHom.ker φ ≤ Ring.jacobson R := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)
  have hlow : (m : WithBot ℕ∞) ≤ ringKrullDim S + c := by
    have h1 := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank (RingHom.ker φ) hJ
    rw [hd, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)] at h1
    refine h1.trans ?_
    gcongr
    rw [hker]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.spanFinrank_span_range_le _
  have hD : ringKrullDim S = (m - c : ℕ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.withBot_eq_of_bounds ringKrullDim_nonneg_of_nontrivial hup hlow rfl
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_, hD, hmax, fun j hj => ?_⟩
  · rw [hD, ← hmax]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.spanFinrank_span_range_le _
  · have he : e (e.symm ⟨j, hj⟩) = ⟨j, hj⟩ := e.apply_symm_apply _
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.regular_parameter_ne_zero (fun k => φ (z (e k))) hmax hD (e.symm ⟨j, hj⟩)
    simpa only [he] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_annihilator_not_mem_prime {C L : Type*} [CommRing C] [IsNoetherianRing C] [CommRing L] [IsDomain L] [Algebra C L]
    (P : Ideal C) [P.IsPrime] [IsLocalization.AtPrime L P] (f : C) (hf : algebraMap C L f ≠ 0) :
    ∃ h : C, h ∉ P ∧ ∀ b : C, b * f = 0 → h * b = 0 := by
  classical
  let K : Ideal C := LinearMap.ker (LinearMap.mulRight C f)
  have hK : ∀ b, b ∈ K ↔ b * f = 0 := fun b => by simp [K]
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian K : K.FG)
  have hs : ∀ k : T, ∃ s : P.primeCompl, (s : C) * k = 0 := by
    intro k
    have hk : (k : C) * f = 0 := (hK k).1 (hT ▸ Ideal.subset_span k.2)
    have h0 : algebraMap C L k * algebraMap C L f = 0 := by rw [← map_mul, hk, map_zero]
    have h1 : algebraMap C L k = 0 := (mul_eq_zero.mp h0).resolve_right hf
    exact (IsLocalization.map_eq_zero_iff P.primeCompl L _).1 h1
  choose s hs using hs
  refine ⟨((∏ k : T, s k : P.primeCompl) : C), (∏ k : T, s k : P.primeCompl).2, fun b hb => ?_⟩
  have hT' : ∀ k ∈ (T : Set C), ((∏ k : T, s k : P.primeCompl) : C) * k = 0 := by
    intro k hk
    obtain ⟨c, hc⟩ : ((s ⟨k, hk⟩ : P.primeCompl) : C) ∣ ((∏ k : T, s k : P.primeCompl) : C) := by
      rw [Submonoid.coe_finsetProd]
      exact Finset.dvd_prod_of_mem (fun k : T => ((s k : P.primeCompl) : C)) (Finset.mem_univ _)
    rw [hc, mul_comm (s ⟨k, hk⟩ : C) c, mul_assoc, hs ⟨k, hk⟩, mul_zero]
  let K' : Ideal C := LinearMap.ker (LinearMap.mulLeft C ((∏ k : T, s k : P.primeCompl) : C))
  have hle : K ≤ K' := by
    rw [← hT, Ideal.span_le]
    intro k hk
    simpa [K'] using hT' k hk
  have := hle ((hK b).2 hb)
  simpa [K'] using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.algebraMap_mem_nonZeroDivisors_away {C Ch : Type*} [CommRing C] [CommRing Ch] [Algebra C Ch] (h f : C)
    [IsLocalization.Away h Ch] (hk : ∀ b : C, b * f = 0 → h * b = 0) :
    algebraMap C Ch f ∈ nonZeroDivisors Ch := by
  have key : ∀ x : Ch, x * algebraMap C Ch f = 0 → x = 0 := by
    intro x hx
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
    have hspec := IsLocalization.mk'_spec Ch b t
    have h0 : algebraMap C Ch (b * f) = 0 := by
      rw [map_mul, ← hspec, mul_right_comm, hx, zero_mul]
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers h) Ch _).1 h0
    have h1 : h * (h ^ N * b) = 0 := hk _ (by rw [mul_assoc]; exact hN)
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨h ^ (N + 1), N + 1, rfl⟩, ?_⟩
    change h ^ (N + 1) * b = 0
    rw [pow_succ', mul_assoc]; exact h1
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun y hy => key y (by rwa [mul_comm]), key⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.RegularParameters
