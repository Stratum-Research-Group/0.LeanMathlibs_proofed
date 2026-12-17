import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.CompletionEquiv

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {O : Type u} [CommRing O] [Algebra k O]

theorem eftLocal_localization (hO : EFTLocal k d O) (y : Ideal O) [y.IsPrime] :
    EFTLocal k d (Localization.AtPrime y) := by
  have := hO.isLocalRing
  have := hO.isDomain
  have := hO.essFiniteType
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y)]
    exact y.height_le_ringKrullDim_of_isPrime.trans hO.dim_le
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨algebraMap O _ s, fun g hg => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs g hg).map _

theorem ringKrullDim_localization_lt [IsLocalRing O] [IsNoetherianRing O] (y : Ideal O)
    [y.IsPrime] (hy : y ≠ maximalIdeal O) :
    ringKrullDim (Localization.AtPrime y) < ringKrullDim O := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_lt_coe.2 (Ideal.height_strict_mono_of_isPrime
    (lt_of_le_of_ne (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) hy))

theorem exists_le_ringKrullDim_quotient_eq_one [IsLocalRing O] [IsNoetherianRing O]
    (y : Ideal O) [y.IsPrime] (hy : y ≠ maximalIdeal O) :
    ∃ y₁ : Ideal O, y₁.IsPrime ∧ y ≤ y₁ ∧ y₁ ≠ maximalIdeal O ∧ ringKrullDim (O ⧸ y₁) = 1 := by
  obtain ⟨y₁, ⟨hp, hyy, hne⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian O O)
      {J : Ideal O | J.IsPrime ∧ y ≤ J ∧ J ≠ maximalIdeal O} ⟨y, ‹_›, le_rfl, hy⟩
  refine ⟨y₁, hp, hyy, hne, ?_⟩
  have := hp
  have : IsLocalRing (O ⧸ y₁) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hnf : ¬ IsField (O ⧸ y₁) := fun h =>
    hne (IsLocalRing.eq_maximalIdeal ((Ideal.Quotient.maximal_ideal_iff_isField_quotient y₁).2 h))
  have hle1 : Ring.KrullDimLE 1 (O ⧸ y₁) := by
    refine Ring.krullDimLE_one_iff_of_noZeroDivisors.2 fun I hI hIp => ?_
    have hJp : (I.comap (Ideal.Quotient.mk y₁)).IsPrime := Ideal.comap_isPrime _ _
    have hyJ : y₁ ≤ I.comap (Ideal.Quotient.mk y₁) := fun a ha => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem _
    have hJm : I.comap (Ideal.Quotient.mk y₁) = maximalIdeal O := by
      by_contra hJm
      refine hmax _ ⟨hJp, hyy.trans hyJ, hJm⟩ (lt_of_le_of_ne hyJ fun h => hI ?_)
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, h]
      exact hx
    have hIm : I = maximalIdeal (O ⧸ y₁) := by
      refine le_antisymm (le_maximalIdeal hIp.ne_top) fun x hx => ?_
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha : a ∈ maximalIdeal O := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        exact fun hu => hx (hu.map _)
      rw [← hJm] at ha
      exact ha
    rw [hIm]
    exact maximalIdeal.isMaximal _
  have hnot0 : ¬ ringKrullDim (O ⧸ y₁) ≤ 0 := fun h => hnf (by
    have : Ring.KrullDimLE 0 (O ⧸ y₁) := Ring.krullDimLE_iff.mpr h
    exact Ring.KrullDimLE.isField_of_isDomain)
  exact le_antisymm (Ring.krullDimLE_iff.1 hle1) (Order.succ_le_of_lt (lt_of_not_ge hnot0))

theorem congr_ringEquiv {N : ℕ} (g : Gauge N) {O O' : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] (e : O ≃+* O') :
    mu O' = mu O ∧ inv g O' = inv g O ∧ (∀ a : ℝ, ideal g O' a = (ideal g O a).map e) ∧
      centre g O' = (centre g O).map e := by
  refine ⟨ClassDDTransport.mu_eq (CompletionEquiv.completionRingEquiv e),
    ClassDDTransport.inv_eq (CompletionEquiv.completionRingEquiv e) g, fun a => ?_, ?_⟩
  · show (ClassDD.dIdeal (Completion O') g a).comap (algebraMap O' (Completion O')) =
      ((ClassDD.dIdeal (Completion O) g a).comap (algebraMap O (Completion O))).map e
    rw [ClassDDTransport.dIdeal_eq (CompletionEquiv.completionRingEquiv e)]
    exact CompletionEquiv.comap_map_completionRingEquiv e _
  · show (ClassDD.pStar (Completion O') g).comap (algebraMap O' (Completion O')) =
      ((ClassDD.pStar (Completion O) g).comap (algebraMap O (Completion O))).map e
    rw [ClassDDTransport.pStar_eq (CompletionEquiv.completionRingEquiv e)]
    exact CompletionEquiv.comap_map_completionRingEquiv e _

theorem io_atPrime_le_of_le {N : ℕ} (g : Gauge N) {B : Type*} [CommRing B] [IsNoetherianRing B]
    (q z : Ideal B) [q.IsPrime] [z.IsPrime] (hqz : q ≤ z)
    (hdesc : DescentAt g (Localization.AtPrime z)) :
    io g (Localization.AtPrime z) ≤ io g (Localization.AtPrime q) ∧
      (io g (Localization.AtPrime q) = io g (Localization.AtPrime z) ↔
        centre g (Localization.AtPrime z) ≤ q.map (algebraMap B (Localization.AtPrime z))) := by
  classical
  have hdisj : Disjoint (z.primeCompl : Set B) (q : Set B) := by
    rw [Set.disjoint_left]
    intro a ha haq
    exact ha (hqz haq)
  have hy : (q.map (algebraMap B (Localization.AtPrime z))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint z.primeCompl _ q inferInstance hdisj
  have hcomap : (q.map (algebraMap B (Localization.AtPrime z))).comap
      (algebraMap B (Localization.AtPrime z)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint z.primeCompl _ inferInstance hdisj
  have hloc : IsLocalization.AtPrime
      (Localization.AtPrime (q.map (algebraMap B (Localization.AtPrime z)))) q := by
    have h1 := IsLocalization.isLocalization_atPrime_localization_atPrime (M := z.primeCompl)
      (q.map (algebraMap B (Localization.AtPrime z)))
    have h2 : ((q.map (algebraMap B (Localization.AtPrime z))).comap
        (algebraMap B (Localization.AtPrime z))).primeCompl = q.primeCompl :=
      Submonoid.ext fun a => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    show IsLocalization q.primeCompl _
    rw [← h2]
    exact h1
  let e : Localization.AtPrime (q.map (algebraMap B (Localization.AtPrime z))) ≃+*
      Localization.AtPrime q :=
    (IsLocalization.algEquiv q.primeCompl _ _).toRingEquiv
  have hio : io g (Localization.AtPrime q) =
      io g (Localization.AtPrime (q.map (algebraMap B (Localization.AtPrime z)))) := by
    obtain ⟨h1, h2, -, -⟩ := congr_ringEquiv g e
    show ioValue (mu _) (inv g _) = ioValue (mu _) (inv g _)
    rw [h1, h2]
  refine ⟨hio ▸ hdesc.io_le _, ?_⟩
  rw [hio]
  exact hdesc.io_eq_iff _

end Descent

end LargeCharacteristic

end
