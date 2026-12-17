import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogGerm.Regular
import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Excellent.FormalFibreRegular
import LargeCharacteristic.Excellent.RegularityTools
import LargeCharacteristic.Mixed.LogDescent.GenericLog
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Mixed.LogGerm.Transport
import LargeCharacteristic.Mixed.LogGerm.MuUnits
import LargeCharacteristic.Descent.CompletionEquiv
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.TaylorExistence
import LargeCharacteristic.PBasisAway
import LargeCharacteristic.Mixed.LogDescent.Localize
import LargeCharacteristic.Mixed.LogDescent.VertexO
import LargeCharacteristic.Mixed.LogDescent.LiftO

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg

omit hg in

private theorem logO_ib_epStar_nonneg {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    (e : Fin s → D) {N N₂ : ℕ} (g : Gauge N) (g₂ : Gauge N₂) (k : Fin s) :
    0 ≤ logEpStar D e g g₂ k := by
  unfold logEpStar
  split_ifs with h
  · obtain ⟨_, _, _, _, _, _, _, _, hΩ⟩ := h.choose_spec.1
    exact_mod_cast (show (0 : ℝ) ≤ (h.choose k : ℝ) from hΩ.1 k)
  · exact le_rfl

theorem logO_weights_nonneg : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι]
    (e : ι → O), LogLocal p₀ d O e → ∀ j, 0 ≤ logOWeights gau O e j := by
  intro O _ _ ι _ e _ j
  unfold logOWeights
  split_ifs
  · exact logO_ib_epStar_nonneg _ _ _ _
  · exact le_rfl

theorem logOBound_exists (v : LogValue) : ∃ n : ℕ, LogOBoundProp.{u} gau p₀ d v n := by
  obtain ⟨n, B, -, hB⟩ := logVal_den_bound gau hg v
  refine ⟨B, fun O _ _ ι _ e hO hv j => ?_⟩
  have := hO.excellent.1
  rw [logOVal_eq_logVal] at hv
  rw [logOWeights_eq_logEpStar]
  exact ((hB (logCompletion O) _ (logOFamily O e) (logLocal_completion_isLogGerm hO).1 hv).1 _).1

theorem logODen_exists (v : LogValue) : ∃ n : ℕ, 0 < n ∧ LogODenProp.{u} gau p₀ d v n := by
  obtain ⟨n, B, hn, hB⟩ := logVal_den_bound gau hg v
  refine ⟨n, hn, fun O _ _ ι _ e hO hmu hw0 hv => ?_⟩
  have := hO.excellent.1
  rw [logOVal_eq_logVal] at hv
  have h := hB (logCompletion O) _ (logOFamily O e) (logLocal_completion_isLogGerm hO).1 hv
  refine ⟨fun j => ?_, fun m a f x Y u w hL _ j => ?_⟩
  · rw [logOWeights_eq_logEpStar]
    exact (h.1 _).2
  · exact h.2 m a f _ _ _ w (logLift_of_isLogLift gau hg e hO hmu hw0 x Y u w hL).1 j

theorem logO_one_le_mu : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 ≤ logOMu O e := by
  intro O _ _ ι _ e hO
  have := hO.excellent.1
  rw [logOMu_eq_logMu]
  exact logMu_pos (logLocal_completion_isLogGerm hO).1

theorem logO_reg : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e →
      (logOMu O e = 1 ↔
        IsRegularLocalRing O ∧ IsRegularLocalRing (O ⧸ Ideal.span (Set.range e))) := by
  intro O _ _ ι _ e hO
  have := hO.excellent.1
  rw [logOMu_eq_logMu, logMu_eq_one_iff (logLocal_completion_isLogGerm hO).1,
    Excellent.completionFacts_isRegularLocalRing_iff,
    logCompletion_quotient_isRegularLocalRing_iff e hO.mem_maximalIdeal]

omit hg in

private theorem logO_ib_not_mem_span {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ}
    {e : Fin s → D} {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
    (hgen : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hreg : IsRegularLocalRing (D ⧸ Ideal.span (Set.range x ∪ Set.range Y)))
    (hdim : ringKrullDim (D ⧸ Ideal.span (Set.range x ∪ Set.range Y)) = ((f + s : ℕ) : WithBot ℕ∞))
    (k : Fin s) : e k ∉ Ideal.span (Set.range x ∪ Set.range Y) := by
  intro hk
  set Q := Ideal.span (Set.range x ∪ Set.range Y) with hQ
  set T : Set (D ⧸ Q) := Set.range (fun i => Ideal.Quotient.mk Q (u i)) ∪
    Set.range (fun j : {j // j ≠ k} => Ideal.Quotient.mk Q (e j)) with hTdef
  have hT : Ideal.span T = maximalIdeal (D ⧸ Q) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective, ← hgen,
      Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Ideal.subset_span ⟨u i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
      · exact Ideal.subset_span ⟨e j, Or.inr ⟨j, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
      · have hx : x i ∈ Q := Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self i))
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
        exact zero_mem _
      · have hY : Y i ∈ Q := Ideal.subset_span (Set.mem_union_right _ (Set.mem_range_self i))
        rw [Ideal.Quotient.eq_zero_iff_mem.2 hY]
        exact zero_mem _
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · by_cases hj : j = k
        · subst hj
          rw [Ideal.Quotient.eq_zero_iff_mem.2 hk]
          exact zero_mem _
        · exact Ideal.subset_span (Or.inr ⟨⟨j, hj⟩, rfl⟩)
  have hr : ∀ {α : Type} [Fintype α] (g : α → D ⧸ Q), (Set.range g).ncard ≤ Fintype.card α := by
    intro α _ g
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  have hfin : T.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hcard : T.ncard ≤ f + (s - 1) := by
    refine (Set.ncard_union_le _ _).trans (add_le_add ((hr _).trans (by simp)) ((hr _).trans ?_))
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := D ⧸ Q) hfin
  rw [show Submodule.span (D ⧸ Q) T = Ideal.span T from rfl, hT] at h1
  have h2 := hreg.spanFinrank_maximalIdeal
  rw [hdim] at h2
  have h3 : (maximalIdeal (D ⧸ Q)).spanFinrank = f + s := by exact_mod_cast h2
  have hs : 0 < s := k.pos
  omega

omit hg in

private theorem logO_ib_regular_of_comap {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (hO : IsExcellentRing O) (Q : Ideal (logCompletion O)) [Q.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap O (logCompletion O))))) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  set y := Q.comap (algebraMap O (logCompletion O)) with hy
  have hN : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ hN
  have hfib := Excellent.excFormalFibreRegular_fib y Q hy.symm
    (fun L _ hL _ _ _ _ => Excellent.excFormalFibreAux_gSelf hO.2.1 y L hL)
  let φ := Localization.localRingHom y Q (algebraMap O (logCompletion O)) rfl
  let _ : Algebra (Localization.AtPrime y) (Localization.AtPrime Q) := φ.toAlgebra
  have : IsLocalHom (algebraMap (Localization.AtPrime y) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom y Q (algebraMap O (logCompletion O)) rfl
  have hflat : φ.Flat := RingHom.Flat.localRingHom
    (RingHom.flat_algebraMap_iff.2 inferInstance) Q y rfl
  have : Module.Flat (Localization.AtPrime y) (Localization.AtPrime Q) := hflat
  have hmap : (maximalIdeal (Localization.AtPrime y)).map
      (algebraMap (Localization.AtPrime y) (Localization.AtPrime Q)) =
      y.map (algebraMap O (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    ext z
    exact Localization.localRingHom_to_map y Q (algebraMap O (logCompletion O)) rfl z
  have : IsRegularLocalRing (Localization.AtPrime Q ⧸ (maximalIdeal (Localization.AtPrime y)).map
      (algebraMap (Localization.AtPrime y) (Localization.AtPrime Q))) := by
    rw [hmap]; exact hfib
  exact Excellent.regularityTools_of_flat (A := Localization.AtPrime y)

theorem logO_supp : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e = 0 →
      ∃ (y : Ideal O) (_ : y.IsPrime), (∀ j, e j ∉ y) ∧
        ¬ IsRegularLocalRing (Localization.AtPrime y) := by
  intro O _ _ ι _ e hO hmu h0
  have := hO.excellent.1
  obtain ⟨hD, -⟩ := logLocal_completion_isLogGerm hO
  have hgood := hg _ hD.le_residueChar
  have h0' : logEpStar (logCompletion O) (logOFamily O e) gau gau = 0 := by
    funext k
    have h := congrFun h0 ((Fintype.equivFin ι).symm k)
    rwa [logOWeights_eq_logEpStar, Equiv.apply_symm_apply] at h
  obtain ⟨hmem, -, -⟩ := logEpStar_spec gau hgood hD
  obtain ⟨m, a, f, x, Y, u, w, hL, hΩ⟩ := hmem
  have hP := (logDIdeal_eq gau hgood hD hL hΩ).2
  have hC := logOmega_centre_isPrime gau hD hL hΩ
  have hS1 : {z | ∃ j, 0 < logEpStar (logCompletion O) (logOFamily O e) gau gau j ∧
      z = logOFamily O e j} = ∅ := by
    ext z; simp [h0']
  have hS2 : {z | ∃ j, 0 < ((logEpStar (logCompletion O) (logOFamily O e) gau gau j : ℚ) : ℝ) ∧
      z = logOFamily O e j} = ∅ := by
    ext z; simp [h0']
  rw [hS1, Set.union_empty] at hP
  rw [hS2, Set.union_empty] at hC
  obtain ⟨-, hprime, hreg, hdim, -⟩ := hC
  have hcard : (Finset.univ.filter fun j =>
      ((logEpStar (logCompletion O) (logOFamily O e) gau gau j : ℚ) : ℝ) = 0).card =
      Fintype.card ι := by
    simp [h0']
  rw [hcard] at hdim
  have hnot := logO_ib_not_mem_span hL.1 hreg hdim
  rw [← hP] at hprime hnot
  have hQreg : ¬ IsRegularLocalRing
      (Localization.AtPrime (logPStar (logCompletion O) (logOFamily O e) gau gau)) := by
    intro hreg'
    have h1 := logMu_eq_one_of_regular gau hgood hD (Fintype.card_pos_iff.2 hO.nonempty) h0' hreg'
    rw [logOMu_eq_logMu] at hmu
    omega
  refine ⟨(logPStar (logCompletion O) (logOFamily O e) gau gau).comap
    (algebraMap O (logCompletion O)), inferInstance, fun j hj => hnot (Fintype.equivFin ι j) ?_,
    fun hreg' => hQreg (logO_ib_regular_of_comap hO.excellent _ hreg')⟩
  rw [Ideal.mem_comap] at hj
  simpa [logOFamily] using hj

theorem logO_map_ringEquiv : ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
    {ι : Type} [Fintype ι] (e : ι → O) (φ : O ≃+* O'), LogLocal p₀ d O e →
      logOMu O' (fun j => φ (e j)) = logOMu O e ∧ logOVal gau O' (fun j => φ (e j)) = logOVal gau O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O' (fun j => φ (e j)) r = (logOIdeal gau O e r).map φ) ∧
        logOCentre gau O' (fun j => φ (e j)) = (logOCentre gau O e).map φ ∧
        logOWeights gau O' (fun j => φ (e j)) = logOWeights gau O e := by
  intro O O' _ _ _ _ ι _ e φ _
  have hfam : ∀ k, logOFamily O' (fun j => φ (e j)) k =
      CompletionEquiv.completionRingEquiv φ (logOFamily O e k) := fun k => by
    simp [logOFamily, CompletionEquiv.completionRingEquiv_algebraMap]
  by_cases hN : IsNoetherianRing O
  · have hN' : IsNoetherianRing O' := isNoetherianRing_of_ringEquiv O φ
    simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_pos hN, dif_pos hN']
    refine ⟨logTransport_mu_eq _ _ _ hfam, logTransport_val_eq _ _ _ hfam gau gau, fun r _ _ => ?_,
      ?_, ?_⟩
    · rw [logTransport_dIdeal_eq _ _ _ hfam, CompletionEquiv.comap_map_completionRingEquiv]
      rfl
    · rw [logTransport_pStar_eq _ _ _ hfam, CompletionEquiv.comap_map_completionRingEquiv]
      rfl
    · funext j
      rw [logTransport_epStar_eq _ _ _ hfam]
  · have hN' : ¬ IsNoetherianRing O' := fun h => hN (isNoetherianRing_of_ringEquiv O' φ.symm)
    simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_neg hN, dif_neg hN']
    exact ⟨by simp, by simp, fun r _ _ => (Ideal.map_top _).symm, (Ideal.map_top _).symm, by simp⟩

theorem logO_reindex : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι ι' : Type} [Fintype ι] [Fintype ι']
    (e : ι → O) (σ : ι' ≃ ι), LogLocal p₀ d O e →
      logOMu O (e ∘ σ) = logOMu O e ∧ logOVal gau O (e ∘ σ) = logOVal gau O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O (e ∘ σ) r = logOIdeal gau O e r) ∧
        logOCentre gau O (e ∘ σ) = logOCentre gau O e ∧ logOWeights gau O (e ∘ σ) = logOWeights gau O e ∘ σ := by
  intro O _ _ ι ι' _ _ e σ hO
  let τ : Fin (Fintype.card ι') ≃ Fin (Fintype.card ι) :=
    (Fintype.equivFin ι').symm.trans (σ.trans (Fintype.equivFin ι))
  have hfam : logOFamily O (e ∘ σ) = logOFamily O e ∘ τ := by
    funext k
    simp [logOFamily, τ]
  by_cases hN : IsNoetherianRing O
  · have hGerm := (logLocal_completion_isLogGerm hO).1
    have hgood : gau.Good (ringChar (ResidueField (logCompletion O))) :=
      hg _ hGerm.le_residueChar
    simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_pos hN]
    rw [hfam]
    refine ⟨logTransport_mu_comp τ _, logTransport_val_comp τ _ gau gau, fun r _ _ => ?_, ?_, ?_⟩
    · rw [logTransport_dIdeal_comp]
    · rw [logTransport_pStar_comp τ _ gau hgood hGerm]
    · funext j
      rw [logTransport_epStar_comp τ _ gau hgood hGerm]
      simp [τ]
  · simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_neg hN]
    simp

theorem logO_unit_mul : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O)
    (c : ι → Oˣ), LogLocal p₀ d O e →
      logOMu O (fun j => (c j : O) * e j) = logOMu O e ∧ logOVal gau O (fun j => (c j : O) * e j) = logOVal gau O e ∧
        (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau O (fun j => (c j : O) * e j) r = logOIdeal gau O e r) ∧
        logOCentre gau O (fun j => (c j : O) * e j) = logOCentre gau O e ∧
        logOWeights gau O (fun j => (c j : O) * e j) = logOWeights gau O e := by
  intro O _ _ ι _ e c hO
  by_cases hN : IsNoetherianRing O
  · let c' : Fin (Fintype.card ι) → (logCompletion O)ˣ :=
      fun k => Units.map (algebraMap O (logCompletion O) : O →* logCompletion O)
        (c ((Fintype.equivFin ι).symm k))
    have hfam : logOFamily O (fun j => (c j : O) * e j) =
        fun k => (c' k : logCompletion O) * logOFamily O e k := by
      funext k
      simp [logOFamily, c']
    have hGerm := (logLocal_completion_isLogGerm hO).1
    simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_pos hN]
    rw [hfam]
    refine ⟨logMu_unit_mul hGerm c', logTransport_val_units c' _ gau gau, fun r _ _ => ?_, ?_, ?_⟩
    · rw [logTransport_dIdeal_units]
    · rw [logTransport_pStar_units]
    · funext j
      rw [logTransport_epStar_units]
  · simp only [logOMu, logOVal, logOIdeal, logOCentre, logOWeights, dif_neg hN]
    simp

theorem logO_ineq : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
      LogLocal p₀ d (Localization.AtPrime y) (logSub e y) ∧
        logIoValue (logOMu O e) (logOVal gau O e) ≤
          logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y)) :=
  logLocalize_ineq gau hg (logO_map_ringEquiv gau hg) (logO_reindex gau hg)

theorem logO_delta : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      (logOCentre gau O e).IsPrime ∧ (∀ j, e j ∈ logOCentre gau O e ↔ 0 < logOWeights gau O e j) ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s g : O, s ∉ logOCentre gau O e → s * g ∈ logOIdeal gau O e r →
        g ∈ logOIdeal gau O e r) ∧
      ∀ (y : Ideal O) [y.IsPrime], (∃ j, e j ∈ y) →
        (logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
            (logOVal gau (Localization.AtPrime y) (logSub e y)) = logIoValue (logOMu O e) (logOVal gau O e) ↔
          logOCentre gau O e ≤ y) ∧
        (logOCentre gau O e ≤ y →
          (∀ r : ℝ, 0 < r → r ≤ 1 → logOIdeal gau (Localization.AtPrime y) (logSub e y) r =
            (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime y))) ∧
          logOCentre gau (Localization.AtPrime y) (logSub e y) =
            (logOCentre gau O e).map (algebraMap O (Localization.AtPrime y)) ∧
          ∀ j : {j // e j ∈ y}, logOWeights gau (Localization.AtPrime y) (logSub e y) j = logOWeights gau O e j.1) := by
  intro O _ _ ι _ e hO hmu hw
  have : IsNoetherianRing O := hO.excellent.1
  have hD := logDelta_at gau hg hO hmu hw
  exact ⟨hD.centre_isPrime, hD.mem_centre_iff, hD.saturated,
    fun y _ hj => ⟨hD.io_eq_iff y hj, hD.localize y hj⟩⟩

theorem logO_lift : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
      ∃ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (w : Fin a → ℚ),
        IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u w ∧
          IsIndependentModulo e x Y u := by
  exact logLiftO_exists gau hg

theorem logO_vertex : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ringKrullDim O ≤ (d : WithBot ℕ∞) → 1 < logOMu O e → logOWeights gau O e ≠ 0 →
    ∀ (m a f : ℕ) (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O) (N : ℕ) (nY : Fin a → ℕ)
      (nE : ι → ℕ), 0 < N → (∀ j, logOWeights gau O e j = (nE j : ℚ) / N) →
      IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u (fun j => (nY j : ℚ) / N) →
      IsIndependentModulo e x Y u →
      ∀ (q₁ : Ideal (logVertexAlgebra x Y e N nY nE)) [q₁.IsPrime], IsHomogeneousIdealOf q₁ →
        logVertexT x Y e N nY nE ∈ q₁ →
        (maximalIdeal O).map (algebraMap O (logVertexAlgebra x Y e N nY nE)) ≤ q₁ →
        ¬ ((∀ i, logVertexX x Y e N nY nE i ∈ q₁) ∧ (∀ j, logVertexY x Y e N nY nE j ∈ q₁) ∧
            ∀ j, 0 < logOWeights gau O e j → logVertexE x Y e N nY nE j ∈ q₁) →
          LogLocal p₀ d (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁) ∧
            logIoValue (logOMu O e) (logOVal gau O e) <
              logIoValue (logOMu (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁))
                (logOVal gau (Localization.AtPrime q₁) (logVertexFamily x Y e N nY nE q₁)) :=
  logVertexO_main gau hg (logO_map_ringEquiv gau hg) (logO_reindex gau hg) (logO_ineq gau hg)
    (logO_delta gau hg)

omit hg in

private theorem logO_lv_dim_eq_of_flat {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B] (φ : A →+* B) [IsLocalHom φ]
    (hflat : φ.Flat) (hm : (maximalIdeal A).map φ = maximalIdeal B) :
    ringKrullDim B = ringKrullDim A := by
  let _ := φ.toAlgebra
  have : Module.Flat A B := hflat
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have hlo : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal B)
  have hm' : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := hm
  rw [hm', Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

omit hg in
open TensorProduct in

private theorem logO_lv_quotientMap_flat {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (I : Ideal A) :
    (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map).Flat := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  have h1 : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] B) := inferInstance
  have h2 : Module.Flat (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  exact RingHom.flat_algebraMap_iff.mpr h2

omit hg in
private theorem logO_lv_comap_C {O : Type u} [CommRing O] [IsLocalRing O]
    (P : Ideal (Polynomial O)) (hP : P = (maximalIdeal O).map Polynomial.C) :
    P.comap Polynomial.C = maximalIdeal O := by
  ext a
  rw [hP, Ideal.mem_comap, Ideal.mem_map_C_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h n
    rw [Polynomial.coeff_C]
    split_ifs
    · exact h
    · exact zero_mem _

omit hg in
private theorem logO_lv_algebraMap_eq {O : Type u} [CommRing O] [IsLocalRing O]
    (P : Ideal (Polynomial O)) [P.IsPrime] :
    algebraMap O (Localization.AtPrime P) =
      (algebraMap (Polynomial O) (Localization.AtPrime P)).comp Polynomial.C := by
  rw [IsScalarTower.algebraMap_eq O (Polynomial O) (Localization.AtPrime P), Polynomial.algebraMap_eq]

omit hg in
private theorem logO_lv_isLocalHom {O : Type u} [CommRing O] [IsLocalRing O]
    (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    IsLocalHom (algebraMap O (Localization.AtPrime P)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal O := (mem_maximalIdeal a).2 hna
  have hC : Polynomial.C a ∈ P := hP ▸ Ideal.mem_map_of_mem _ hm
  have h2 : algebraMap (Polynomial O) (Localization.AtPrime P) (Polynomial.C a) ∈
      maximalIdeal (Localization.AtPrime P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).2 hC
  rw [logO_lv_algebraMap_eq P, RingHom.comp_apply] at ha
  exact (mem_maximalIdeal _).1 h2 ha

omit hg in
private theorem logO_lv_map_maximalIdeal {O : Type u} [CommRing O] [IsLocalRing O]
    (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    (maximalIdeal O).map (algebraMap O (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P) := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), logO_lv_algebraMap_eq P,
    ← Ideal.map_map, ← hP]

omit hg in

private theorem logO_lv_dim_quotient_eq {O : Type u} [CommRing O] [IsLocalRing O]
    {O' : Type u} [CommRing O'] [IsLocalRing O']
    [IsNoetherianRing O] [IsNoetherianRing O'] (ρ : O →+* O') [IsLocalHom ρ] (hflat : ρ.Flat)
    (hm : (maximalIdeal O).map ρ = maximalIdeal O') (I : Ideal O) (hI : I ≤ maximalIdeal O) :
    ringKrullDim (O' ⧸ I.map ρ) = ringKrullDim (O ⧸ I) := by
  let _ := ρ.toAlgebra
  have : Module.Flat O O' := hflat
  have hI' : I.map ρ ≤ maximalIdeal O' := hm ▸ Ideal.map_mono hI
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal O).ne_top hI)
  have : Nontrivial (O' ⧸ I.map ρ) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal O').ne_top hI')
  have : IsLocalRing (O ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (O' ⧸ I.map ρ) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hφ := logO_lv_quotientMap_flat (A := O) (B := O') I
  set φ := Ideal.quotientMap (I.map (algebraMap O O')) (algebraMap O O') Ideal.le_comap_map
  have hmax' : (maximalIdeal O').map (Ideal.Quotient.mk (I.map ρ)) = maximalIdeal (O' ⧸ I.map ρ) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmax : (maximalIdeal O).map (Ideal.Quotient.mk I) = maximalIdeal (O ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hcomp : φ.comp (Ideal.Quotient.mk I) = (Ideal.Quotient.mk (I.map ρ)).comp ρ := by
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, φ, Ideal.quotientMap_mk]
    rfl
  have : IsLocalHom φ := ⟨fun a ha => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_contra hna
    have hx : x ∈ maximalIdeal O := by
      by_contra hx
      have hu : IsUnit x := by
        by_contra hu
        exact hx ((mem_maximalIdeal x).2 hu)
      exact hna (hu.map _)
    have h1 : ρ x ∈ maximalIdeal O' := hm ▸ Ideal.mem_map_of_mem ρ hx
    have h2 : Ideal.Quotient.mk (I.map ρ) (ρ x) ∈ maximalIdeal (O' ⧸ I.map ρ) :=
      hmax' ▸ Ideal.mem_map_of_mem _ h1
    have h3 : φ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk (I.map ρ) (ρ x) := by
      rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
    rw [h3] at ha
    exact (mem_maximalIdeal _).1 h2 ha⟩
  have hmφ : (maximalIdeal (O ⧸ I)).map φ = maximalIdeal (O' ⧸ I.map ρ) := by
    rw [← hmax, Ideal.map_map, hcomp, ← Ideal.map_map, hm, hmax']
  exact logO_lv_dim_eq_of_flat φ hφ hmφ

omit hg in

private theorem logO_lv_sep_logLocal {O : Type u} [CommRing O] [IsLocalRing O]
    {p₀ d : ℕ} {ι : Type} [Fintype ι] (e : ι → O)
    (hO : LogLocal p₀ d O e) (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C) :
    LogLocal p₀ d (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) ∧
      ringKrullDim (Localization.AtPrime P) = ringKrullDim O ∧
      ringChar (ResidueField (Localization.AtPrime P)) = ringChar (ResidueField O) := by
  have : IsNoetherianRing O := hO.excellent.1
  have := logO_lv_isLocalHom P hP
  have := hO.isDomain
  have : IsNoetherianRing (Polynomial O) := Polynomial.isNoetherianRing
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : Module.Flat O (Localization.AtPrime P) :=
    Module.Flat.trans O (Polynomial O) (Localization.AtPrime P)
  have hflat : (algebraMap O (Localization.AtPrime P)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  have hm := logO_lv_map_maximalIdeal P hP
  have hdim : ringKrullDim (Localization.AtPrime P) = ringKrullDim O :=
    logO_lv_dim_eq_of_flat _ hflat hm
  have hpoly : IsExcellentRing (Polynomial O) :=
    ⟨inferInstance, gRingMixed_polynomial hO.excellent.2.1,
      Excellent.finiteTypeStable_jTwo hO.excellent.2.2.1,
      Excellent.finiteTypeStable_universallyCatenary hO.excellent.2.2.2⟩
  have := hO.infinite_residueField
  set ρ := algebraMap O (Localization.AtPrime P)
  have hinj : Function.Injective (ResidueField.map ρ) := (ResidueField.map ρ).injective
  have hchar : ringChar (ResidueField (Localization.AtPrime P)) = ringChar (ResidueField O) := by
    have : CharP (ResidueField O) (ringChar (ResidueField O)) := ringChar.charP _
    have : CharP (ResidueField (Localization.AtPrime P)) (ringChar (ResidueField O)) :=
      ((ResidueField.map ρ).charP_iff_charP _).1 inferInstance
    exact ringChar.eq _ _
  have hI : Ideal.span (Set.range e) ≤ maximalIdeal O :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hO.mem_maximalIdeal j)
  have hspan : Ideal.span (Set.range (fun j => ρ (e j))) = (Ideal.span (Set.range e)).map ρ := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨⟨inferInstance, Excellent.isExcellentRing_localization P.primeCompl _ hpoly,
    hdim ▸ hO.dim_le, hO.nonempty, Infinite.of_injective _ hinj, hchar ▸ hO.prime_residueChar,
    hchar ▸ hO.le_residueChar, fun j => ?_, fun j => ?_, ?_⟩, hdim, hchar⟩
  · rw [hchar]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hO.residueChar_mem j)
    exact Ideal.mem_span_singleton'.2 ⟨ρ c, by rw [← map_mul, hc, map_natCast]⟩
  · rw [← hm]
    exact Ideal.mem_map_of_mem _ (hO.mem_maximalIdeal j)
  · rw [hspan, logO_lv_dim_quotient_eq ρ hflat hm _ hI, hdim]
    exact hO.dim_quotient

omit hg in

private theorem logO_lv_factorPow_evalₐ {R : Type u} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  have h1 := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h1
  rw [← neg_sub]
  exact neg_mem h1

omit hg in

private theorem logO_lv_exists_completionMap {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
    ∃ θ : logCompletion A →+* logCompletion B,
      θ.comp (algebraMap A (logCompletion A)) = (algebraMap B (logCompletion B)).comp ρ := by
  have hle : ∀ n, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ρ) n
  let f : (n : ℕ) → logCompletion A →+* B ⧸ maximalIdeal B ^ n := fun n =>
    (Ideal.quotientMap _ ρ (hle n)).comp (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom
  have hf : ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal B) h).comp (f n) = f m := by
    intro m n h
    refine RingHom.ext fun x => ?_
    simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← logO_lv_factorPow_evalₐ _ h x]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
    rw [← ha, Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
      Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]
  refine ⟨AdicCompletion.liftRingHom (maximalIdeal B) f hf, RingHom.ext fun a => ?_⟩
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, AdicCompletion.evalₐ_liftRingHom]
  simp only [f, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

omit hg in

private theorem logO_lv_sep_isPSeparable {O : Type u} [CommRing O] [IsLocalRing O]
    (P : Ideal (Polynomial O)) [P.IsPrime]
    (hP : P = (maximalIdeal O).map Polynomial.C)
    [IsLocalHom (algebraMap O (Localization.AtPrime P))] (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField O) p] :
    IsPSeparable p (ResidueField.map (algebraMap O (Localization.AtPrime P))) := by
  set κ := ResidueField O
  let F := FractionRing (MvPolynomial Unit κ)
  let i' : κ →+* F := (algebraMap (MvPolynomial Unit κ) F).comp MvPolynomial.C
  have : CharP F p := charP_of_injective_ringHom (f := i') (RingHom.injective _) p
  have hi' : IsPSeparable p i' := by
    obtain ⟨B, hB⟩ := exists_isPBasis (p := p) κ
    have hfull := PBasis.isPBasis_fractionRing_mvPolynomial hB Unit
    have hsub := PBasis.isPIndependent_comp_injective (Fact.out : p.Prime).pos hfull.isPIndependent
      (Sum.inl_injective (α := B) (β := Unit))
    exact (isPSeparable_iff_exists_isPBasis i').mpr ⟨B, hB, hsub⟩
  let g0 : Polynomial O →+* F := (algebraMap (MvPolynomial Unit κ) F).comp
    ((MvPolynomial.uniqueAlgEquiv κ Unit).symm.toRingHom.comp
      (Polynomial.mapRingHom (residue O)))
  have hker : ∀ s, g0 s = 0 ↔ s ∈ P := by
    intro s
    have e1 : g0 s = 0 ↔ Polynomial.mapRingHom (residue O) s = 0 := by
      constructor
      · intro hs
        have h2 := IsFractionRing.injective (MvPolynomial Unit κ) F (hs.trans (map_zero _).symm)
        exact (MvPolynomial.uniqueAlgEquiv κ Unit).symm.injective (h2.trans (map_zero _).symm)
      · intro hs
        simp only [g0, RingHom.comp_apply, hs, map_zero]
    rw [e1, ← RingHom.mem_ker, Polynomial.ker_mapRingHom, IsLocalRing.ker_residue, ← hP]
  have hunit : ∀ s : P.primeCompl, IsUnit (g0 s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 ((hker _).1 h)
  let f0 : Localization.AtPrime P →+* F := IsLocalization.lift hunit
  have hf0 : ∀ x, f0 (algebraMap (Polynomial O) (Localization.AtPrime P) x) = g0 x :=
    fun x => IsLocalization.lift_eq hunit x
  have hmax : ∀ a ∈ maximalIdeal (Localization.AtPrime P), f0 a = 0 := by
    intro a ha
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)] at ha
    have hle : P.map (algebraMap (Polynomial O) (Localization.AtPrime P)) ≤ RingHom.ker f0 := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker, hf0]
      exact (hker x).2 hx
    exact hle ha
  have : IsLocalHom f0 := ⟨fun a ha => by
    by_contra hna
    rw [hmax a ((mem_maximalIdeal a).mpr hna)] at ha
    exact not_isUnit_zero ha⟩
  let e' : ResidueField (Localization.AtPrime P) →+* F := IsLocalRing.ResidueField.lift f0
  have he' : e'.comp (ResidueField.map (algebraMap O (Localization.AtPrime P))) = i' := by
    refine RingHom.ext fun c => ?_
    obtain ⟨o, rfl⟩ := residue_surjective c
    rw [RingHom.comp_apply, ResidueField.map_residue]
    change f0 (algebraMap O (Localization.AtPrime P) o) = _
    rw [IsScalarTower.algebraMap_apply O (Polynomial O) (Localization.AtPrime P), hf0]
    simp [g0, i', Polynomial.algebraMap_eq]
  exact IsPSeparable.of_comp (j₂ := e') (by rw [he']; exact hi')

theorem logO_sep : ∀ (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
    LogLocal p₀ d O e → ∀ (P : Ideal (Polynomial O)) [P.IsPrime],
      P = (maximalIdeal O).map Polynomial.C →
      LogLocal p₀ d (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) ∧
      logIoValue (logOMu (Localization.AtPrime P) (fun j => algebraMap O _ (e j)))
          (logOVal gau (Localization.AtPrime P) (fun j => algebraMap O _ (e j))) =
        logIoValue (logOMu O e) (logOVal gau O e) ∧
      logOWeights gau (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) = logOWeights gau O e ∧
      (1 < logOMu O e → logOWeights gau O e ≠ 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
        logOIdeal gau (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) r =
          (logOIdeal gau O e r).map (algebraMap O (Localization.AtPrime P))) := by
  intro O _ _ ι _ e hO P _ hP
  have : IsNoetherianRing O := hO.excellent.1
  have := logO_lv_isLocalHom P hP
  obtain ⟨hO', -, -⟩ := logO_lv_sep_logLocal e hO P hP
  have : IsNoetherianRing (Localization.AtPrime P) := hO'.excellent.1
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  have : IsNoetherianRing (logCompletion (Localization.AtPrime P)) :=
    Excellent.completionFacts_isNoetherianRing (Localization.AtPrime P)
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion O
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime P)
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (logCompletion (Localization.AtPrime P))) :=
    LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have : Module.Flat O (Localization.AtPrime P) :=
    Module.Flat.trans O (Polynomial O) (Localization.AtPrime P)
  have hflat : ((algebraMap (Localization.AtPrime P) (logCompletion (Localization.AtPrime P))).comp
      (algebraMap O (Localization.AtPrime P))).Flat :=
    RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  obtain ⟨θ, hθ⟩ := logO_lv_exists_completionMap (algebraMap O (Localization.AtPrime P))
  have hS := logO_lv_map_maximalIdeal P hP
  have : Fact (ringChar (ResidueField O)).Prime := ⟨hO.prime_residueChar⟩
  have : CharP (ResidueField O) (ringChar (ResidueField O)) := ringChar.charP _
  have hj := logO_lv_sep_isPSeparable P hP (ringChar (ResidueField O))
  obtain ⟨hD₁, -⟩ := logLocal_completion_isLogGerm hO
  obtain ⟨hD₂, -⟩ := logLocal_completion_isLogGerm hO'
  obtain ⟨hmu, hval, heps, -, hd, -⟩ := logBaseChange_sep gau hg
    (algebraMap O (Localization.AtPrime P)) hι₁ hι₂ hflat hθ hS hj
    (fun k => e ((Fintype.equivFin ι).symm k)) hD₁ hD₂
  have hmu' : logOMu (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) = logOMu O e := by
    rw [logOMu_eq_logMu, logOMu_eq_logMu]
    exact hmu
  have hval' : logOVal gau (Localization.AtPrime P) (fun j => algebraMap O _ (e j)) =
      logOVal gau O e := by
    rw [logOVal_eq_logVal, logOVal_eq_logVal]
    exact hval
  refine ⟨hO', by rw [hmu', hval'], funext fun j => ?_, fun hmu1 hw0 r hr hr1 => ?_⟩
  · rw [logOWeights_eq_logEpStar, logOWeights_eq_logEpStar]
    exact congrFun heps _
  · have hmap := (logO_map_ideals gau hg e hO hmu1 hw0).1 r hr hr1
    have hd' : logDIdeal (logCompletion (Localization.AtPrime P))
        (logOFamily (Localization.AtPrime P) (fun j => algebraMap O _ (e j))) gau gau r =
        (logDIdeal (logCompletion O) (logOFamily O e) gau gau r).map θ := hd r hr hr1
    rw [logOIdeal_eq_comap, hd', ← hmap, Ideal.map_map, hθ, ← Ideal.map_map]
    exact flatLocal_comap_map_eq (A := Localization.AtPrime P)
      (B := logCompletion (Localization.AtPrime P)) _

omit hg in

private theorem logOGenIg_inv_eq_zero {D : Type u} [CommRing D] [IsRegularLocalRing D]
    [IsAdicComplete (maximalIdeal D) D] {p : ℕ} [Fact p.Prime] [CharP D p]
    [CharP (ResidueField D) p] {N : ℕ} (g : Gauge N) : ClassDD.inv D g = 0 := by
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  obtain ⟨n, t, hn, ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal D
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦC, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t htm
  have hbij := cohen_bijective ι hι hn t ht Φ hΦC hΦX
  have : IsDomain (MvPowerSeries (Fin n) (ResidueField D)) := NoZeroDivisors.to_isDomain _
  have hrank : 1 = projectionRank D Φ := by
    let := Φ.toModule
    let eq : MvPowerSeries (Fin n) (ResidueField D) ≃ₗ[MvPowerSeries (Fin n) (ResidueField D)] D :=
      { toFun := Φ
        map_add' := map_add Φ
        map_smul' := fun r r' => map_mul Φ r r'
        invFun := Function.surjInv hbij.2
        left_inv := Function.leftInverse_surjInv hbij
        right_inv := Function.rightInverse_surjInv hbij.2 }
    have : Module.Free (MvPowerSeries (Fin n) (ResidueField D)) D := Module.Free.of_equiv eq
    have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := Module.Finite.equiv eq
    unfold projectionRank
    rw [genericRank_eq_finrank, ← eq.finrank_eq, Module.finrank_self]
  let F : WeightedProjection D :=
    { n := n
      φ := Φ
      isProjection :=
        { injective := hbij.1
          isLocalHom := ⟨fun a ha => by
            have h2 := ha.map (RingEquiv.ofBijective Φ hbij).symm
            rwa [← RingEquiv.ofBijective_apply Φ hbij a, RingEquiv.symm_apply_apply] at h2⟩
          residue_apply_C := fun c => by
            show residue D (Φ (MvPowerSeries.C c)) = c
            rw [← RingHom.comp_apply Φ, hΦC]; exact hι c
          finite := RingHom.Finite.of_surjective Φ hbij.2 }
      w := 0
      w_nonneg := fun _ => le_rfl
      m := 0
      x := Fin.elim0
      surjective_eval := fun d => ⟨MvPolynomial.C (Function.surjInv hbij.2 d), by
        rw [MvPolynomial.eval₂Hom_C]; exact Function.rightInverse_surjInv hbij.2 d⟩
      system := ⟨1, Fin.elim0, fun i => i.elim0, fun i => i.elim0, one_pos⟩
      isCharacteristicSystem := ⟨hrank, fun i => i.elim0⟩
      admissible := ⟨fun _ => zero_le_one, fun i => i.elim0⟩ }
  refine le_antisymm ?_ zero_le
  calc ClassDD.inv D g ≤ ENNReal.ofReal (g.psi F.w) := iInf_le _ F
    _ = 0 := by simp [F]

omit hg in

private theorem logOGenIg_val_germ {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {q₀ N₀ Ng : ℕ} (g : Gauge Ng) (hD : IsLogGerm D e q₀ N₀)
    (hreg' : IsRegularLocalRing (D ⧸ Ideal.span (Set.range e))) :
    logVal D e g g = toLex (0, 0) := by
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  set p := ringChar (ResidueField D) with hpdef
  have hp : p.Prime := hD.prime_residueChar
  have : Fact p.Prime := ⟨hp⟩
  have hdom : IsDomain (D ⧸ Ideal.span (Set.range e)) :=
    IsRegularLocalRing.isDomain (D ⧸ Ideal.span (Set.range e))
  have hprime : (Ideal.span (Set.range e)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
  have hrad : (Ideal.span (Set.range e)).radical = Ideal.span (Set.range e) := hprime.radical
  have hSreg : IsRegularLocalRing (logStratum D e) :=
    IsRegularLocalRing.of_ringEquiv (Ideal.quotEquivOfEq hrad.symm)
  obtain ⟨hnt, hDD⟩ := logStratum_isClassDD hD
  have := hDD.isAdicComplete
  have hp0 : ((p : ℕ) : logStratum D e) = 0 := by
    rw [← map_natCast (logStratumMk D e)]
    rcases hD.vertical with h | ⟨hs, h⟩
    · rw [h, map_zero]
    · rw [Ideal.Quotient.eq_zero_iff_mem]
      have hsub : ({e ⟨0, hs⟩} : Set D) ⊆ Set.range e :=
        Set.singleton_subset_iff.2 ⟨⟨0, hs⟩, rfl⟩
      exact Ideal.le_radical (Ideal.span_mono hsub (h ⟨0, hs⟩))
  have : CharP (logStratum D e) p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have : CharP (ResidueField (logStratum D e)) p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (residue _), hp0, map_zero])
  have h1 : logInv1 D e g = 0 := by
    unfold logInv1
    rw [dif_pos hnt]
    exact logOGenIg_inv_eq_zero (p := p) g
  obtain ⟨n', t, hn', ht⟩ := IsRegularLocalRing.exists_span_eq_maximalIdeal (D ⧸ Ideal.span (Set.range e))
  let u : Fin n' → D := fun i => (Ideal.Quotient.mk_surjective (t i)).choose
  have hu : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range e)) (u i) = t i :=
    fun i => (Ideal.Quotient.mk_surjective (t i)).choose_spec
  have hmap : (maximalIdeal D).map (Ideal.Quotient.mk (Ideal.span (Set.range e))) =
      maximalIdeal (D ⧸ Ideal.span (Set.range e)) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hspan : Ideal.span (Set.range (Fin.elim0 : Fin 0 → D) ∪ Set.range (Fin.elim0 : Fin 0 → D) ∪
      Set.range u ∪ Set.range e) = maximalIdeal D := by
    have hempty : Set.range (Fin.elim0 : Fin 0 → D) = ∅ := Set.range_eq_empty _
    rw [hempty, Set.empty_union, Set.empty_union, Ideal.span_union]
    apply le_antisymm
    · refine sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        by_contra hni
        have hunit : IsUnit (u i) := (IsLocalRing.mem_maximalIdeal _).not.1 hni |> not_not.1
        have : t i ∈ maximalIdeal (D ⧸ Ideal.span (Set.range e)) :=
          ht ▸ Ideal.subset_span ⟨i, rfl⟩
        rw [← hu i] at this
        exact (IsLocalRing.mem_maximalIdeal _).1 this (hunit.map _)
      · rintro _ ⟨j, rfl⟩
        exact hD.mem_maximalIdeal j
    · intro x hx
      have hx' : Ideal.Quotient.mk (Ideal.span (Set.range e)) x ∈
          (Ideal.span (Set.range u)).map (Ideal.Quotient.mk (Ideal.span (Set.range e))) := by
        rw [Ideal.map_span, ← Set.range_comp]
        have hc : (Ideal.Quotient.mk (Ideal.span (Set.range e))) ∘ u = t := funext hu
        rw [hc, ht, ← hmap]
        exact Ideal.mem_map_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx'
      have hxy : x - y ∈ Ideal.span (Set.range e) := by
        rw [← Ideal.Quotient.eq]; exact hyx.symm
      have : x = y + (x - y) := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy) (Ideal.mem_sup_right hxy)
  have hdim : ringKrullDim D = ((0 + n' + s : ℕ) : WithBot ℕ∞) := by
    rw [← hD.dim_quotient, hn']
    push_cast
    simp
  have hpsi : ENNReal.ofReal (g.psi fun j : Fin 0 => (((Fin.elim0 : Fin 0 → ℚ) j : ℚ) : ℝ)) =
      logInv1 D e g := by
    have : (fun j : Fin 0 => (((Fin.elim0 : Fin 0 → ℚ) j : ℚ) : ℝ)) = 0 := funext fun j => j.elim0
    rw [this, g.psi_zero, ENNReal.ofReal_zero, h1]
  have hL : IsLogGermLift (e := e) g (Fin.elim0 : Fin 0 → D) (Fin.elim0 : Fin 0 → D) u
      (Fin.elim0 : Fin 0 → ℚ) := ⟨hspan, hdim, fun j => j.elim0, hpsi, fun i => i.elim0⟩
  have hmem : (0 : Fin s → ℝ) ∈ logOmegaStar D e g :=
    ⟨0, 0, n', Fin.elim0, Fin.elim0, u, Fin.elim0, hL, fun _ => le_rfl, fun i => i.elim0⟩
  have h2 : logInv2 D e g g = 0 := by
    unfold logInv2
    refine le_antisymm ?_ zero_le
    calc (⨅ ε ∈ logOmegaStar D e g, ENNReal.ofReal (g.psi ε)) ≤ ENNReal.ofReal (g.psi 0) :=
          iInf₂_le _ hmem
      _ = 0 := by simp
  unfold logVal
  rw [h1, h2]

omit hg in

private theorem logOGenIg_val_of_regular {Ng : ℕ} (g : Gauge Ng) {O : Type u} [CommRing O]
    [IsLocalRing O] {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e)
    (hreg' : IsRegularLocalRing (O ⧸ Ideal.span (Set.range e))) :
    logOVal g O e = toLex (0, 0) := by
  have := hO.excellent.1
  rw [logOVal_eq_logVal e g]
  exact logOGenIg_val_germ g (logLocal_completion_isLogGerm hO).1
    ((logCompletion_quotient_isRegularLocalRing_iff e hO.mem_maximalIdeal).2 hreg')

omit hg in

private theorem logOGenIg_quotient_equiv {B : Type u} [CommRing B] (I : Ideal B) (z : Ideal B) [z.IsPrime]
    (hIz : I ≤ z) :
    ∃ _ : (z.map (Ideal.Quotient.mk I)).IsPrime,
      Nonempty (Localization.AtPrime (z.map (Ideal.Quotient.mk I)) ≃+*
        (Localization.AtPrime z ⧸ I.map (algebraMap B (Localization.AtPrime z)))) := by
  have hzp : (z.map (Ideal.Quotient.mk I)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine ⟨hzp, ?_⟩
  have hsub : Algebra.algebraMapSubmonoid (B ⧸ I) z.primeCompl =
      (z.map (Ideal.Quotient.mk I)).primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      apply hx
      obtain ⟨x', hx', hxx'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      have hd : x - x' ∈ I := by
        rw [← Ideal.Quotient.eq]; exact hxx'.symm
      have : x = x' + (x - x') := by ring
      rw [this]
      exact z.add_mem hx' (hIz hd)
    · intro hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, fun hx => hy (Ideal.mem_map_of_mem _ hx), rfl⟩
  have : IsLocalization (z.map (Ideal.Quotient.mk I)).primeCompl
      (Localization.AtPrime z ⧸ I.map (algebraMap B (Localization.AtPrime z))) := by
    rw [← hsub]; infer_instance
  exact ⟨(IsLocalization.algEquiv (z.map (Ideal.Quotient.mk I)).primeCompl
    (Localization.AtPrime (z.map (Ideal.Quotient.mk I)))
    (Localization.AtPrime z ⧸ I.map (algebraMap B (Localization.AtPrime z)))).toRingEquiv⟩

omit hg in

private theorem logOGenIg_regular_nbhd {B : Type u} [CommRing B] (hB : IsExcellentRing B) (I : Ideal B)
    (q : Ideal B) [q.IsPrime] (hIq : I ≤ q) (hq : IsRegularLocalRing (Localization.AtPrime q))
    (hq' : IsRegularLocalRing (Localization.AtPrime q ⧸ I.map (algebraMap B (Localization.AtPrime q)))) :
    ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
      IsRegularLocalRing (Localization.AtPrime z) ∧
        IsRegularLocalRing (Localization.AtPrime z ⧸ I.map (algebraMap B (Localization.AtPrime z))) := by
  have hJ := hB.2.2.1
  have hU1 := hJ B
  have : Algebra.FiniteType B (B ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B I)
      Ideal.Quotient.mk_surjective
  have hU2 := hJ (B ⧸ I)
  set C : Set (PrimeSpectrum B) := PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
    {z | IsRegularLocalRing (Localization.AtPrime z.asIdeal)}ᶜ with hC
  have hCc : IsClosed C :=
    (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isClosedMap _
      hU2.isClosed_compl
  have hmemC : ∀ (z : Ideal B) [z.IsPrime], I ≤ z →
      IsRegularLocalRing (Localization.AtPrime z ⧸ I.map (algebraMap B (Localization.AtPrime z))) →
        (⟨z, inferInstance⟩ : PrimeSpectrum B) ∉ C := by
    intro z _ hIz hreg hz
    obtain ⟨zb, hzb, hzbz⟩ := hz
    have hzbeq : zb.asIdeal = z.map (Ideal.Quotient.mk I) := by
      have h1 : zb.asIdeal.comap (Ideal.Quotient.mk I) = z := congrArg PrimeSpectrum.asIdeal hzbz
      rw [← h1, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    obtain ⟨hzp, ⟨φ⟩⟩ := logOGenIg_quotient_equiv I z hIz
    apply hzb
    show IsRegularLocalRing (Localization.AtPrime zb.asIdeal)
    have : zb = ⟨z.map (Ideal.Quotient.mk I), hzp⟩ := PrimeSpectrum.ext hzbeq
    subst this
    exact IsRegularLocalRing.of_ringEquiv φ.symm
  have hUo : IsOpen ({z | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} ∩ Cᶜ) :=
    hU1.inter hCc.isOpen_compl
  have hqU : (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈
      ({z | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} ∩ Cᶜ) :=
    ⟨hq, hmemC q hIq hq'⟩
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqU hUo
  refine ⟨g, hqg, fun z _ hqz hgz => ?_⟩
  have hzU := hgU (show (⟨z, inferInstance⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen g from hgz)
  refine ⟨hzU.1, ?_⟩
  by_contra hnreg
  apply hzU.2
  have hIz := hIq.trans hqz
  obtain ⟨hzp, ⟨φ⟩⟩ := logOGenIg_quotient_equiv I z hIz
  refine ⟨⟨z.map (Ideal.Quotient.mk I), hzp⟩, fun hreg => hnreg ?_, ?_⟩
  · have : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk I))) := hreg
    exact IsRegularLocalRing.of_ringEquiv φ
  · apply PrimeSpectrum.ext
    show (z.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = z
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact sup_eq_left.2 hIz

theorem logO_gen : ∀ (B : Type u) [CommRing B], IsExcellentRing B → ∀ {ι : Type} [Fintype ι] (e : ι → B)
    (q : Ideal B) [q.IsPrime], (∀ j, e j ∈ q) →
      LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) →
      (logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) = 1 ∨
        logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0) →
      ∃ g : B, g ∉ q ∧ ∀ (z : Ideal B) [z.IsPrime], q ≤ z → g ∉ z →
        LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
          logIoValue (logOMu (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              (logOVal gau (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) =
            logIoValue (logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
              (logOVal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) := by
  intro B _ hB ι _ e q _ he hq hcase
  by_cases hμ : logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) = 1
  · obtain ⟨hreg, hreg'⟩ := (logO_reg gau hg _ _ hq).1 hμ
    have hIq : Ideal.span (Set.range e) ≤ q := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact he j)
    have hspanmap : ∀ (z : Ideal B) [z.IsPrime],
        Ideal.span (Set.range fun j => algebraMap B (Localization.AtPrime z) (e j)) =
          (Ideal.span (Set.range e)).map (algebraMap B (Localization.AtPrime z)) := by
      intro z _
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    obtain ⟨g, hgq, hgz⟩ := logOGenIg_regular_nbhd hB (Ideal.span (Set.range e)) q hIq hreg
      (by rw [← hspanmap q]; exact hreg')
    refine ⟨g, hgq, fun z _ hqz hgnz hz => ?_⟩
    obtain ⟨hzr, hzr'⟩ := hgz z hqz hgnz
    rw [← hspanmap z] at hzr'
    have hμz := (logO_reg gau hg _ _ hz).2 ⟨hzr, hzr'⟩
    rw [hμz, hμ, logOGenIg_val_of_regular gau hz hzr', logOGenIg_val_of_regular gau hq hreg']
  · have hlt : 1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) :=
      lt_of_le_of_ne (logO_one_le_mu gau hg _ _ hq) (Ne.symm hμ)
    exact logGen_eps_ne_zero gau hg (logO_lift gau hg) (logO_ineq gau hg) (logO_reindex gau hg)
      (logO_map_ringEquiv gau hg) B hB e q he hq ⟨hlt, hcase.resolve_left hμ⟩

theorem logO_acc : ∀ (μ₀ : ℕ) (s : ℕ → LogValue),
    (∀ n, ∃ (O : Type u) (_ : CommRing O) (_ : IsLocalRing O) (ι : Type) (_ : Fintype ι)
      (e : ι → O), LogLocal p₀ d O e ∧ logOMu O e ≤ μ₀ ∧ logOVal gau O e = s n) →
    Monotone s → ∃ N, ∀ n, N ≤ n → s n = s N := by
  intro μ₀ s hs hmono
  refine logVal_acc (N₀ := d + 2) gau hg μ₀ s (fun n => ?_) hmono
  obtain ⟨O, _, _, ι, _, e, hO, hmu, hval⟩ := hs n
  have : IsNoetherianRing O := hO.excellent.1
  refine ⟨logCompletion O, inferInstance, inferInstance, Fintype.card ι, logOFamily O e,
    (logLocal_completion_isLogGerm hO).1, ?_, ?_⟩
  · rw [logOMu, dif_pos ‹IsNoetherianRing O›] at hmu
    exact hmu
  · rw [logOVal, dif_pos ‹IsNoetherianRing O›] at hval
    exact hval

end LargeCharacteristic.Mixed

end
