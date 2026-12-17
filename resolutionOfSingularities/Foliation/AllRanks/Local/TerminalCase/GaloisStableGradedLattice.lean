import Foliation.AllRanks.Local.TerminalCase.UnitBallLatticeBasis
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix Local.Statement Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_derivation_apply_le_self_of_phi_nonneg {θ : Derivation k Ω Ω} (h0 : 0 ≤ derivationOrder θ) (h : Ω) : ‖θ h‖ ≤ ‖h‖ := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases hth : θ h = 0
  · rw [hth, norm_zero]; exact norm_nonneg _
  have h1 : derivationOrder θ ≤ addVal (θ h) - addVal h := (iInf_le _ h).trans (iInf_le _ hh)
  have h2 : (0 : EReal) ≤ ((-Real.log ‖θ h‖ - -Real.log ‖h‖ : ℝ) : EReal) := by
    have := h0.trans h1
    simp only [addVal, if_neg hth, if_neg hh] at this
    rwa [← EReal.coe_sub] at this
  have h3 : Real.log ‖θ h‖ ≤ Real.log ‖h‖ := by have := EReal.coe_nonneg.mp h2; linarith
  exact (Real.log_le_log_iff (norm_pos_iff.mpr hth) (norm_pos_iff.mpr hh)).mp h3

theorem norm_sub_le_max_of_ultrametric (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem continuousExtensionMapsTo_eq_of_continuousExtensionMapsTo {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {h h' h'' : Ω} (H1 : ContinuousExtensionMapsTo K σ h h')
    (H2 : ContinuousExtensionMapsTo K σ h h'') : h' = h'' := by
  by_contra hne
  have hpos : 0 < ‖h' - h''‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨a, ha1, ha2⟩ := H1 _ hpos
  obtain ⟨b, hb1, hb2⟩ := H2 _ hpos
  have hab : ‖((σ a : algClosureInCompletion K) : Ω) - ((σ b : algClosureInCompletion K) : Ω)‖ < ‖h' - h''‖ := by
    have e : ((σ a : algClosureInCompletion K) : Ω) - ((σ b : algClosureInCompletion K) : Ω) = ((σ (a - b) : algClosureInCompletion K) : Ω) := by
      rw [_root_.map_sub]; push_cast; ring
    rw [e, hσ.2 (a - b)]
    have e2 : ((a - b : algClosureInCompletion K) : Ω) = -(h - a) + (h - b) := by push_cast; ring
    rw [e2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hb1)
    rwa [norm_neg]
  have e3 : h' - h'' = (h' - σ a) + (((σ a : algClosureInCompletion K) : Ω) - σ b) - (h'' - σ b) := by ring
  have : ‖h' - h''‖ < ‖h' - h''‖ := by
    calc ‖h' - h''‖ = ‖(h' - σ a) + (((σ a : algClosureInCompletion K) : Ω) - σ b) - (h'' - σ b)‖ := by rw [← e3]
      _ ≤ max ‖(h' - σ a) + (((σ a : algClosureInCompletion K) : Ω) - σ b)‖ ‖h'' - σ b‖ := norm_sub_le_max_of_ultrametric _ _
      _ < ‖h' - h''‖ := max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha2 hab)) hb2
  exact lt_irrefl _ this

theorem exists_continuousExtensionMapsTo_of_isCompletedAlgClosureSetup (hs : IsCompletedAlgClosureSetup K) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (h : Ω) :
    ∃ h', ContinuousExtensionMapsTo K σ h h' := by
  have := hs.completeSpace
  have hd := hs.dense_relAlgClosure

  have hex : ∀ n : ℕ, ∃ a : algClosureInCompletion K, ‖h - a‖ < (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨y, hdist, hy⟩ := Metric.dense_iff.mp hd h ((1 / 2 : ℝ) ^ n) (by positivity)
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    rw [← norm_neg]; simpa using hdist
  choose a ha using hex
  have hcau : CauchySeq (fun n => ((σ (a n) : algClosureInCompletion K) : Ω)) := by
    refine cauchySeq_of_le_geometric_two (C := 2) fun n => ?_
    rw [dist_eq_norm]
    have e : ((σ (a n) : algClosureInCompletion K) : Ω) - ((σ (a (n + 1)) : algClosureInCompletion K) : Ω) = ((σ (a n - a (n + 1)) : algClosureInCompletion K) : Ω) := by
      rw [_root_.map_sub]; push_cast; ring
    rw [e, hσ.2]
    have e2 : ((a n - a (n + 1) : algClosureInCompletion K) : Ω) = -(h - a n) + (h - a (n + 1)) := by push_cast; ring
    rw [e2]
    have h1 := ha n
    have h2 := ha (n + 1)
    have hb : ‖-(h - (a n : Ω)) + (h - (a (n + 1) : Ω))‖ ≤ (1 / 2 : ℝ) ^ n := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]; exact h1.le
      · refine h2.le.trans ?_; rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
        linarith
    calc _ ≤ (1 / 2 : ℝ) ^ n := hb
      _ = 2 / 2 / 2 ^ n := by rw [div_pow, one_pow]; norm_num
  obtain ⟨h', hh'⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨h', fun ε hε => ?_⟩
  have hev := (Metric.tendsto_atTop.mp hh') ε hε
  obtain ⟨N1, hN1⟩ := hev
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨a (max N1 N2), ?_, ?_⟩
  · exact (ha _).trans_le (by
      calc (1 / 2 : ℝ) ^ max N1 N2 ≤ (1 / 2) ^ N2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
        _ ≤ ε := hN2.le)
  · have := hN1 (max N1 N2) (le_max_left _ _)
    rw [dist_eq_norm] at this
    rw [← norm_neg]; simpa using this

def gradedProjection {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ) (v : Fin q → Ω) : Fin q → Ω :=
  fun l => if deg l = c then v l else 0

open Classical in
variable (K) in

noncomputable def galoisActCoord {q : ℕ} (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (w : Fin q → Ω) : Fin q → Ω :=
  fun t => if h : w t ∈ algClosureInCompletion K then ((σ ⟨w t, h⟩ : algClosureInCompletion K) : Ω) else 0

theorem galoisActCoord_mem_Ka {q : ℕ} (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (w : Fin q → Ω) (t : Fin q) : galoisActCoord K σ w t ∈ algClosureInCompletion K := by
  unfold galoisActCoord; split_ifs
  · exact (σ _).2
  · exact (algClosureInCompletion K).zero_mem

theorem galoisActCoord_apply_of_mem {q : ℕ} (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (w : Fin q → Ω) {t : Fin q} (h : w t ∈ algClosureInCompletion K) :
    galoisActCoord K σ w t = ((σ ⟨w t, h⟩ : algClosureInCompletion K) : Ω) := by
  unfold galoisActCoord; rw [dif_pos h]

theorem galoisActCoord_apply_of_not_mem {q : ℕ} (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (w : Fin q → Ω) {t : Fin q} (h : w t ∉ algClosureInCompletion K) :
    galoisActCoord K σ w t = 0 := by
  unfold galoisActCoord; rw [dif_neg h]

theorem galoisActCoord_galoisActCoord {q : ℕ} (σ τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) {w : Fin q → Ω} (hw : ∀ t, w t ∈ algClosureInCompletion K) :
    galoisActCoord K τ (galoisActCoord K σ w) = galoisActCoord K (τ * σ) w := by
  funext t
  rw [galoisActCoord_apply_of_mem τ _ (galoisActCoord_mem_Ka σ w t), galoisActCoord_apply_of_mem (τ * σ) w (hw t)]
  have : (⟨galoisActCoord K σ w t, galoisActCoord_mem_Ka σ w t⟩ : algClosureInCompletion K) = σ ⟨w t, hw t⟩ := Subtype.ext (galoisActCoord_apply_of_mem σ w (hw t))
  rw [this]; rfl

theorem galoisActCoord_one {q : ℕ} {w : Fin q → Ω} (hw : ∀ t, w t ∈ algClosureInCompletion K) : galoisActCoord K 1 w = w := by
  funext t; rw [galoisActCoord_apply_of_mem 1 w (hw t)]; rfl

theorem galoisActCoord_gradedProjection {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K)
    (w : Fin q → Ω) : galoisActCoord K σ (gradedProjection deg c w) = gradedProjection deg c (galoisActCoord K σ w) := by
  funext t
  by_cases hc : deg t = c
  · have e : gradedProjection deg c w t = w t := by simp [gradedProjection, hc]
    have e2 : gradedProjection deg c (galoisActCoord K σ w) t = galoisActCoord K σ w t := by simp [gradedProjection, hc]
    rw [e2]
    by_cases hw : w t ∈ algClosureInCompletion K
    · rw [galoisActCoord_apply_of_mem σ _ (e ▸ hw), galoisActCoord_apply_of_mem σ w hw]
      congr 2; exact Subtype.ext e
    · rw [galoisActCoord_apply_of_not_mem σ _ (e ▸ hw), galoisActCoord_apply_of_not_mem σ w hw]
  · have e : gradedProjection deg c w t = 0 := by simp [gradedProjection, hc]
    have e2 : gradedProjection deg c (galoisActCoord K σ w) t = 0 := by simp [gradedProjection, hc]
    rw [e2, galoisActCoord_apply_of_mem σ _ (e ▸ (algClosureInCompletion K).zero_mem)]
    have : (⟨gradedProjection deg c w t, e ▸ (algClosureInCompletion K).zero_mem⟩ : algClosureInCompletion K) = 0 := Subtype.ext e
    rw [this, _root_.map_zero]; rfl

theorem gradedProjection_gradedProjection {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c c' : Ξ) (v : Fin q → Ω) :
    gradedProjection deg c (gradedProjection deg c' v) = if c = c' then gradedProjection deg c v else 0 := by
  funext t; unfold gradedProjection
  by_cases h1 : c = c' <;> by_cases h2 : deg t = c <;> simp_all

theorem gradedProjection_smul {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ) (r : Ω) (v : Fin q → Ω) :
    gradedProjection deg c (r • v) = r • gradedProjection deg c v := by
  funext t; unfold gradedProjection; by_cases h : deg t = c <;> simp [h]

theorem gradedProjection_sum {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ) {ι : Type*}
    (s : Finset ι) (f : ι → Fin q → Ω) : gradedProjection deg c (∑ i ∈ s, f i) = ∑ i ∈ s, gradedProjection deg c (f i) := by
  funext t; unfold gradedProjection; split_ifs <;> simp_all [Finset.sum_apply]

theorem gradedProjection_eq_zero_of_not_mem_range {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ)
    (hc : c ∉ Set.range deg) (v : Fin q → Ω) : gradedProjection deg c v = 0 := by
  funext t; unfold gradedProjection
  have : deg t ≠ c := fun h => hc ⟨t, h⟩
  simp [this]

theorem connectionApply_gradedProjection {q : ℕ} {Ξ : Type} [AddCommGroup Ξ] [DecidableEq Ξ] (deg : Fin q → Ξ) (χj : Ξ)
    (D : Derivation k Ω Ω) (B : Matrix (Fin q) (Fin q) Ω) (hD : χj ≠ 0 → D = 0)
    (hB : ∀ l l', deg l' ≠ deg l + χj → B l l' = 0) (c : Ξ) (v : Fin q → Ω) :
    connectionApply D B (gradedProjection deg c v) = gradedProjection deg (c + χj) (connectionApply D B v) := by
  funext t
  have hs : ∀ s, (if deg s = c then v s else 0) * B s t = if deg t = c + χj then v s * B s t else 0 := by
    intro s
    by_cases hBst : B s t = 0
    · simp [hBst]
    have hdeg : deg t = deg s + χj := by
      by_contra hne; exact hBst (hB s t hne)
    by_cases hsc : deg s = c
    · simp [hsc, hdeg]
    · have : ¬ deg t = c + χj := by rw [hdeg]; intro h; exact hsc (add_right_cancel h)
      simp [hsc, this]
  simp only [connectionApply, Pi.add_apply, gradedProjection, vecMul, dotProduct]
  rw [Finset.sum_congr rfl (fun s _ => hs s)]
  by_cases hχ : χj = 0
  · subst hχ
    by_cases hP : deg t = c
    · simp [hP]
    · simp [hP]
  · have hD0 := hD hχ
    subst hD0
    by_cases hP : deg t = c + χj
    · simp [hP]
    · simp [hP]

theorem mem_span_galoisActCoord_image_of_continuousExtensionMapsTo (hs : IsCompletedAlgClosureSetup K) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {q : ℕ}
    (Gen : Finset (Fin q → Ω)) (hKa : ∀ w ∈ Gen, ∀ t, w t ∈ algClosureInCompletion K) {y y' : Fin q → Ω}
    (hy : y ∈ Submodule.span (normLeOneSubring Ω) (Gen : Set (Fin q → Ω))) (hyy : ∀ t, ContinuousExtensionMapsTo K σ (y t) (y' t)) :
    y' ∈ Submodule.span (normLeOneSubring Ω) (galoisActCoord K σ '' (Gen : Set (Fin q → Ω))) := by
  classical
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hy
  choose f' hf' using fun g => exists_continuousExtensionMapsTo_of_isCompletedAlgClosureSetup hs hσ ((f g : normLeOneSubring Ω) : Ω)
  have hn : ∀ g, f' g ∈ normLeOneSubring Ω := fun g => by
    rw [mem_normLeOneSubring, gmaps_norm hσ (hf' g)]; exact (f g).2
  have hy' : y' = ∑ g ∈ Gen, (⟨f' g, hn g⟩ : normLeOneSubring Ω) • galoisActCoord K σ g := by
    funext t
    apply continuousExtensionMapsTo_eq_of_continuousExtensionMapsTo hσ (hyy t)
    rw [← hf]
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine gmaps_sum _ fun g hg => ?_
    show ContinuousExtensionMapsTo K σ (((f g : normLeOneSubring Ω) : Ω) * g t) (f' g * galoisActCoord K σ g t)
    refine gmaps_mul (hf' g) ?_
    have := gmaps_ka (K := K) (σ := σ) ⟨g t, hKa g hg t⟩
    simpa [galoisActCoord, dif_pos (hKa g hg t)] using this
  rw [hy']
  exact Submodule.sum_mem _ fun g hg =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)

theorem xpow_zero_of_isMonomialFrame {F : MonomialFrame K} (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h := hF.valuePow_add 0 (divisibleValueGroup K).zero_mem 0 (divisibleValueGroup K).zero_mem
  rw [add_zero] at h
  have hne := hF.valuePow_ne_zero 0 (divisibleValueGroup K).zero_mem
  have : F.valuePow 0 * F.valuePow 0 = F.valuePow 0 * 1 := by rw [_root_.mul_one]; exact h.symm
  exact mul_left_cancel₀ hne this

theorem xpow_mul_xpow_neg_of_isMonomialFrame {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow γ * F.valuePow (-γ) = 1 := by
  rw [← hF.valuePow_add γ hγ (-γ) (neg_mem hγ), add_neg_cancel, xpow_zero_of_isMonomialFrame hF]

theorem continuousExtensionMapsTo_zero_zero_of_continuousExtensionMapsTo_ka {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} : ContinuousExtensionMapsTo K σ 0 0 := by
  have := gmaps_ka (K := K) (σ := σ) (0 : algClosureInCompletion K); simpa using this

theorem exists_norm_one_continuousExtensionMapsTo_connectionApply_galoisActCoord {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}
    (hσ : σ ∈ decompositionGroup K) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) {D0 : Derivation k Ω Ω}
    (hD : ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 h) (D0 h')) {q : ℕ} {B : Matrix (Fin q) (Fin q) Ω}
    (hB : ∀ l l', F.valuePow (-γ) * B l l' ∈ completionIn K) {w : Fin q → Ω} (hw : ∀ t, w t ∈ algClosureInCompletion K) :
    ∃ ζ : Ω, ‖ζ‖ = 1 ∧ ∀ t, ContinuousExtensionMapsTo K σ (connectionApply (F.valuePow γ • D0) B w t)
      (ζ * connectionApply (F.valuePow γ • D0) B (galoisActCoord K σ w) t) := by
  have hF := hstd.2
  let a : algClosureInCompletion K := ⟨F.valuePow γ, hF.valuePow_mem γ hγ⟩
  obtain ⟨ζ, -, hζ⟩ := (hL1.2.2.2.2.2 σ hσ).1 γ hγ a rfl
  have hx0 := hF.valuePow_ne_zero γ hγ
  have hζn : ‖ζ‖ = 1 := by
    have h1 := hσ.2 a
    rw [hζ, norm_mul] at h1
    have h2 : ‖F.valuePow γ‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have : ‖ζ‖ * ‖F.valuePow γ‖ = 1 * ‖F.valuePow γ‖ := by rw [_root_.one_mul]; exact h1
    exact mul_right_cancel₀ h2 this
  refine ⟨ζ, hζn, fun t => ?_⟩
  have hx : ContinuousExtensionMapsTo K σ (F.valuePow γ) (ζ * F.valuePow γ) := by
    have := gmaps_ka (K := K) (σ := σ) a; rw [hζ] at this; exact this
  have hwt : ∀ s, ContinuousExtensionMapsTo K σ (w s) (galoisActCoord K σ w s) := fun s => by
    rw [galoisActCoord_apply_of_mem σ w (hw s)]; exact gmaps_ka (K := K) (σ := σ) ⟨w s, hw s⟩
  have hBst : ∀ s, ContinuousExtensionMapsTo K σ (B s t) (ζ * B s t) := fun s => by
    have e : B s t = F.valuePow γ * (F.valuePow (-γ) * B s t) := by
      rw [← _root_.mul_assoc, xpow_mul_xpow_neg_of_isMonomialFrame hF hγ, _root_.one_mul]
    have := gmaps_mul hx (gmaps_const hL2 hσ (hB s t))
    rw [← e] at this
    have e2 : ζ * F.valuePow γ * (F.valuePow (-γ) * B s t) = ζ * B s t := by
      rw [_root_.mul_assoc, ← _root_.mul_assoc (F.valuePow γ), xpow_mul_xpow_neg_of_isMonomialFrame hF hγ, _root_.one_mul]
    rwa [e2] at this
  have hmain := gmaps_add (gmaps_mul hx (hD _ _ (hwt t)))
    (gmaps_sum (σ := σ) Finset.univ (fun s _ => gmaps_mul (hwt s) (hBst s)))
  have e3 : connectionApply (F.valuePow γ • D0) B w t = F.valuePow γ * D0 (w t) + ∑ s, w s * B s t := by
    simp [connectionApply, vecMul, dotProduct, Derivation.smul_apply]
  have e4 : ζ * connectionApply (F.valuePow γ • D0) B (galoisActCoord K σ w) t =
      ζ * F.valuePow γ * D0 (galoisActCoord K σ w t) + ∑ s, galoisActCoord K σ w s * (ζ * B s t) := by
    simp only [connectionApply, Pi.add_apply, vecMul, dotProduct, Derivation.smul_apply, smul_eq_mul, _root_.mul_add,
      Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun s _ => by ring
  rw [e3, e4]; exact hmain

theorem one_mem_decompositionGroup : (1 : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) ∈ decompositionGroup K := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem mul_mem_decompositionGroup {σ τ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) (hτ : τ ∈ decompositionGroup K) : τ * σ ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · show τ (σ a) = a
    rw [hσ.1 a ha, hτ.1 a ha]
  · show ‖((τ (σ a) : algClosureInCompletion K) : Ω)‖ = _
    rw [hτ.2, hσ.2]

def gradedProjectionLinear {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ) :
    (Fin q → Ω) →ₗ[normLeOneSubring Ω] (Fin q → Ω) where
  toFun := gradedProjection deg c
  map_add' := by intro x y; funext t; unfold gradedProjection; by_cases h : deg t = c <;> simp [h]
  map_smul' := by intro r x; exact gradedProjection_smul deg c (r : Ω) x

theorem isIntegralMatrix_gauge_of_span_connectionStable {q : ℕ} (D : Derivation k Ω Ω) (B P : Matrix (Fin q) (Fin q) Ω)
    (hP : IsUnit P.det)
    (hst : ∀ v ∈ Submodule.span (normLeOneSubring Ω) (Set.range P), connectionApply D B v ∈ Submodule.span (normLeOneSubring Ω) (Set.range P)) :
    IsIntegralMatrix (gaugeTransform D B P) := by
  unfold gaugeTransform
  refine isIntegralMatrix_mul_inv_of_rows_mem_span P _ hP fun i => ?_
  have : (entrywiseDeriv D P + P * B) i = connectionApply D B (P i) := by
    funext t; simp [entrywiseDeriv, connectionApply, Matrix.mul_apply, vecMul, dotProduct]
  rw [this]
  exact hst _ (Submodule.subset_span ⟨i, rfl⟩)

theorem gradedProjection_mem_span {q : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin q → Ξ) (c : Ξ)
    {G G' : Set (Fin q → Ω)} (hG : ∀ w ∈ G, gradedProjection deg c w ∈ Submodule.span (normLeOneSubring Ω) G')
    {v : Fin q → Ω} (hv : v ∈ Submodule.span (normLeOneSubring Ω) G) : gradedProjection deg c v ∈ Submodule.span (normLeOneSubring Ω) G' := by
  have : Submodule.map (gradedProjectionLinear deg c) (Submodule.span (normLeOneSubring Ω) G) ≤ Submodule.span (normLeOneSubring Ω) G' := by
    rw [Submodule.map_span_le]; exact hG
  exact this ⟨v, hv, rfl⟩

theorem exists_galoisStable_graded_lattice_of_connectionStable_span {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hL1 : MonomialExpansionFacts K F) (hL2 : HenselisationFixedFieldAveraging K) {ρ q : ℕ} {Ξ : Type}
    [AddCommGroup Ξ] [DecidableEq Ξ] (deg : Fin q → Ξ) (χ : Fin ρ → Ξ) (gam : Fin ρ → ℝ)
    (D0 : Fin ρ → Derivation k Ω Ω) (B : Fin ρ → Matrix (Fin q) (Fin q) Ω)
    (h1 : ∀ j, gam j ∈ divisibleValueGroup K ∧ D0 j ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ 0 ≤ derivationOrder (F.valuePow (gam j) • D0 j) ∧ (χ j ≠ 0 → D0 j = 0))
    (h2 : ∀ j, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D0 j h) (D0 j h'))
    (h6 : ∀ j l l', F.valuePow (-(gam j)) * B j l l' ∈ completionIn K)
    (h7 : ∀ j l l', deg l' ≠ deg l + χ j → B j l l' = 0)
    (Gen0 : Finset (Fin q → Ω)) (hKa : ∀ w ∈ Gen0, ∀ t, w t ∈ algClosureInCompletion K)
    (he : ∀ l, (Pi.single l 1 : Fin q → Ω) ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)))
    (hst : ∀ j, ∀ v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)),
      connectionApply (F.valuePow (gam j) • D0 j) (B j) v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω))) :
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ IsGaloisStableLattice K P ∧ IsGradedLattice deg P ∧
      ∀ j, IsIntegralMatrix (gaugeTransform (F.valuePow (gam j) • D0 j) (B j) P) := by
  classical
  have hs : IsCompletedAlgClosureSetup K := hstd.1.2.2
  have hδO : ∀ j, ∀ r ∈ normLeOneSubring Ω, F.valuePow (gam j) • D0 j r ∈ normLeOneSubring Ω := fun j r hr =>
    (norm_derivation_apply_le_self_of_phi_nonneg (h1 j).2.2.1 r).trans hr

  let Orb : Set (Fin q → Ω) := {v | ∃ w ∈ Gen0, ∃ σ ∈ decompositionGroup K, v = galoisActCoord K σ w}
  have hOrb : Orb.Finite := by
    have hw : ∀ w ∈ Gen0, {v | ∃ σ ∈ decompositionGroup K, v = galoisActCoord K σ w}.Finite := by
      intro w hw0
      have hfin : ∀ t, {b : Ω | ∃ σ ∈ decompositionGroup K, ((σ ⟨w t, hKa w hw0 t⟩ : algClosureInCompletion K) : Ω) = b}.Finite := by
        intro t
        obtain ⟨O, hO, -⟩ := hL2.2.2 ⟨w t, hKa w hw0 t⟩
        rw [← hO]; exact O.finite_toSet
      refine (Set.Finite.pi (t := fun t => {b : Ω | ∃ σ ∈ decompositionGroup K,
        ((σ ⟨w t, hKa w hw0 t⟩ : algClosureInCompletion K) : Ω) = b}) hfin).subset ?_
      rintro v ⟨σ, hσ, rfl⟩
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
      intro t
      exact ⟨σ, hσ, (galoisActCoord_apply_of_mem σ w (hKa w hw0 t)).symm⟩
    have : Orb = ⋃ w ∈ Gen0, {v | ∃ σ ∈ decompositionGroup K, v = galoisActCoord K σ w} := by
      ext v; simp only [Orb, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    rw [this]
    exact Set.Finite.biUnion Gen0.finite_toSet hw
  let S2 : Set (Fin q → Ω) := (fun p : Ξ × (Fin q → Ω) => gradedProjection deg p.1 p.2) '' (Set.range deg ×ˢ Orb)
  have hS2 : S2.Finite := ((Set.finite_range deg).prod hOrb).image _
  let G2 := hS2.toFinset
  have hG2 : (G2 : Set (Fin q → Ω)) = S2 := hS2.coe_toFinset
  have m1 : ∀ σ ∈ decompositionGroup K, ∀ w ∈ Gen0, ∀ c ∈ Set.range deg, gradedProjection deg c (galoisActCoord K σ w) ∈ (G2 : Set (Fin q → Ω)) := by
    intro σ hσ w hw c hc
    rw [hG2]; exact ⟨(c, galoisActCoord K σ w), ⟨hc, w, hw, σ, hσ, rfl⟩, rfl⟩
  have m1' : ∀ σ ∈ decompositionGroup K, ∀ w ∈ Gen0, ∀ c, gradedProjection deg c (galoisActCoord K σ w) ∈
      Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)) := by
    intro σ hσ w hw c
    by_cases hc : c ∈ Set.range deg
    · exact Submodule.subset_span (m1 σ hσ w hw c hc)
    · rw [gradedProjection_eq_zero_of_not_mem_range deg c hc]; exact Submodule.zero_mem _
  have m2 : ∀ g ∈ G2, ∀ t, g t ∈ algClosureInCompletion K := by
    intro g hg t
    have hg' : g ∈ S2 := by rw [← hG2]; exact hg
    obtain ⟨⟨c, v⟩, ⟨-, w, hw, σ, hσ, rfl⟩, rfl⟩ := hg'
    show (if deg t = c then galoisActCoord K σ w t else 0) ∈ algClosureInCompletion K
    split_ifs
    · exact galoisActCoord_mem_Ka σ w t
    · exact (algClosureInCompletion K).zero_mem

  have m3 : ∀ c, ∀ v ∈ Submodule.span (normLeOneSubring Ω) (Gen0 : Set (Fin q → Ω)),
      gradedProjection deg c v ∈ Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)) := by
    intro c v hv
    refine gradedProjection_mem_span deg c (fun w hw => ?_) hv
    have := m1' 1 one_mem_decompositionGroup w hw c
    rwa [galoisActCoord_one (hKa w hw)] at this
  have he2 : ∀ l, (Pi.single l 1 : Fin q → Ω) ∈ Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)) := by
    intro l
    have e : gradedProjection deg (deg l) (Pi.single l 1 : Fin q → Ω) = Pi.single l 1 := by
      funext t; unfold gradedProjection
      by_cases h : t = l
      · subst h; simp
      · simp [h]
    rw [← e]; exact m3 _ _ (he l)
  have hspanΩ : Submodule.span Ω (G2 : Set (Fin q → Ω)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun Ω (Fin q)).span_eq, Submodule.span_le]
    rintro v ⟨l, rfl⟩
    have := Submodule.span_le_restrictScalars (normLeOneSubring Ω) Ω (G2 : Set (Fin q → Ω)) (he2 l)
    simpa [Pi.basisFun_apply] using this

  have hst2 : ∀ j, ∀ v ∈ Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)),
      connectionApply (F.valuePow (gam j) • D0 j) (B j) v ∈ Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)) := by
    intro j
    refine connectionApply_mem_of_span_le _ _ (hδO j) _ _ (fun g hg => ?_) le_rfl
    have hg' : g ∈ S2 := by rw [← hG2]; exact hg
    obtain ⟨⟨c, v⟩, ⟨-, w, hw, σ, hσ, rfl⟩, rfl⟩ := hg'
    simp only
    rw [connectionApply_gradedProjection deg (χ j) _ (B j) (fun h => by rw [(h1 j).2.2.2 h, smul_zero]) (h7 j)]
    obtain ⟨ζ, hζ, hG⟩ := exists_norm_one_continuousExtensionMapsTo_connectionApply_galoisActCoord hstd hL1 hL2 hσ (h1 j).1 (h2 j σ hσ) (h6 j) (hKa w hw)
    have hin := mem_span_galoisActCoord_image_of_continuousExtensionMapsTo hs hσ Gen0 hKa (hst j w (Submodule.subset_span hw)) hG
    have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
    have hζi : ζ⁻¹ ∈ normLeOneSubring Ω := by rw [mem_normLeOneSubring, norm_inv, hζ, inv_one]
    have e : connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w) =
        (⟨ζ⁻¹, hζi⟩ : normLeOneSubring Ω) • (ζ • connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w)) := by
      change _ = (ζ⁻¹ : Ω) • (ζ • connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w))
      rw [smul_smul, inv_mul_cancel₀ hζ0, one_smul]
    have hin' : ζ • connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w) ∈
        Submodule.span (normLeOneSubring Ω) (galoisActCoord K σ '' (Gen0 : Set (Fin q → Ω))) := by
      have e2 : (ζ • connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w) : Fin q → Ω) =
          fun t => ζ * connectionApply (F.valuePow (gam j) • D0 j) (B j) (galoisActCoord K σ w) t := rfl
      rw [e2]; exact hin
    rw [e]
    refine gradedProjection_mem_span deg (c + χ j) ?_ (Submodule.smul_mem _ _ hin')
    rintro _ ⟨w', hw', rfl⟩
    exact m1' σ hσ w' hw' _
  obtain ⟨P, hP, hPspan⟩ := exists_isUnit_det_rows_span_normLeOneSubring G2 hspanΩ
  have hrow : ∀ i, P i ∈ Submodule.span (normLeOneSubring Ω) (G2 : Set (Fin q → Ω)) := fun i => by
    rw [← hPspan]; exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨P, hP, ?_, ?_, ?_⟩
  ·
    intro τ hτ P' hP'
    refine isIntegralMatrix_mul_inv_of_rows_mem_span P P' hP fun i => ?_
    rw [hPspan]
    have hin := mem_span_galoisActCoord_image_of_continuousExtensionMapsTo hs hτ G2 m2 (hrow i) (fun t => hP' i t)
    refine (Submodule.span_le.mpr ?_) hin
    rintro _ ⟨g, hg, rfl⟩
    have hg' : g ∈ S2 := by rw [← hG2]; exact hg
    obtain ⟨⟨c, v⟩, ⟨-, w, hw, σ, hσ, rfl⟩, rfl⟩ := hg'
    simp only
    rw [galoisActCoord_gradedProjection, galoisActCoord_galoisActCoord σ τ (hKa w hw)]
    exact m1' _ (mul_mem_decompositionGroup hσ hτ) w hw c
  ·
    intro c
    refine isIntegralMatrix_mul_inv_of_rows_mem_span P _ hP fun i => ?_
    have e : (P * Matrix.diagonal (fun l => if deg l = c then (1 : Ω) else 0)) i = gradedProjection deg c (P i) := by
      funext t; simp [Matrix.mul_diagonal, gradedProjection]
    rw [e, hPspan]
    refine gradedProjection_mem_span deg c (fun g hg => ?_) (hrow i)
    have hg' : g ∈ S2 := by rw [← hG2]; exact hg
    obtain ⟨⟨c', v⟩, ⟨-, w, hw, σ, hσ, rfl⟩, rfl⟩ := hg'
    simp only
    rw [gradedProjection_gradedProjection]
    split_ifs with hcc
    · subst hcc; exact m1' σ hσ w hw c
    · exact Submodule.zero_mem _
  · intro j
    refine isIntegralMatrix_gauge_of_span_connectionStable _ _ P hP fun v hv => ?_
    rw [hPspan] at hv ⊢
    exact hst2 j v hv

end Foliation.AllRanks.Local.TerminalCase
