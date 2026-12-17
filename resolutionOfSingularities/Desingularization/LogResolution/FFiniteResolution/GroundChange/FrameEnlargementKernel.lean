import Desingularization.LogResolution.FFiniteResolution.GroundChange.SubstAtYZero
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField Pf]
  [IsUltrametricDist Pf] [CompleteSpace Pf] [Field κ]

lemma memSpanRestrictedMultipliers_of_one_sub_mul {r k : ℕ} {g : Fin k → MvPowerSeries (Fin r) E} (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i))
    {n G : MvPowerSeries (Fin r) E} (hn : Desingularization.NonarchimedeanAnalysis.IsRestricted n) (hn2 : Desingularization.NonarchimedeanAnalysis.supNorm n ≤ 1 / 2) (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (h : MemSpanRestrictedMultipliers g ((1 - n) * G)) : MemSpanRestrictedMultipliers g G := by
  have key : ∀ N : ℕ, MemSpanRestrictedMultipliers g (G - n ^ (N + 1) * G) := by
    intro N
    induction N with
    | zero => convert h using 1; ring
    | succ N ih =>
      have := memSpanRestrictedMultipliers_add ih (memSpanRestrictedMultipliers_mul (n ^ (N + 1)) (isRestricted_pow hn _) h)
      convert this using 1; ring
  refine memSpanRestrictedMultipliers_of_forall_supNorm_sub_le hg hG fun δ hδ => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ / (Desingularization.NonarchimedeanAnalysis.supNorm G + 1) :=
    exists_pow_lt_of_lt_one (div_pos hδ (by linarith [supNorm_nonneg G])) (by norm_num)
  refine ⟨_, key N, ?_⟩
  rw [sub_sub_cancel]
  have h1 := supNorm_mul_le (isRestricted_pow hn (N + 1)) hG
  have h2 := supNorm_pow_succ_le hn (by linarith) N
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm n ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    (pow_le_pow_left₀ (supNorm_nonneg n) hn2 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N))
  have h4 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := supNorm_nonneg G
  rw [lt_div_iff₀ (by linarith)] at hN
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (h2.trans h3) h4]

variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma memSpanRestrictedMultipliers_sum_sub_rename_sum (h : FrameEnlargement F ι x F' x' e e1 ψ) {ι' : Type} [Fintype ι'] (c : ι' → E) (j : ι' → Fin F'.m ⊕ Fin F'.M1) :
    MemSpanRestrictedMultipliers (idealGenerators F') (∑ i, C (c i) * restrictYZero (frameLinearForms F'.M F'.a (j i)) - rename e (∑ i, C (c i) * substAtYZero F (ψ (j i)))) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine memSpanRestrictedMultipliers_sum _ _ fun i _ => ?_
  have := memSpanRestrictedMultipliers_mul (C (c i)) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_frameLinearForms_sub_rename h (j i)))
  rw [map_mul, rename_C]
  convert this using 1
  unfold substAtYZero; ring

lemma memSpanRestrictedMultipliers_rename_of_evalFrame_eq_zero (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ = ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {ε₀ : MvPowerSeries (Fin F.m) E} (hε : Desingularization.NonarchimedeanAnalysis.IsRestricted ε₀) (hε1 : evalFrame ι x ε₀ = 1)
    (hεG : ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → F.MemIdealRelationsAtZeroWithUnit (ε₀ * G)) {ι' : Type} [Fintype ι'] (c : ι' → E)
    (j : ι' → Fin F'.m ⊕ Fin F'.M1) {P : MvPowerSeries (Fin F.m) E} (hP : Desingularization.NonarchimedeanAnalysis.IsRestricted P)
    (hPε : ∀ I, ‖coeff I (ε₀ - P)‖ ≤ 1 / 2) (hL : MemSpanRestrictedMultipliers (idealGenerators F) (P - ∑ i, C (c i) * substAtYZero F (ψ (j i))))
    {G : MvPowerSeries (Fin F.m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hG0 : evalFrame ι x G = 0) : MemSpanRestrictedMultipliers (idealGenerators F') (rename e G) := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  choose b hb using fun i => exists_restrictYZero_frameLinearForms_eq_linear F'.M F'.a (j i)
  set z : Fin F'.m := ⟨0, F'.m_pos⟩
  set β : Fin F'.m → E := fun l => (if l = z then 1 else 0) - ∑ i, c i * b i l with hβ
  set lam : MvPowerSeries (Fin F'.m) E := ∑ i, C (c i) * restrictYZero (frameLinearForms F'.M F'.a (j i)) with hlam
  have hXz : (frameCoord z : MvPowerSeries (Fin F'.m) E) = 1 := by simp [frameCoord, z]
  have hform : ∑ l, C (β l) * (frameCoord l : MvPowerSeries (Fin F'.m) E) = 1 - lam := by
    simp only [hβ, map_sub, sub_mul, Finset.sum_sub_distrib, hlam, hb, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
    congr 1
    · rw [Finset.sum_eq_single z]
      · simp [hXz]
      · intro l _ hl; simp [hl]
      · simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlamR : Desingularization.NonarchimedeanAnalysis.IsRestricted lam := isRestricted_sum _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _)
  have hev : evalFrame ι x' lam = evalFrame ι x P := by
    have e1' : evalFrame ι x' lam = ∑ i, ι (c i) * evalPolynomialAtGenerators F ι x (ψ (j i)) := by
      rw [hlam, evalFrame_sum hι' h.fv.2.1 _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalFrame_mul hι' h.fv.2.1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _), evalFrame_C]
      exact congrArg _ (h.val (j i))
    have e2 := evalFrame_eq_zero_of_memSpanRestrictedMultipliers F ι x hι' hfv h0 hL
    rw [evalFrame_sub hι' hfv.2.1 hP (isRestricted_sum_C_mul_substAtYZero F _ _), evalFrame_sum_C_mul_substAtYZero F ι x hι' hfv.2.1, sub_eq_zero] at e2
    rw [e1', e2]
  have hβle : ∀ l, ‖β l‖ ≤ 1 / 2 := fun l => by
    refine (h.fv.2.2 β l).trans ?_
    rw [← evalFrame_sum_C_mul_frameCoord ι x' F'.m_pos hι' h.fv.2.1 h.fv.1, hform, evalFrame_sub hι' h.fv.2.1 isRestricted_one hlamR, evalFrame_one, hev,
      ← hε1, ← evalFrame_sub hι' hfv.2.1 hε hP]
    exact (norm_evalFrame_le_supNorm hι' hfv.2.1 (isRestricted_sub hε hP)).trans (supNorm_le_of_forall_norm_coeff_le hPε)
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (1 - lam) ≤ 1 / 2 := hform ▸ supNorm_sum_C_mul_frameCoord_le β (by norm_num) hβle
  have hs2 : Desingularization.NonarchimedeanAnalysis.supNorm (rename e (ε₀ - P)) ≤ 1 / 2 := supNorm_rename_le e (by norm_num) hPε
  have hr1 : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 - lam) := isRestricted_sub isRestricted_one hlamR
  have hr2 : Desingularization.NonarchimedeanAnalysis.IsRestricted (rename e (ε₀ - P)) := isRestricted_rename e (isRestricted_sub hε hP)
  refine memSpanRestrictedMultipliers_of_one_sub_mul (isRestricted_idealGenerators F') (isRestricted_sub hr1 hr2) ((supNorm_sub_le hr1 hr2).trans (max_le hs1 hs2))
    (isRestricted_rename e hG) ?_
  have g1 := (memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename h (hεG G hG hG0))
  have g2 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hG) (memSpanRestrictedMultipliers_sum_sub_rename_sum h c j)
  have g3 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hG) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename h ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F _).2 hL)))
  have := memSpanRestrictedMultipliers_sub (memSpanRestrictedMultipliers_add g1 g2) g3
  convert this using 1
  simp only [map_mul, map_sub, hlam]; ring

lemma memIdealRelationsAtZeroWithUnit_of_evalFrame_eq_zero (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ = ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (hA : ∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y)
    (hK : ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → MemSpanRestrictedMultipliers (idealGenerators F') (rename e G))
    {G : MvPowerSeries (Fin F'.m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hG0 : evalFrame ι x' G = 0) : F'.MemIdealRelationsAtZeroWithUnit G := by
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  have h0' := evalFrame_relationsAtZero_eq_zero_of_frameEnlargement h hι' hfv.2.1 h0
  have hpoly : ∀ P : MvPolynomial (Fin F'.m) E, ∃ w, Desingularization.NonarchimedeanAnalysis.IsRestricted w ∧
      MemSpanRestrictedMultipliers (idealGenerators F') ((P : MvPowerSeries (Fin F'.m) E) - rename e w) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨C a, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C a, by rw [MvPolynomial.coe_C, rename_C, sub_self]; exact memSpanRestrictedMultipliers_zero⟩
    | add P Q hP hQ =>
      obtain ⟨w, hw, g⟩ := hP
      obtain ⟨w', hw', g'⟩ := hQ
      refine ⟨w + w', isRestricted_add hw hw', ?_⟩
      convert memSpanRestrictedMultipliers_add g g' using 1
      rw [MvPolynomial.coe_add, map_add]; ring
    | mul_X P l hP =>
      obtain ⟨w, hw, g⟩ := hP
      refine ⟨w * ∑ l', C (F'.M l l') * substAtYZero F (ψ (Sum.inl l')), isRestricted_mul hw (isRestricted_sum_C_mul_substAtYZero F _ _), ?_⟩
      have g1 := memSpanRestrictedMultipliers_sum_sub_rename_sum h (fun l' => F'.M l l') (fun l' => Sum.inl l')
      rw [← frameCoord_eq_sum F' l] at g1
      have g2 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hw) (memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_X_sub_frameCoord F' l) g1)
      convert memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_mul (X l) (isRestricted_X l) g) g2 using 1
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]; ring
  rw [memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers]
  refine memSpanRestrictedMultipliers_of_forall_supNorm_sub_le (isRestricted_idealGenerators F') hG fun δ hδ => ?_
  obtain ⟨P, hP⟩ := exists_mvPolynomial_norm_coeff_sub_le hG hδ
  obtain ⟨w, hw, g⟩ := hpoly P
  have hr : Desingularization.NonarchimedeanAnalysis.IsRestricted (G - (P : MvPowerSeries (Fin F'.m) E)) := isRestricted_sub hG (isRestricted_coe P)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (G - (P : MvPowerSeries (Fin F'.m) E)) ≤ δ := supNorm_le_of_forall_norm_coeff_le fun I => by rw [map_sub]; exact hP I
  have hw' : ‖evalFrame ι x w‖ ≤ δ := by
    have e1' := evalFrame_eq_zero_of_memSpanRestrictedMultipliers F' ι x' hι' h.fv h0' g
    rw [evalFrame_sub hι' h.fv.2.1 (isRestricted_coe P) (isRestricted_rename e hw), evalFrame_rename ι e x x' h.xe, sub_eq_zero] at e1'
    have e2 := norm_evalFrame_le_supNorm hι' h.fv.2.1 hr
    rw [evalFrame_sub hι' h.fv.2.1 hG (isRestricted_coe P), hG0, zero_sub, norm_neg, e1'] at e2
    exact e2.trans hs
  obtain ⟨d, hd, hdle, hdv⟩ := hA _ (evalFrame_mem_closureAdjoinRange ι x w)
  have g2 := hK (w - d) (isRestricted_sub hw hd) (by rw [evalFrame_sub hι' hfv.2.1 hw hd, hdv, sub_self])
  refine ⟨_, memSpanRestrictedMultipliers_add g g2, ?_⟩
  have : G - ((P : MvPowerSeries (Fin F'.m) E) - rename e w + rename e (w - d)) = (G - P) + rename e d := by
    rw [map_sub]; ring
  rw [this]
  exact (supNorm_add_le hr (isRestricted_rename e hd)).trans
    (max_le hs (supNorm_rename_le e hδ.le fun I => (hdle I).trans hw'))

theorem exists_family_forall_frameEnlargement_kernel_le [CharP E p] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (hA : ∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) :
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ), ∀ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf)
      (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ), FrameEnlargement F ι x F' x' e e1 ψ →
      (∀ i, ∃ j, ψ j = Q i) → ∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x' G = 0 → F'.MemIdealRelationsAtZeroWithUnit G := by
  obtain ⟨ε₀, hε, hε1, hεG⟩ := exists_unit_mul_mem_of_evalFrame_eq_zero F ι x hι hfv hind h0
  obtain ⟨P, hP⟩ := exists_mvPolynomial_norm_coeff_sub_le hε (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ι', _, c, Q, hL⟩ := isLinearCombinationModIdeal_coe F P
  refine ⟨Fintype.card ι', Q ∘ (Fintype.equivFin ι').symm, fun F' x' e e1 ψ h hψ G hG hG0 => ?_⟩
  choose j hj using hψ
  have hQ : ∀ i, ψ (j (Fintype.equivFin ι' i)) = Q i := fun i => by rw [hj]; simp
  refine memIdealRelationsAtZeroWithUnit_of_evalFrame_eq_zero h hι hfv h0 hA (fun G' hG' hG0' => ?_) hG hG0
  exact memSpanRestrictedMultipliers_rename_of_evalFrame_eq_zero h hι hfv h0 hε hε1 hεG c (fun i => j (Fintype.equivFin ι' i)) (isRestricted_coe P)
    (fun I => by rw [map_sub]; exact hP I) (by simpa only [hQ] using hL) hG' hG0'

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
