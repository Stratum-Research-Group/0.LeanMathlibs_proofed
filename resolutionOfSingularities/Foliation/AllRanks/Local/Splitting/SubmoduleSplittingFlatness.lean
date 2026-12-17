import Foliation.AllRanks.Local.Splitting.StarConditionCriterion
import Foliation.AllRanks.Local.SplittingOperator.SylvesterOperatorProperties

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_lt_of_lt_nu {a : Ω} {c : ℝ} (h : (c : EReal) < addVal a) : ‖a‖ < Real.exp (-c) := by
  by_cases ha : a = 0
  · rw [ha, norm_zero]; exact Real.exp_pos _
  · rw [nu_eq_addValReal ha, EReal.coe_lt_coe_iff, addValReal] at h
    have hp : 0 < ‖a‖ := norm_pos_iff.2 ha
    calc ‖a‖ = Real.exp (Real.log ‖a‖) := (Real.exp_log hp).symm
      _ < Real.exp (-c) := Real.exp_lt_exp.2 (by linarith)

theorem norm_sum_lt_one_of_forall_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem phi_add_le' (θ : Derivation k Ω Ω) {h : Ω} (hh : h ≠ 0) : derivationOrder θ + addVal h ≤ addVal (θ h) := by
  have h1 : derivationOrder θ ≤ addVal (θ h) - addVal h := by
    unfold derivationOrder; exact iInf₂_le h hh
  rw [Curves.Local.NormalModule.nu_eq_neg_log_norm hh] at h1 ⊢
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 h1

theorem nu_apply_gt_of_isAdmissibleLevel {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {D : Derivation k Ω Ω} {s : ℝ}
    (hlev : IsAdmissibleLevel F D s) (h : Ω) (hh : h ≠ 0) : (s : EReal) + addVal h < addVal (D h) := by
  rcases hlev.2.2 with hlt | ⟨heq, hlt0⟩
  · have h1 := phi_add_le' D hh
    rw [nu_eq_addValReal hh] at h1 ⊢
    exact lt_of_lt_of_le (EReal.add_lt_add_right_coe hlt _) h1
  · have := strictValuationGrowth K F hStd D hlev.1 hlt0 h hh
    rwa [← heq] at this

theorem offDiagBlocks_eq_zero_of_valuation {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (s : ℝ)
    (hlev : IsAdmissibleLevel F D s) {d₁ d₂ ρ : ℕ} (G₁ : Matrix (Fin d₁) (Fin d₁) Ω) (G₂ : Matrix (Fin d₂) (Fin d₂) Ω)
    (h1 : IsIntegralMatrix (F.valuePow (-s) • G₁)) (h2 : IsIntegralMatrix (F.valuePow (-s) • G₂))
    (hS12 : ResidualSylvesterInjective (F.valuePow (-s) • G₁) (F.valuePow (-s) • G₂)) (hS21 : ResidualSylvesterInjective (F.valuePow (-s) • G₂) (F.valuePow (-s) • G₁))
    (Q₁₂ : Fin ρ → Matrix (Fin d₁) (Fin d₂) Ω) (Q₂₁ : Fin ρ → Matrix (Fin d₂) (Fin d₁) Ω)
    (c : Fin ρ → Fin ρ → Ω) (hc : ∀ j l, (s : EReal) < addVal (c j l))
    (h21 : ∀ j, entrywiseDeriv D (Q₂₁ j) + Q₂₁ j * G₁ - G₂ * Q₂₁ j = ∑ l, c j l • Q₂₁ l)
    (h12 : ∀ j, entrywiseDeriv D (Q₁₂ j) + Q₁₂ j * G₂ - G₁ * Q₁₂ j = ∑ l, c j l • Q₁₂ l) :
    ∀ j, Q₁₂ j = 0 ∧ Q₂₁ j = 0 := by
  classical
  have hx : ‖F.valuePow (-s)‖ = Real.exp s := by
    rw [Curves.Local.Derivations.norm_xpow_eq_exp_neg hStd.2 (Submodule.neg_mem _ hlev.2.1), neg_neg]
  have hxc : ∀ j l, ‖F.valuePow (-s) * c j l‖ < 1 := fun j l => by
    rw [norm_mul, hx]
    calc Real.exp s * ‖c j l‖ < Real.exp s * Real.exp (-s) :=
          mul_lt_mul_of_pos_left (norm_lt_of_lt_nu (hc j l)) (Real.exp_pos s)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let f : (Fin ρ × Fin d₂ × Fin d₁) ⊕ (Fin ρ × Fin d₁ × Fin d₂) → ℝ :=
    Sum.elim (fun t => ‖Q₂₁ t.1 t.2.1 t.2.2‖) (fun t => ‖Q₁₂ t.1 t.2.1 t.2.2‖)
  by_contra hne
  push Not at hne
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, 0 < f t₀ := by
    obtain ⟨j, hj⟩ := hne
    by_cases h0 : Q₁₂ j = 0
    · have := hj h0
      obtain ⟨a, b, hab⟩ : ∃ a b, Q₂₁ j a b ≠ 0 := by
        by_contra hcon; push Not at hcon; exact this (Matrix.ext hcon)
      exact ⟨Sum.inl (j, a, b), norm_pos_iff.2 hab⟩
    · obtain ⟨a, b, hab⟩ : ∃ a b, Q₁₂ j a b ≠ 0 := by
        by_contra hcon; push Not at hcon; exact h0 (Matrix.ext hcon)
      exact ⟨Sum.inr (j, a, b), norm_pos_iff.2 hab⟩
  have : Nonempty ((Fin ρ × Fin d₂ × Fin d₁) ⊕ (Fin ρ × Fin d₁ × Fin d₂)) := ⟨t₀⟩
  obtain ⟨tm, htm⟩ := Finite.exists_max f
  have hμ : 0 < f tm := lt_of_lt_of_le ht₀ (htm t₀)

  have key : ∀ {e₁ e₂ : ℕ} (Q : Fin ρ → Matrix (Fin e₂) (Fin e₁) Ω) (j : Fin ρ) (a : Fin e₂) (b : Fin e₁),
      0 < ‖Q j a b‖ → (∀ l a' b', ‖Q l a' b'‖ ≤ ‖Q j a b‖) → ∀ (H₁ : Matrix (Fin e₁) (Fin e₁) Ω)
      (H₂ : Matrix (Fin e₂) (Fin e₂) Ω), IsIntegralMatrix (F.valuePow (-s) • H₁) → IsIntegralMatrix (F.valuePow (-s) • H₂) →
      ResidualSylvesterInjective (F.valuePow (-s) • H₁) (F.valuePow (-s) • H₂) →
      (∀ j, entrywiseDeriv D (Q j) + Q j * H₁ - H₂ * Q j = ∑ l, c j l • Q l) → False := by
    intro e₁ e₂ Q j a b hpos hmax H₁ H₂ hH1 hH2 hSy hQ
    have hz : Q j a b ≠ 0 := norm_pos_iff.1 hpos
    set κ := (Q j a b)⁻¹ with hκ
    have hκ0 : κ ≠ 0 := inv_ne_zero hz
    have hint : ∀ l, IsIntegralMatrix (κ • Q l) := fun l a' b' => by
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hκ, norm_inv]
      rw [inv_mul_le_iff₀ hpos, _root_.mul_one]; exact hmax l a' b'
    have hnot : ¬ IsSmallMatrix (κ • Q j) := fun h => by
      have := h a b
      rw [Matrix.smul_apply, smul_eq_mul, hκ, inv_mul_cancel₀ hz, norm_one] at this
      exact lt_irrefl _ this
    have hiso := (twistedSylvesterOp_isometry K F hStd D s hlev e₁ e₂ _ _ hH1 hH2 hSy (Q j) κ hκ0).2
    apply hnot
    rw [← hiso]
    have e : F.valuePow (-s) • entrywiseDeriv D (Q j) + Q j * (F.valuePow (-s) • H₁) - (F.valuePow (-s) • H₂) * Q j =
        ∑ l, (F.valuePow (-s) * c j l) • Q l := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_sub, hQ j, Finset.smul_sum]
      simp only [smul_smul]
    rw [e, Finset.smul_sum]
    intro a' b'
    rw [Matrix.sum_apply]
    refine norm_sum_lt_one_of_forall_lt_one _ _ fun l _ => ?_
    rw [smul_comm, Matrix.smul_apply, smul_eq_mul, norm_mul]
    calc ‖F.valuePow (-s) * c j l‖ * ‖(κ • Q l) a' b'‖ ≤ ‖F.valuePow (-s) * c j l‖ * 1 :=
          mul_le_mul_of_nonneg_left (hint l a' b') (norm_nonneg _)
      _ < 1 := by rw [_root_.mul_one]; exact hxc j l
  rcases tm with ⟨j, a, b⟩ | ⟨j, a, b⟩
  · refine key Q₂₁ j a b hμ (fun l a' b' => htm (Sum.inl (l, a', b'))) G₁ G₂ h1 h2 hS12 h21
  · refine key Q₁₂ j a b hμ (fun l a' b' => htm (Sum.inr (l, a', b'))) G₂ G₁ h2 h1 hS21 h12

theorem hat_hat_apply (A : AlgebroidData k Ω) (X Y : Fin A.ρ → Ω) (h : Ω) :
    A.anchor X (A.anchor Y h) = ∑ a, ∑ b, (X a * Y b * A.basisAnchor a (A.basisAnchor b h) + X a * A.basisAnchor a (Y b) * A.basisAnchor b h) := by
  rw [anchor_apply_eq_sum, anchor_apply_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem hat_brk_commutator {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (X Y : Fin A.ρ → Ω) (h : Ω) :
    A.anchor X (A.anchor Y h) - A.anchor Y (A.anchor X h) = A.anchor (A.bracket X Y) h := by
  have hb : ∀ a b, ∑ m, A.structConst a b m * A.basisAnchor m h = A.basisAnchor a (A.basisAnchor b h) - A.basisAnchor b (A.basisAnchor a h) := fun a b => by
    have := congrArg (fun θ : Derivation k Ω Ω => θ h) (hA.basisAnchor_bracket a b)
    simp only [Derivation.commutator_apply] at this
    rw [this]
    exact (anchor_apply_eq_sum A (fun m => A.structConst a b m) h).symm
  have e1 := hat_hat_apply A X Y h
  have e2 : A.anchor Y (A.anchor X h) = (∑ a, ∑ b, X a * Y b * A.basisAnchor b (A.basisAnchor a h)) +
      ∑ a, ∑ b, Y b * A.basisAnchor b (X a) * A.basisAnchor a h := by
    rw [hat_hat_apply, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have e3 : A.anchor (A.bracket X Y) h = (∑ a, ∑ b, X a * Y b * (A.basisAnchor a (A.basisAnchor b h) - A.basisAnchor b (A.basisAnchor a h))) +
      (∑ a, ∑ b, X a * A.basisAnchor a (Y b) * A.basisAnchor b h) - ∑ a, ∑ b, Y b * A.basisAnchor b (X a) * A.basisAnchor a h := by
    rw [anchor_apply_eq_sum]
    simp only [AlgebroidData.bracket, _root_.add_mul, _root_.sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, anchor_apply_eq_sum,
      Finset.sum_mul]
    congr 1
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← hb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · rw [Finset.sum_comm]
  rw [e1, e2, e3]
  simp only [Finset.sum_add_distrib, _root_.mul_sub, Finset.sum_sub_distrib]
  ring

theorem entrywiseDeriv_hat (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) {m n : Type} (M : Matrix m n Ω) :
    entrywiseDeriv (A.anchor X) M = ∑ a, X a • entrywiseDeriv (A.basisAnchor a) M := by
  ext i j; simp [entrywiseDeriv, anchor_apply_eq_sum, Matrix.sum_apply]

theorem entrywiseDeriv_connMatrixAt (D : Derivation k Ω Ω) {A : AlgebroidData k Ω} (M : AlgebroidModule A) (Y : Fin A.ρ → Ω) :
    entrywiseDeriv D (M.connMatrixAt Y) = ∑ b, (D (Y b) • M.connMatrix b + Y b • entrywiseDeriv D (M.connMatrix b)) := by
  ext i j
  simp only [entrywiseDeriv, AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz,
    Matrix.add_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem flat_connMatrixAt_commutator {A : AlgebroidData k Ω} {M : AlgebroidModule A} (hF : M.IsFlat) (X Y : Fin A.ρ → Ω) :
    entrywiseDeriv (A.anchor X) (M.connMatrixAt Y) - entrywiseDeriv (A.anchor Y) (M.connMatrixAt X) + M.connMatrixAt Y * M.connMatrixAt X - M.connMatrixAt X * M.connMatrixAt Y =
      M.connMatrixAt (A.bracket X Y) := by
  have u1 : entrywiseDeriv (A.anchor X) (M.connMatrixAt Y) = (∑ b, A.anchor X (Y b) • M.connMatrix b) +
      ∑ a, ∑ b, (X a * Y b) • entrywiseDeriv (A.basisAnchor a) (M.connMatrix b) := by
    rw [entrywiseDeriv_connMatrixAt, Finset.sum_add_distrib]
    congr 1
    simp only [entrywiseDeriv_hat, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have u2 : entrywiseDeriv (A.anchor Y) (M.connMatrixAt X) = (∑ a, A.anchor Y (X a) • M.connMatrix a) +
      ∑ a, ∑ b, (X a * Y b) • entrywiseDeriv (A.basisAnchor b) (M.connMatrix a) := by
    rw [entrywiseDeriv_connMatrixAt, Finset.sum_add_distrib]
    congr 1
    simp only [entrywiseDeriv_hat, Finset.smul_sum, smul_smul]
  have u3 : M.connMatrixAt Y * M.connMatrixAt X = ∑ a, ∑ b, (X a * Y b) • (M.connMatrix b * M.connMatrix a) := by
    simp only [AlgebroidModule.connMatrixAt, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have u4 : M.connMatrixAt X * M.connMatrixAt Y = ∑ a, ∑ b, (X a * Y b) • (M.connMatrix a * M.connMatrix b) := by
    simp only [AlgebroidModule.connMatrixAt, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm]
  have r : M.connMatrixAt (A.bracket X Y) = (∑ a, ∑ b, (X a * Y b) • ∑ m, A.structConst a b m • M.connMatrix m) +
      (∑ m, A.anchor X (Y m) • M.connMatrix m) - ∑ m, A.anchor Y (X m) • M.connMatrix m := by
    simp only [AlgebroidModule.connMatrixAt, AlgebroidData.bracket, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have hf : ∀ a b, entrywiseDeriv (A.basisAnchor a) (M.connMatrix b) - entrywiseDeriv (A.basisAnchor b) (M.connMatrix a) + M.connMatrix b * M.connMatrix a - M.connMatrix a * M.connMatrix b =
      ∑ m, A.structConst a b m • M.connMatrix m := hF
  rw [u1, u2, u3, u4, r]
  simp only [← hf, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

noncomputable def gaugeTransform {ι : Type} [Fintype ι] {q : ℕ} (D : Derivation k Ω Ω) (B : Matrix (Fin q) (Fin q) Ω)
    (R : Matrix ι (Fin q) Ω) (Rinv : Matrix (Fin q) ι Ω) : Matrix ι ι Ω := (entrywiseDeriv D R + R * B) * Rinv

theorem gaugeTransform_mul {ι : Type} [Fintype ι] {q : ℕ} (D : Derivation k Ω Ω) (B : Matrix (Fin q) (Fin q) Ω)
    (R : Matrix ι (Fin q) Ω) (Rinv : Matrix (Fin q) ι Ω) (h : Rinv * R = 1) :
    gaugeTransform D B R Rinv * R = entrywiseDeriv D R + R * B := by
  rw [gaugeTransform, Matrix.mul_assoc, h, Matrix.mul_one]

theorem entrywiseDeriv_add' (D : Derivation k Ω Ω) {m n : Type} (M N : Matrix m n Ω) :
    entrywiseDeriv D (M + N) = entrywiseDeriv D M + entrywiseDeriv D N := by ext i j; simp [entrywiseDeriv]

theorem entrywiseDeriv_sub' (D : Derivation k Ω Ω) {m n : Type} (M N : Matrix m n Ω) :
    entrywiseDeriv D (M - N) = entrywiseDeriv D M - entrywiseDeriv D N := by ext i j; simp [entrywiseDeriv]

theorem entrywiseDeriv_entrywiseDeriv_comm (DX DY DXY : Derivation k Ω Ω) (hD : ∀ h, DX (DY h) - DY (DX h) = DXY h) {m n : Type}
    (M : Matrix m n Ω) : entrywiseDeriv DX (entrywiseDeriv DY M) - entrywiseDeriv DY (entrywiseDeriv DX M) = entrywiseDeriv DXY M := by
  ext i j; simp [entrywiseDeriv, hD]

theorem curvature_gaugeTransform {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} (DX DY DXY : Derivation k Ω Ω)
    (BX BY BXY : Matrix (Fin q) (Fin q) Ω) (R : Matrix ι (Fin q) Ω) (Rinv : Matrix (Fin q) ι Ω)
    (hRR : Rinv * R = 1) (hRR' : R * Rinv = 1) (hD : ∀ h, DX (DY h) - DY (DX h) = DXY h)
    (hflat : entrywiseDeriv DX BY - entrywiseDeriv DY BX + BY * BX - BX * BY = BXY) :
    entrywiseDeriv DX (gaugeTransform DY BY R Rinv) - entrywiseDeriv DY (gaugeTransform DX BX R Rinv) + gaugeTransform DY BY R Rinv * gaugeTransform DX BX R Rinv -
      gaugeTransform DX BX R Rinv * gaugeTransform DY BY R Rinv = gaugeTransform DXY BXY R Rinv := by
  set GX := gaugeTransform DX BX R Rinv with hGXdef
  set GY := gaugeTransform DY BY R Rinv with hGYdef
  have hGX : GX * R = entrywiseDeriv DX R + R * BX := gaugeTransform_mul DX BX R Rinv hRR
  have hGY : GY * R = entrywiseDeriv DY R + R * BY := gaugeTransform_mul DY BY R Rinv hRR
  have d1 : entrywiseDeriv DX GY * R = entrywiseDeriv DX (entrywiseDeriv DY R) + entrywiseDeriv DX R * BY + R * entrywiseDeriv DX BY - GY * entrywiseDeriv DX R := by
    have h1 := entrywiseDeriv_mul_rect DX GY R
    rw [hGY, entrywiseDeriv_add', entrywiseDeriv_mul_rect] at h1
    rw [eq_sub_iff_add_eq, ← h1, add_assoc]
  have d2 : entrywiseDeriv DY GX * R = entrywiseDeriv DY (entrywiseDeriv DX R) + entrywiseDeriv DY R * BX + R * entrywiseDeriv DY BX - GX * entrywiseDeriv DY R := by
    have h1 := entrywiseDeriv_mul_rect DY GX R
    rw [hGX, entrywiseDeriv_add', entrywiseDeriv_mul_rect] at h1
    rw [eq_sub_iff_add_eq, ← h1, add_assoc]
  have hc := entrywiseDeriv_entrywiseDeriv_comm DX DY DXY hD R
  have key : (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * R = gaugeTransform DXY BXY R Rinv * R := by
    rw [gaugeTransform_mul _ _ _ _ hRR]
    calc (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * R
        = entrywiseDeriv DX GY * R - entrywiseDeriv DY GX * R + GY * (GX * R) - GX * (GY * R) := by
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = (entrywiseDeriv DX (entrywiseDeriv DY R) + entrywiseDeriv DX R * BY + R * entrywiseDeriv DX BY - GY * entrywiseDeriv DX R) -
          (entrywiseDeriv DY (entrywiseDeriv DX R) + entrywiseDeriv DY R * BX + R * entrywiseDeriv DY BX - GX * entrywiseDeriv DY R) +
          GY * (entrywiseDeriv DX R + R * BX) - GX * (entrywiseDeriv DY R + R * BY) := by rw [d1, d2, hGX, hGY]
      _ = (entrywiseDeriv DX (entrywiseDeriv DY R) - entrywiseDeriv DY (entrywiseDeriv DX R)) + R * (entrywiseDeriv DX BY - entrywiseDeriv DY BX + BY * BX - BX * BY) +
          ((GY * R) * BX - (entrywiseDeriv DY R + R * BY) * BX) - ((GX * R) * BY - (entrywiseDeriv DX R + R * BX) * BY) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = entrywiseDeriv DXY R + R * BXY := by rw [hGX, hGY, hc, hflat]; abel
  calc entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY
      = (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * (R * Rinv) := by rw [hRR', Matrix.mul_one]
    _ = gaugeTransform DXY BXY R Rinv := by rw [← Matrix.mul_assoc, key, Matrix.mul_assoc, hRR', Matrix.mul_one]

theorem commutator_projector_flat {ι : Type} [Fintype ι] [DecidableEq ι] (DX DY : Derivation k Ω Ω) (J GX GY GXY : Matrix ι ι Ω)
    (hJX : entrywiseDeriv DX J = 0) (hJY : entrywiseDeriv DY J = 0) (hcomm : J * GX = GX * J)
    (hcurv : entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY = GXY) :
    entrywiseDeriv DX (J * GY - GY * J) + (J * GY - GY * J) * GX - GX * (J * GY - GY * J) = J * GXY - GXY * J := by
  have hc2 : J * entrywiseDeriv DY GX = entrywiseDeriv DY GX * J := by
    have h1 := entrywiseDeriv_mul_rect DY J GX
    have h2 := entrywiseDeriv_mul_rect DY GX J
    rw [hJY, Matrix.zero_mul, zero_add] at h1
    rw [hJY, Matrix.mul_zero, add_zero] at h2
    rw [← h1, ← h2, hcomm]
  have hd : entrywiseDeriv DX (J * GY - GY * J) = J * entrywiseDeriv DX GY - entrywiseDeriv DX GY * J := by
    rw [entrywiseDeriv_sub', entrywiseDeriv_mul_rect, entrywiseDeriv_mul_rect, hJX, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  rw [← sub_eq_zero, hd, ← hcurv]
  have : J * entrywiseDeriv DX GY - entrywiseDeriv DX GY * J + (J * GY - GY * J) * GX - GX * (J * GY - GY * J) -
      (J * (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) - (entrywiseDeriv DX GY - entrywiseDeriv DY GX + GY * GX - GX * GY) * J) =
      GY * (GX * J - J * GX) + (J * GX - GX * J) * GY + (J * entrywiseDeriv DY GX - entrywiseDeriv DY GX * J) := by noncomm_ring
  rw [this, hcomm, hc2]; simp

theorem hat_sum_smul (A : AlgebroidData k Ω) {ρ' : ℕ} (c : Fin ρ' → Ω) (Y : Fin ρ' → Fin A.ρ → Ω) :
    A.anchor (∑ l, c l • Y l) = ∑ l, c l • A.anchor (Y l) := by
  unfold AlgebroidData.anchor
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem connMatrixAt_sum_smul {A : AlgebroidData k Ω} (M : AlgebroidModule A) {ρ' : ℕ} (c : Fin ρ' → Ω) (Y : Fin ρ' → Fin A.ρ → Ω) :
    M.connMatrixAt (∑ l, c l • Y l) = ∑ l, c l • M.connMatrixAt (Y l) := by
  unfold AlgebroidModule.connMatrixAt
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem entrywiseDeriv_sum_smul {ρ' : ℕ} (c : Fin ρ' → Ω) (D : Fin ρ' → Derivation k Ω Ω) {m n : Type} (M : Matrix m n Ω) :
    entrywiseDeriv (∑ l, c l • D l) M = ∑ l, c l • entrywiseDeriv (D l) M := by
  ext i j
  simp only [entrywiseDeriv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  show (Derivation.coeFnAddMonoidHom (∑ l, c l • D l)) (M i j) = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem gaugeTransform_sum_smul {ι : Type} [Fintype ι] {A : AlgebroidData k Ω} (M : AlgebroidModule A) (R : Matrix ι (Fin M.rank) Ω)
    (Rinv : Matrix (Fin M.rank) ι Ω) {ρ' : ℕ} (c : Fin ρ' → Ω) (Y : Fin ρ' → Fin A.ρ → Ω) :
    gaugeTransform (A.anchor (∑ l, c l • Y l)) (M.connMatrixAt (∑ l, c l • Y l)) R Rinv =
                  ∑ l, c l • gaugeTransform (A.anchor (Y l)) (M.connMatrixAt (Y l)) R Rinv := by
  simp only [gaugeTransform, hat_sum_smul, connMatrixAt_sum_smul, entrywiseDeriv_sum_smul, Matrix.mul_sum, Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add,
    Matrix.sum_mul, Matrix.smul_mul]

end Foliation.AllRanks.Local.Splitting
