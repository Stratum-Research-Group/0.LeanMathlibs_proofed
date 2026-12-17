import Foliation.AllRanks.Local.TerminalCase.Statement.FrameAndLattices
import Foliation.AllRanks.Local.Splitting.TraceLatticeChange
import Foliation.Curves.Local.NormalModule.NearIdentityBasisChange
import Foliation.Curves.Local.ThickTowers.PhiBounds
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Statement Matrix Finset

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isIntegralMatrix_mul {m n p : Type} [Fintype n] {A : Matrix m n Ω} {B : Matrix n p Ω} (hA : IsIntegralMatrix A)
    (hB : IsIntegralMatrix B) : IsIntegralMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun l _ => ?_)
  rw [norm_mul]; exact mul_le_one₀ (hA i l) (norm_nonneg _) (hB l j)

theorem isIntegralMatrix_add {m n : Type} {A B : Matrix m n Ω} (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) : IsIntegralMatrix (A + B) :=
  fun i j => le_trans (IsUltrametricDist.norm_add_le_max _ _) (_root_.max_le (hA i j) (hB i j))

theorem norm_deriv_le_of_phi_nonneg {θ : Derivation k Ω Ω} (h0 : 0 ≤ derivationOrder θ) (h : Ω) : ‖θ h‖ ≤ ‖h‖ := by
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

theorem isIntegralMatrix_entrywiseDeriv {m n : Type} {θ : Derivation k Ω Ω} (h0 : 0 ≤ derivationOrder θ) {A : Matrix m n Ω} (hA : IsIntegralMatrix A) :
    IsIntegralMatrix (entrywiseDeriv θ A) := fun i j => (norm_deriv_le_of_phi_nonneg h0 _).trans (hA i j)

theorem isIntegralMatrix_gaugeTransform_of_sameLattice {q : ℕ} (D : Derivation k Ω Ω) (h0 : 0 ≤ derivationOrder D) (B P P' : Matrix (Fin q) (Fin q) Ω)
    (hP : IsUnit P.det) (h1 : IsIntegralMatrix (P' * P⁻¹)) (h2 : IsIntegralMatrix (P * P'⁻¹)) (hG : IsIntegralMatrix (gaugeTransform D B P)) :
    IsIntegralMatrix (gaugeTransform D B P') := by
  set S := P' * P⁻¹ with hSdef
  have hS : S * P = P' := by rw [hSdef, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
  have key := Splitting.gauge_factor D B P hP S
  rw [hS] at key
  have e : gaugeTransform D B P' = (entrywiseDeriv D S + S * gaugeTransform D B P) * (P * P'⁻¹) := by
    rw [← key]; unfold gaugeTransform
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  rw [e]
  exact isIntegralMatrix_mul (isIntegralMatrix_add (isIntegralMatrix_entrywiseDeriv h0 h1) (isIntegralMatrix_mul h1 hG)) h2

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_frame_xpow (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ‖F.valuePow γ‖ = Real.exp (-γ) := by
  have hv := hF.addValReal_valuePow γ hγ
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.mpr (hF.valuePow_ne_zero γ hγ)
  unfold addValReal at hv
  have hl : Real.log ‖F.valuePow γ‖ = -γ := by linarith
  rw [← hl, Real.exp_log hpos]

theorem monomialDiagonal_mul_monomialDiagonal_neg (hF : F.IsMonomialFrame) {q : ℕ} (lam : Fin q → ℝ) (hlam : ∀ i, lam i ∈ divisibleValueGroup K) :
    monomialDiagonal F (fun i => -lam i) * monomialDiagonal F lam = 1 := by
  unfold monomialDiagonal
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  rw [xpow_neg hF (hlam i), inv_mul_cancel₀ (hF.valuePow_ne_zero _ (hlam i))]

theorem monomialDiagonal_inv (hF : F.IsMonomialFrame) {q : ℕ} (lam : Fin q → ℝ) (hlam : ∀ i, lam i ∈ divisibleValueGroup K) :
    (monomialDiagonal F lam)⁻¹ = monomialDiagonal F (fun i => -lam i) :=
  Matrix.inv_eq_left_inv (monomialDiagonal_mul_monomialDiagonal_neg hF lam hlam)

theorem isUnit_det_monomialDiagonal (hF : F.IsMonomialFrame) {q : ℕ} (lam : Fin q → ℝ) (hlam : ∀ i, lam i ∈ divisibleValueGroup K) :
    IsUnit (monomialDiagonal F lam).det := by
  have h := congrArg Matrix.det (monomialDiagonal_mul_monomialDiagonal_neg hF lam hlam)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, MulZeroClass.mul_zero] at h; exact zero_ne_one h

theorem abs_sub_le_exponentSpread {q : ℕ} (lam : Fin q → ℝ) (i j : Fin q) : |lam i - lam j| ≤ exponentSpread lam := by
  unfold exponentSpread
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range (fun i => ⨆ j, |lam i - lam j|)) i)
  exact le_ciSup (Finite.bddAbove_range (fun j => |lam i - lam j|)) j

theorem exponentSpread_nonneg {q : ℕ} (lam : Fin q → ℝ) : 0 ≤ exponentSpread lam :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

theorem sameRowLattice_monomialDiagonal_one_add_mul (hF : F.IsMonomialFrame) {q : ℕ} (P T ep : Matrix (Fin q) (Fin q) Ω) (lam : Fin q → ℝ)
    (hlam : ∀ i, lam i ∈ divisibleValueGroup K) (hdl : SameRowLattice P (monomialDiagonal F lam * T))
    (hep : ∀ i j, ((exponentSpread lam + 1 : ℝ) : EReal) < addVal (ep i j)) :
    SameRowLattice P (monomialDiagonal F lam * ((1 + ep) * T)) ∧ IsUnit ((1 + ep) * T).det := by
  set X := monomialDiagonal F lam
  set Xi := monomialDiagonal F (fun i => -lam i)
  have hXiX : Xi * X = 1 := monomialDiagonal_mul_monomialDiagonal_neg hF lam hlam
  set E := X * ep * Xi with hE
  have hEij : ∀ i j, E i j = F.valuePow (lam i) * ep i j * F.valuePow (-lam j) := by
    intro i j
    simp [hE, X, Xi, monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hEs : ∀ i j, ‖E i j‖ < 1 := by
    intro i j
    rw [hEij, norm_mul, norm_mul, norm_frame_xpow hF (hlam i), norm_frame_xpow hF (neg_mem (hlam j))]
    have h1 : ‖ep i j‖ < Real.exp (-(exponentSpread lam + 1)) := coe_lt_nu_iff_norm_lt.1 (hep i j)
    have h2 := abs_sub_le_exponentSpread lam i j
    have h3 : Real.exp (-lam i) * ‖ep i j‖ * Real.exp (- -lam j) ≤
        Real.exp (-lam i) * Real.exp (-(exponentSpread lam + 1)) * Real.exp (- -lam j) := by gcongr
    refine lt_of_le_of_lt h3 ?_
    rw [← Real.exp_add, ← Real.exp_add]
    have := (abs_le.1 h2).1
    exact (Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero
  have hEnu : 0 < Curves.Local.NormalModule.minEntryVal E := by
    have := (Curves.Local.NormalModule.lt_minEntryVal_iff (A := E) (c := 0)).2 fun i j => by
      rw [coe_lt_nu_iff_norm_lt, neg_zero, Real.exp_zero]; exact hEs i j
    simpa using this
  obtain ⟨hdet1, hinv1⟩ := Foliation.Curves.Local.NormalModule.norm_det_one_add_eq_one_and_norm_inv_le_one hEnu
  have hUE : IsUnit (1 + E).det := Foliation.Curves.Local.NormalModule.isUnit_det_one_add hEnu
  have hIE : IsIntegralMatrix (1 + E) := by
    intro i j
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (_root_.max_le ?_ (hEs i j).le)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hIEi : IsIntegralMatrix (1 + E)⁻¹ := hinv1
  have key : X * ((1 + ep) * T) = (1 + E) * (X * T) := by
    have : (1 + E) * (X * T) = X * T + X * ep * (Xi * X) * T := by
      rw [hE]; noncomm_ring
    rw [this, hXiX]; noncomm_ring
  obtain ⟨hu, hi1, hi2⟩ := hdl
  have hepnu : 0 < Curves.Local.NormalModule.minEntryVal ep := by
    have := (Curves.Local.NormalModule.lt_minEntryVal_iff (A := ep) (c := 0)).2 fun i j => by
      refine lt_of_le_of_lt ?_ (hep i j)
      exact EReal.coe_le_coe_iff.2 (by linarith [exponentSpread_nonneg lam])
    simpa using this
  have hT : IsUnit T.det := by
    rw [Matrix.det_mul] at hu; exact isUnit_of_mul_isUnit_right hu
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [key, Matrix.det_mul]; exact hUE.mul hu
  · rw [key, Matrix.mul_assoc]; exact isIntegralMatrix_mul hIE hi1
  · rw [key, Matrix.mul_inv_rev, ← Matrix.mul_assoc]; exact isIntegralMatrix_mul hi2 hIEi
  · rw [Matrix.det_mul]; exact (Foliation.Curves.Local.NormalModule.isUnit_det_one_add hepnu).mul hT

theorem entrywiseDeriv_diagonal {q : ℕ} (D : Derivation k Ω Ω) (f : Fin q → Ω) :
    entrywiseDeriv D (Matrix.diagonal f) = Matrix.diagonal (fun i => D (f i)) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [entrywiseDeriv]
  · simp [entrywiseDeriv, Matrix.diagonal_apply_ne _ h]

theorem gaugeTransform_monomialDiagonal_mul (hF : F.IsMonomialFrame) {q : ℕ} (lam : Fin q → ℝ) (hlam : ∀ i, lam i ∈ divisibleValueGroup K)
    (D : Derivation k Ω Ω) (B Q : Matrix (Fin q) (Fin q) Ω) (hQ : IsUnit Q.det) (i j : Fin q) :
    gaugeTransform D B (monomialDiagonal F lam * Q) i j = F.valuePow (lam i - lam j) * gaugeTransform D B Q i j +
      if i = j then D (F.valuePow (lam i)) / F.valuePow (lam i) else 0 := by
  set X := monomialDiagonal F lam
  set Xi := monomialDiagonal F (fun i => -lam i)
  have hXinv : X⁻¹ = Xi := monomialDiagonal_inv hF lam hlam
  have e : gaugeTransform D B (X * Q) = entrywiseDeriv D X * Xi + X * gaugeTransform D B Q * Xi := by
    unfold gaugeTransform
    rw [Matrix.mul_inv_rev, hXinv, Splitting.entrywiseDeriv_mul_leibniz]
    have hQQ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
    calc (entrywiseDeriv D X * Q + X * entrywiseDeriv D Q + X * Q * B) * (Q⁻¹ * Xi)
        = entrywiseDeriv D X * (Q * Q⁻¹) * Xi + X * ((entrywiseDeriv D Q + Q * B) * Q⁻¹) * Xi := by noncomm_ring
      _ = entrywiseDeriv D X * Xi + X * ((entrywiseDeriv D Q + Q * B) * Q⁻¹) * Xi := by rw [hQQ, Matrix.mul_one]
  rw [e, Matrix.add_apply]
  have e1 : (entrywiseDeriv D X * Xi) i j = if i = j then D (F.valuePow (lam i)) / F.valuePow (lam i) else 0 := by
    simp only [X, Xi, monomialDiagonal, entrywiseDeriv_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · rw [xpow_neg hF (hlam i), div_eq_mul_inv]
    · rfl
  have e2 : (X * gaugeTransform D B Q * Xi) i j = F.valuePow (lam i - lam j) * gaugeTransform D B Q i j := by
    simp only [X, Xi, monomialDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [sub_eq_add_neg, hF.valuePow_add _ (hlam i) _ (neg_mem (hlam j))]; ring
  rw [e1, e2, add_comm]

theorem deriv_xpow_of_logDeriv_coords [CharZero Ω] (hF : F.IsMonomialFrame) (Dp : Derivation k Ω Ω) (abar : Fin F.valueRank → Ω)
    (hx : ∀ i, Dp (F.valueCoord i) = abar i * F.valueCoord i) (cq : Fin F.valueRank → ℚ) :
    Dp (F.valuePow (∑ j, (cq j : ℝ) * addValReal (F.valueCoord j))) =
      (∑ j, (cq j : Ω) * abar j) * F.valuePow (∑ j, (cq j : ℝ) * addValReal (F.valueCoord j)) := by
  let Q : ℝ → Ω → Prop := fun a β => a ∈ divisibleValueGroup K ∧ Dp (F.valuePow a) = β * F.valuePow a
  have Qadd : ∀ a b α β, Q a α → Q b β → Q (a + b) (α + β) := by
    rintro a b α β ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨add_mem ha hb, ?_⟩
    rw [hF.valuePow_add a ha b hb, Derivation.leibniz, ea, eb, smul_eq_mul, smul_eq_mul]; ring
  have Qneg : ∀ a α, Q a α → Q (-a) (-α) := by
    rintro a α ⟨ha, ea⟩
    refine ⟨neg_mem ha, ?_⟩
    have hne := hF.valuePow_ne_zero a ha
    rw [xpow_neg hF ha, Derivation.leibniz_inv, ea, smul_eq_mul]
    field_simp
  have Q0 : Q 0 0 := by
    refine ⟨zero_mem _, ?_⟩
    rw [xpow_zero hF, Derivation.map_one_eq_zero, MulZeroClass.zero_mul]
  have Qz : ∀ a α, Q a α → ∀ n : ℤ, Q (n • a) ((n : Ω) * α) := by
    intro a α hQa n
    induction n using Int.induction_on with
    | zero => simpa using Q0
    | succ n ih =>
      have h := Qadd _ _ _ _ ih hQa
      have e1 : ((n : ℤ) + 1) • a = (n : ℤ) • a + a := by rw [add_smul, one_smul]
      have e2 : ((((n : ℤ) + 1 : ℤ)) : Ω) * α = (((n : ℤ) : ℤ) : Ω) * α + α := by push_cast; ring
      rw [e1, e2]; exact h
    | pred n ih =>
      have h := Qadd _ _ _ _ ih (Qneg _ _ hQa)
      have e1 : (-(n : ℤ) - 1) • a = (-(n : ℤ)) • a + -a := by rw [sub_smul, one_smul, sub_eq_add_neg]
      have e2 : (((-(n : ℤ) - 1 : ℤ)) : Ω) * α = (((-(n : ℤ)) : ℤ) : Ω) * α + -α := by push_cast; ring
      rw [e1, e2]; exact h
  have Qdiv : ∀ b β, b ∈ divisibleValueGroup K → ∀ d : ℕ, 0 < d → Q (d • b) ((d : Ω) * β) → Q b β := by
    rintro b β hb d hd ⟨-, e⟩
    refine ⟨hb, ?_⟩
    have hz := hF.valuePow_ne_zero b hb
    rw [xpow_nsmul hF hb] at e
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel] at e
    have hd0 : ((m + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hzm : F.valuePow b ^ m ≠ 0 := pow_ne_zero _ hz
    rw [nsmul_eq_mul, smul_eq_mul, pow_succ] at e
    have e' : F.valuePow b ^ m * (((m + 1 : ℕ) : Ω) * Dp (F.valuePow b)) =
        F.valuePow b ^ m * (((m + 1 : ℕ) : Ω) * (β * F.valuePow b)) := by
      linear_combination e
    have := mul_left_cancel₀ hzm e'
    exact mul_left_cancel₀ hd0 this
  have Qj : ∀ j, Q ((cq j : ℝ) * addValReal (F.valueCoord j)) ((cq j : Ω) * abar j) := by
    intro j
    have hv : addValReal (F.valueCoord j) ∈ divisibleValueGroup K := addValReal_x_mem_divisibleValueGroup hF j
    have h1 : Q (addValReal (F.valueCoord j)) (abar j) := ⟨hv, by rw [hF.valuePow_valueCoord j]; exact hx j⟩
    set a := cq j
    have hb : (a : ℝ) * addValReal (F.valueCoord j) ∈ divisibleValueGroup K := by
      have := Submodule.smul_mem (divisibleValueGroup K) a hv
      rwa [Rat.smul_def] at this
    apply Qdiv _ _ hb a.den a.den_pos
    have e1 : a.den • ((a : ℝ) * addValReal (F.valueCoord j)) = (a.num : ℤ) • addValReal (F.valueCoord j) := by
      rw [nsmul_eq_mul, zsmul_eq_mul]
      have h1 : (a.den : ℝ) * (a : ℝ) = a.num := by rw [Rat.cast_def]; field_simp
      rw [← _root_.mul_assoc, h1]
    have e2 : ((a.den : ℕ) : Ω) * ((a : Ω) * abar j) = ((a.num : ℤ) : Ω) * abar j := by
      have h1 : ((a.den : ℕ) : Ω) * (a : Ω) = a.num := by
        rw [Rat.cast_def]; field_simp
      rw [← _root_.mul_assoc, h1]
    rw [e1, e2]
    exact Qz _ _ h1 a.num
  have key : ∀ s : Finset (Fin F.valueRank), Q (∑ j ∈ s, (cq j : ℝ) * addValReal (F.valueCoord j)) (∑ j ∈ s, (cq j : Ω) * abar j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using Q0
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact Qadd _ _ _ _ (Qj a) ih
  exact (key univ).2

theorem norm_ratCast_le_one (hstd : IsStandardFramedSetup K F) (c : ℚ) : ‖(c : Ω)‖ ≤ 1 := by
  have : CharZero k := hstd.1.1
  by_cases hc : c = 0
  · simp [hc]
  · rw [← map_ratCast (algebraMap k Ω) c, hstd.1.2.2.norm_algebraMap_eq_one _ (Rat.cast_ne_zero.mpr hc)]

theorem norm_logDeriv_xpow_le_one (hstd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (ha : ∀ l, ‖D (F.valueCoord l) / F.valueCoord l‖ ≤ 1)
    {g : ℝ} (hg : g ∈ divisibleValueGroup K) : ‖D (F.valuePow g) / F.valuePow g‖ ≤ 1 := by
  have : CharZero k := hstd.1.1
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF := hstd.2
  obtain ⟨cq, hcq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span g hg)
  have hg' : g = ∑ j, (cq j : ℝ) * addValReal (F.valueCoord j) := by
    rw [← hcq]; exact Finset.sum_congr rfl fun j _ => Rat.smul_def _ _
  have hx : ∀ i, D (F.valueCoord i) = D (F.valueCoord i) / F.valueCoord i * F.valueCoord i := fun i => (div_mul_cancel₀ _ (hF.valueCoord_ne_zero i)).symm
  have e := deriv_xpow_of_logDeriv_coords hF D (fun i => D (F.valueCoord i) / F.valueCoord i) hx cq
  rw [← hg'] at e
  rw [e, mul_div_assoc, div_self (hF.valuePow_ne_zero g hg), _root_.mul_one]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun l _ => ?_)
  rw [norm_mul]; exact mul_le_one₀ (norm_ratCast_le_one hstd _) (norm_nonneg _) (ha l)

theorem connectionMatricesIntegral (K : IntermediateField k Ω) (F : MonomialFrame K) (hL5 : LatticeBasisIntegral K F) : RefinedBasesIntegral K F := by
  intro hstd Ξ _ _ _ D hD fr hfr L hL Z hZ
  have hF := hstd.2
  obtain ⟨hi, -⟩ := hL5 hstd Ξ D hD (fr.scaledFrameMatrix F) hfr.scaledFrameMatrix_isLatticeBasis
  have hphi : ∀ j, 0 ≤ derivationOrder (fr.scaledFrameAnchor F j) := fun j => (hi j).2.1
  have haL : ∀ j l, ‖fr.scaledFrameAnchor F j (F.valueCoord l) / F.valueCoord l‖ ≤ 1 := fun j l => (hi j).2.2.1 l
  obtain ⟨ep₁, hep₁, hQ₁⟩ := hZ.refinedBasis₁_close_adapted
  obtain ⟨ep₂, hep₂, hQ₂⟩ := hZ.refinedBasis₂_close_adapted
  have s1 := exponentSpread_nonneg L.adaptedExponent₁
  have s2 := exponentSpread_nonneg L.adaptedExponent₂
  have hep₁' : ∀ i j, ((exponentSpread L.adaptedExponent₁ + 1 : ℝ) : EReal) < addVal (ep₁ i j) := fun i j =>
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by unfold StableLattices.exponentBound; linarith)) (hep₁ i j)
  have hep₂' : ∀ i j, ((exponentSpread L.adaptedExponent₂ + 1 : ℝ) : EReal) < addVal (ep₂ i j) := fun i j =>
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by unfold StableLattices.exponentBound; linarith)) (hep₂ i j)
  obtain ⟨h1, hu1⟩ := sameRowLattice_monomialDiagonal_one_add_mul hF L.latticeBasis₁ L.adaptedBasis₁ ep₁ L.adaptedExponent₁ hL.adaptedExponent₁_mem_divisibleValueGroup hL.latticeBasis₁_sameRowLattice_adapted hep₁'
  obtain ⟨h2, hu2⟩ := sameRowLattice_monomialDiagonal_one_add_mul hF L.latticeBasis₂ L.adaptedBasis₂ ep₂ L.adaptedExponent₂ hL.adaptedExponent₂_mem_divisibleValueGroup hL.latticeBasis₂_sameRowLattice_adapted hep₂'
  rw [← hQ₁] at h1 hu1
  rw [← hQ₂] at h2 hu2
  refine ⟨h1, h2, fun j => ⟨?_, ?_, ?_, ?_, fun g hg => norm_logDeriv_xpow_le_one hstd _ (haL j) hg⟩⟩
  · exact isIntegralMatrix_gaugeTransform_of_sameLattice _ (hphi j) _ _ _ hL.latticeBasis₁_det_isUnit h1.2.1 h1.2.2 (hL.latticeBasis₁_connection_integral j)
  · exact isIntegralMatrix_gaugeTransform_of_sameLattice _ (hphi j) _ _ _ hL.latticeBasis₂_det_isUnit h2.2.1 h2.2.2 (hL.latticeBasis₂_connection_integral j)
  · intro i q
    rw [gaugeTransform_monomialDiagonal_mul hF L.adaptedExponent₁ hL.adaptedExponent₁_mem_divisibleValueGroup _ _ _ hu1]; rfl
  · intro i q
    rw [gaugeTransform_monomialDiagonal_mul hF L.adaptedExponent₂ hL.adaptedExponent₂_mem_divisibleValueGroup _ _ _ hu2]; rfl

end Foliation.AllRanks.Local.TerminalCase
