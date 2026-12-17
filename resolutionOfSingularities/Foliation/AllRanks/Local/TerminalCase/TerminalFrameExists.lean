import Foliation.AllRanks.Local.TerminalCase.TauBasisIntegralBrackets
import Foliation.AllRanks.Local.TerminalCase.GaloisStableLatticeBasis
import Foliation.Curves.Local.NormalModule.NearIdentityBasisChange
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement TerminalCase Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nu_pos_iff_norm_lt_one (a : Ω) : (0 : EReal) < addVal a ↔ ‖a‖ < 1 := by
  by_cases ha : a = 0
  · simp [addVal, ha]
  · simp only [addVal, if_neg ha]
    rw [EReal.coe_pos]
    have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
    constructor
    · intro h
      have h1 : Real.log ‖a‖ < Real.log 1 := by rw [Real.log_one]; linarith
      exact (Real.log_lt_log_iff hp one_pos).mp h1
    · intro h
      have := Real.log_lt_log hp h
      rw [Real.log_one] at this; linarith

theorem isIntegralVector_vecMul_of_isIntegralMatrix {n : ℕ} {v : Fin n → Ω} {A : Matrix (Fin n) (Fin n) Ω} (hv : IsIntegralVector v) (hA : IsIntegralMatrix A) :
    IsIntegralVector (v ᵥ* A) := fun j => by
  simp only [Matrix.vecMul, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    (fun l _ => by rw [norm_mul]; exact mul_le_one₀ (hv l) (norm_nonneg _) (hA l j))

theorem mul_row_eq_row_vecMul {n : ℕ} (A B : Matrix (Fin n) (Fin n) Ω) (i : Fin n) : (A * B) i = A i ᵥ* B := by
  funext l; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem memRowLattice_row_of_isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) Ω} (hP : IsUnit P.det) (i : Fin n) : MemRowLattice P (P i) := by
  intro l
  rw [← mul_row_eq_row_vecMul, Matrix.mul_nonsing_inv _ hP]
  by_cases h : i = l <;> simp [Matrix.one_apply, h]

theorem isTauLatticeBasis_of_same_lattice {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) {K : IntermediateField k Ω}
    (F : MonomialFrame K) {P Q : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω} (hP : D.IsTauLatticeBasis F P) (hQ : IsUnit Q.det)
    (h1 : IsIntegralMatrix (Q * P⁻¹)) (h2 : IsIntegralMatrix (P * Q⁻¹)) : D.IsTauLatticeBasis F Q := by
  refine ⟨hQ, fun X => ?_⟩
  rw [hP.2 X]
  constructor
  · intro hX
    have e : X ᵥ* Q⁻¹ = (X ᵥ* P⁻¹) ᵥ* (P * Q⁻¹) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP.1, Matrix.one_mul]
    show IsIntegralVector _
    rw [e]; exact isIntegralVector_vecMul_of_isIntegralMatrix hX h2
  · intro hX
    have e : X ᵥ* P⁻¹ = (X ᵥ* Q⁻¹) ᵥ* (Q * P⁻¹) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mul]
    show IsIntegralVector _
    rw [e]; exact isIntegralVector_vecMul_of_isIntegralMatrix hX h1

theorem minEntryVal_pos_of_isSmallMatrix {n : ℕ} {S : Matrix (Fin n) (Fin n) Ω} (h : IsSmallMatrix S) : 0 < Curves.Local.NormalModule.minEntryVal S := by
  unfold Curves.Local.NormalModule.minEntryVal
  rw [Finset.lt_inf_iff (by simp)]
  intro q _
  exact (nu_pos_iff_norm_lt_one _).mpr (h q.1 q.2)

theorem isUnit_det_one_add_and_isIntegralMatrix_inv_of_isSmallMatrix {n : ℕ} {S : Matrix (Fin n) (Fin n) Ω} (h : IsSmallMatrix S) :
    IsUnit (1 + S).det ∧ IsIntegralMatrix (1 + S)⁻¹ := by
  have hp := minEntryVal_pos_of_isSmallMatrix h
  refine ⟨Foliation.Curves.Local.NormalModule.isUnit_det_one_add hp, fun i j => ?_⟩
  have := (Foliation.Curves.Local.NormalModule.minEntryVal_inv_one_add_nonneg hp).trans (Curves.Local.NormalModule.minEntryVal_le _ i j)
  exact (nu_nonneg_iff_norm_le_one _).mp this

theorem exists_frame_of_tauIsNorm_of_tauInvariant (K : IntermediateField k Ω) (F : MonomialFrame K) (hL1 : DerivNormIsLatticeNorm K F) (hL3 : DerivNormInvariant K F) :
    TerminalFrameExists K F := by
  intro hS Ξ _ _ D hD
  classical
  obtain ⟨-, -, -, ⟨P, hP⟩, -⟩ := hL1 hS Ξ D hD
  obtain ⟨hG, hch⟩ := hL3 hS Ξ D hD
  have h0 : ∀ i, 0 ≤ D.tauSeminorm F (P i) := fun i => (hP.2 _).mpr (memRowLattice_row_of_isUnit_det hP.1 i)

  have hGS : IsGaloisStableLattice K P := by
    intro σ hσ P' hP' i l
    have h2 : D.tauSeminorm F (P' i) = D.tauSeminorm F (P i) := hG σ hσ (P i) (P' i) (fun j => hP' i j)
    have h3 := (hP.2 (P' i)).mp (h2 ▸ h0 i)
    rw [mul_row_eq_row_vecMul]; exact h3 l
  have hGr : IsGradedLattice D.degree P := by
    refine characterStableLatticeIsGraded K F hS Ξ D.algebroid.ρ D.degree P hP.1 (fun ch => ?_)
    intro i l
    rw [mul_row_eq_row_vecMul, mul_row_eq_row_vecMul]
    have h2 := hch ch (P i)
    have h3 : (P i ᵥ* Matrix.diagonal (fun l => ((ch (Multiplicative.ofAdd (D.degree l)) : Ωˣ) : Ω))) =
        characterActionByDegree ch D.degree (P i) := by
      funext x; simp [Matrix.vecMul_diagonal, characterActionByDegree, mul_comm]
    rw [h3]
    exact (hP.2 _).mp (h2 ▸ h0 i) l

  obtain ⟨T, lam, hTu, hTK, hThom, hlam, hI1, hI2⟩ := l4_L4St K F hS D.algebroid.ρ Ξ D.degree P hP.1 hGS hGr
  choose χ hχ using hThom
  set dg : Matrix (Fin D.algebroid.ρ) (Fin D.algebroid.ρ) Ω := Matrix.diagonal (fun i => F.valuePow (lam i)) with hdg
  set M := dg * T with hM
  have hdgdet : dg.det ≠ 0 := by
    rw [hdg, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.valuePow_ne_zero _ (hlam i)
  have hMu : IsUnit M.det := by
    rw [hM, Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hdgdet).mul hTu

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hC1L2, -⟩ := allStatements_of_std K F hS
  set C : ℝ := ∑ i, ∑ m, ∑ j, ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg
    fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCle : ∀ i m j, ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j‖ ≤ C := by
    intro i m j
    have hnn : ∀ i m j, 0 ≤ ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j‖ := fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j‖ ≤ ∑ j', ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖F.valuePow (lam i)‖ * ‖M⁻¹ m j'‖) (fun j' _ => hnn i m j')
            (Finset.mem_univ j)
      _ ≤ ∑ m', ∑ j', ‖F.valuePow (lam i)‖ * ‖M⁻¹ m' j'‖ :=
          Finset.single_le_sum (f := fun m' => ∑ j', ‖F.valuePow (lam i)‖ * ‖M⁻¹ m' j'‖)
            (fun m' _ => Finset.sum_nonneg fun j' _ => hnn i m' j') (Finset.mem_univ m)
      _ ≤ C :=
          Finset.single_le_sum (f := fun i' => ∑ m', ∑ j', ‖F.valuePow (lam i')‖ * ‖M⁻¹ m' j'‖)
            (fun i' _ => Finset.sum_nonneg fun m' _ => Finset.sum_nonneg fun j' _ => hnn i' m' j')
            (Finset.mem_univ i)
  set ε : ℝ := 1 / (C + 1) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hCε : C * ε < 1 := by
    rw [hε]
    have h1 : C * (1 / (C + 1) / 2) = C / (C + 1) / 2 := by ring
    rw [h1, div_div, div_lt_one (by positivity)]
    linarith
  have happrox : ∀ i l, ∃ b ∈ K, (T i l = 0 → b = 0) ∧ ‖b - T i l‖ ≤ ε := by
    intro i l
    by_cases h : T i l = 0
    · exact ⟨0, zero_mem K, fun _ => rfl, by rw [h, sub_zero, norm_zero]; exact hεpos.le⟩
    · have hc : T i l ∈ closure (K : Set Ω) := hC1L2.1 (hTK i l)
      obtain ⟨b, hbK, hb⟩ := Metric.mem_closure_iff.mp hc ε hεpos
      refine ⟨b, hbK, fun h' => absurd h' h, ?_⟩
      rw [dist_eq_norm] at hb; rw [norm_sub_rev]; exact hb.le
  choose hb hbK hb0 hbε using happrox
  set S := (dg * (Matrix.of hb - T)) * M⁻¹ with hSdef
  have hS1 : IsSmallMatrix S := by
    intro i j
    rw [hSdef, Matrix.mul_apply]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hC0 hεpos.le) fun m _ => ?_) hCε
    rw [hdg, Matrix.diagonal_mul, norm_mul, norm_mul]
    have := hCle i m j
    have h2 : ‖(Matrix.of hb - T) i m‖ ≤ ε := by
      simp only [Matrix.sub_apply, Matrix.of_apply]; exact hbε i m
    calc ‖F.valuePow (lam i)‖ * ‖(Matrix.of hb - T) i m‖ * ‖M⁻¹ m j‖
        = (‖F.valuePow (lam i)‖ * ‖M⁻¹ m j‖) * ‖(Matrix.of hb - T) i m‖ := by ring
      _ ≤ C * ε := mul_le_mul this h2 (norm_nonneg _) hC0
  obtain ⟨h1Su, h1Si⟩ := isUnit_det_one_add_and_isIntegralMatrix_inv_of_isSmallMatrix hS1
  have hQ : dg * Matrix.of hb = (1 + S) * M := by
    rw [Matrix.add_mul, Matrix.one_mul, hSdef, Matrix.nonsing_inv_mul_cancel_right _ _ hMu, hM, ← Matrix.mul_add]
    congr 1; abel
  have hQu : IsUnit (dg * Matrix.of hb).det := by
    rw [hQ, Matrix.det_mul]; exact h1Su.mul hMu
  have hone : IsIntegralMatrix (1 + S) := isIntegralMatrix_add' (fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]) (fun i j => (hS1 i j).le)
  have hQP : IsIntegralMatrix ((dg * Matrix.of hb) * P⁻¹) := by
    rw [hQ, Matrix.mul_assoc]; exact isIntegralMatrix_mul' hone hI1
  have hPQ : IsIntegralMatrix (P * (dg * Matrix.of hb)⁻¹) := by
    rw [hQ, Matrix.mul_inv_rev, ← Matrix.mul_assoc]; exact isIntegralMatrix_mul' hI2 h1Si
  let fr : TerminalFrame D := ⟨lam, Matrix.of hb, χ⟩
  have hdM : fr.scaledFrameMatrix F = dg * Matrix.of hb := by
    funext j l
    simp [fr, TerminalFrame.scaledFrameMatrix, hdg, Matrix.diagonal_mul]
  refine ⟨fr, ⟨hlam, hbK, ?_, ?_, ?_⟩⟩
  · have e : (dg * Matrix.of hb).det = dg.det * (Matrix.of hb).det := Matrix.det_mul _ _
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h, MulZeroClass.mul_zero] at e
    exact hQu.ne_zero e
  · intro j l hjl
    by_contra hne
    exact hjl (hb0 j l (hχ j l hne))
  · rw [hdM]
    exact isTauLatticeBasis_of_same_lattice D F hP hQu hQP hPQ

theorem hat_smul_vec (A : AlgebroidData k Ω) (c : Ω) (v : Fin A.ρ → Ω) : A.anchor (c • v) = c • A.anchor v := by
  simp only [AlgebroidData.anchor, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]

theorem exists_rescaledDerivationData_of_frame_of_tauIsNorm (K : IntermediateField k Ω) (F : MonomialFrame K) (hL1 : DerivNormIsLatticeNorm K F) : ScaledFrameIsTowerData K F := by
  intro hS Ξ _ _ D hD fr hfr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hC1L1, hC1L2, -⟩ := allStatements_of_std K F hS
  have hres := hC1L1.2.1
  obtain ⟨hi, -⟩ := tauBasis_integral_bracketClosed_of_tauIsNorm K F hL1 hS Ξ D hD (fr.scaledFrameMatrix F) hfr.scaledFrameMatrix_isLatticeBasis
  have hdM : ∀ j, D.algebroid.anchor (fr.scaledFrameMatrix F j) = F.valuePow (fr.frameExponent j) • fr.frameAnchor j := fun j => hat_smul_vec _ _ _
  choose abar habar using fun j l => hres _ ((hi j).2.2.1 l)
  choose bbar hbbar using fun j q => hres _ ((hi j).2.2.2.1 q)
  refine ⟨abar, bbar, ⟨hfr.frameExponent_mem_divisibleValueGroup, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    show D.algebroid.anchor (fr.frameMatrix i) ∈ Curves.Local.Derivations.boundedDerivations k Ω
    unfold AlgebroidData.anchor
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hD.isAlgebroid.basisAnchor_mem j)
  · intro i σ hσ h h' H
    show ContinuousExtensionMapsTo K σ (D.algebroid.anchor (fr.frameMatrix i) h) (D.algebroid.anchor (fr.frameMatrix i) h')
    rw [hat_apply_eq_sum_anc', hat_apply_eq_sum_anc']
    exact gmaps_sum _ fun j _ =>
      gmaps_mul (gmaps_const hC1L2 hσ (subset_closure (hfr.frameMatrix_mem_field i j))) (hD.anchor_commutes_galois j σ hσ h h' H)
  · intro i
    rw [← hdM i]
    exact (hi i).2.1
  · intro i l
    refine ⟨(habar i l).1, ?_⟩
    have e : F.valuePow (fr.frameExponent i) * fr.frameAnchor i (F.valueCoord l) / F.valueCoord l = D.boundaryLogCoeff F (fr.scaledFrameMatrix F i) l := by
      simp only [TerminalCoordData.boundaryLogCoeff, hdM, Derivation.smul_apply, smul_eq_mul]
    rw [e]; exact (habar i l).2
  · intro i q
    refine ⟨(hbbar i q).1, ?_⟩
    have e : F.valuePow (fr.frameExponent i) * fr.frameAnchor i (F.residueCoord q) = D.transcendentalCoordCoeff F (fr.scaledFrameMatrix F i) q := by
      simp only [TerminalCoordData.transcendentalCoordCoeff, hdM, Derivation.smul_apply, smul_eq_mul]
    rw [e]; exact (hbbar i q).2

end Foliation.AllRanks.Local.TerminalCase
