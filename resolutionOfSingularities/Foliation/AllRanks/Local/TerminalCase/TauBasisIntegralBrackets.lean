import Foliation.AllRanks.Local.TerminalCase.CharacterStableLatticeGraded
import Foliation.Curves.Local.ThickTowers.PhiBounds
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nu_nonneg_iff_norm_le_one (a : Ω) : (0 : EReal) ≤ addVal a ↔ ‖a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [addVal, ha]
  · simp only [addVal, if_neg ha]
    rw [EReal.coe_nonneg]
    have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
    constructor
    · intro h
      have h1 : Real.log ‖a‖ ≤ Real.log 1 := by rw [Real.log_one]; linarith
      exact (Real.log_le_log_iff hp one_pos).mp h1
    · intro h
      have := Real.log_le_log hp h
      rw [Real.log_one] at this; linarith

theorem norm_sub_le_max_norm_ultrametric (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem nu_one_eq_zero : addVal (1 : Ω) = 0 := by simp [addVal]

theorem nu_zero_eq_top : addVal (0 : Ω) = ⊤ := by simp [addVal]

theorem hat_apply_eq_sum_anc' (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) (h : Ω) : A.anchor X h = ∑ j, X j * A.basisAnchor j h := by
  show (Derivation.coeFnAddMonoidHom (∑ j, X j • A.basisAnchor j)) h = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem norm_apply_le_of_phi_nonneg {θ : Derivation k Ω Ω} (h0 : 0 ≤ derivationOrder θ) (h : Ω) : ‖θ h‖ ≤ ‖h‖ := by
  have := (coe_le_phi_iff_derivationOrderGeOn (θ := θ) (c := 0)).mp (by simpa using h0) h (Set.mem_univ _)
  simpa using this

theorem norm_apply_le_of_derivationOrderOn_nonneg {L : IntermediateField k Ω} {θ : Derivation k Ω Ω}
    (h0 : 0 ≤ derivationOrderOn L (fun a => θ a)) (h : Ω) (hL : h ∈ L) : ‖θ h‖ ≤ ‖h‖ := by
  have := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (L := L) (θ := θ) (c := 0) (_root_.map_zero θ)).mp (by simpa using h0) h hL
  simpa using this

theorem phi_le_derivationOrderOn_of_derivation (θ : Derivation k Ω Ω) (L : IntermediateField k Ω) :
    derivationOrder θ ≤ derivationOrderOn L (fun a => θ a) :=
  le_iInf fun h => le_iInf fun hh => (iInf_le _ (h : Ω)).trans (iInf_le _ (fun e => hh (Subtype.ext e)))

theorem sum_brk_mul_cocycleForm_eq (A : AlgebroidData k Ω) (f : Fin A.ρ → Ω)
    (hf : ∀ a b, ∑ m, A.structConst a b m * f m = A.basisAnchor a (f b) - A.basisAnchor b (f a)) (X Y : Fin A.ρ → Ω) :
    ∑ m, A.bracket X Y m * f m = A.anchor X (∑ m, Y m * f m) - A.anchor Y (∑ m, X m * f m) := by
  have hL : ∀ (Z W : Fin A.ρ → Ω), A.anchor Z (∑ m, W m * f m) =
      ∑ m, A.anchor Z (W m) * f m + ∑ a, ∑ m, Z a * W m * A.basisAnchor a (f m) := by
    intro Z W
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, hat_apply_eq_sum_anc', Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hL]
  simp only [AlgebroidData.bracket, _root_.add_mul, _root_.sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ m, (∑ a, ∑ b, X a * Y b * A.structConst a b m) * f m =
      ∑ a, ∑ b, X a * Y b * (A.basisAnchor a (f b) - A.basisAnchor b (f a)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hf a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1]
  simp only [_root_.mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ a, ∑ b, X a * Y b * A.basisAnchor b (f a) = ∑ a, ∑ m, Y a * X m * A.basisAnchor a (f m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h2]
  ring

theorem hat_brk_eq_lie_hat {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (X Y : Fin A.ρ → Ω) :
    A.anchor (A.bracket X Y) = ⁅A.anchor X, A.anchor Y⁆ := by
  ext h
  have hf : ∀ a b, ∑ m, A.structConst a b m * A.basisAnchor m h = A.basisAnchor a (A.basisAnchor b h) - A.basisAnchor b (A.basisAnchor a h) := by
    intro a b
    have e := congrArg (fun D : Derivation k Ω Ω => D h) (hA.basisAnchor_bracket a b)
    simp only [Derivation.commutator_apply] at e
    rw [e]
    show _ = (Derivation.coeFnAddMonoidHom (∑ m, A.structConst a b m • A.basisAnchor m)) h
    rw [map_sum, Finset.sum_apply]; rfl
  have := sum_brk_mul_cocycleForm_eq A (fun m => A.basisAnchor m h) hf X Y
  rw [Derivation.commutator_apply, hat_apply_eq_sum_anc', hat_apply_eq_sum_anc' A Y, hat_apply_eq_sum_anc' A X h]
  exact this

theorem anchorOrderOnBase_nonneg_and_integral_of_tau_nonneg {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) {K : IntermediateField k Ω} (F : MonomialFrame K)
    (X : Fin D.algebroid.ρ → Ω) (h : 0 ≤ D.tauSeminorm F X) :
    0 ≤ D.algebroid.anchorOrderOnBase F X ∧ (∀ i, ‖D.algebroid.boundaryCoeffApply X i‖ ≤ 1) ∧ (∀ a, ‖D.decomp₁.twistFormApply a X‖ ≤ 1) ∧
      (∀ a, ‖D.decomp₂.twistFormApply a X‖ ≤ 1) := by
  simp only [TerminalCoordData.tauSeminorm, tauSeminorm, AlgebroidData.horizontalOrder, TurrittinDecomp.minTwistFormVal, le_min_iff, le_iInf_iff] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨h1, fun i => (nu_nonneg_iff_norm_le_one _).mp (h2 i), fun a => (nu_nonneg_iff_norm_le_one _).mp (h3 a),
    fun a => (nu_nonneg_iff_norm_le_one _).mp (h4 a)⟩

theorem tau_nonneg_of_anchorOrderOnBase_nonneg_of_integral {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ) {K : IntermediateField k Ω} (F : MonomialFrame K)
    (X : Fin D.algebroid.ρ → Ω) (h1 : 0 ≤ D.algebroid.anchorOrderOnBase F X) (h2 : ∀ i, ‖D.algebroid.boundaryCoeffApply X i‖ ≤ 1)
    (h3 : ∀ a, ‖D.decomp₁.twistFormApply a X‖ ≤ 1) (h4 : ∀ a, ‖D.decomp₂.twistFormApply a X‖ ≤ 1) : 0 ≤ D.tauSeminorm F X := by
  simp only [TerminalCoordData.tauSeminorm, tauSeminorm, AlgebroidData.horizontalOrder, TurrittinDecomp.minTwistFormVal, le_min_iff, le_iInf_iff]
  exact ⟨⟨h1, fun i => (nu_nonneg_iff_norm_le_one _).mpr (h2 i)⟩, fun a => (nu_nonneg_iff_norm_le_one _).mpr (h3 a),
    fun a => (nu_nonneg_iff_norm_le_one _).mpr (h4 a)⟩

theorem single_one_vecMul_eq_row {n : ℕ} (P : Matrix (Fin n) (Fin n) Ω) (j : Fin n) : (Pi.single j (1 : Ω)) ᵥ* P = P j := by
  funext l
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

theorem iInf_nu_single_one_eq_zero {n : ℕ} (j : Fin n) : (⨅ l, addVal ((Pi.single j (1 : Ω) : Fin n → Ω) l)) = 0 := by
  apply le_antisymm
  · exact (iInf_le _ j).trans (by simp [nu_one_eq_zero])
  · refine le_iInf fun l => ?_
    by_cases h : l = j
    · subst h; simp [nu_one_eq_zero]
    · simp [Pi.single_apply, h, nu_zero_eq_top]

theorem row_ne_zero_of_isUnit_det' {n : ℕ} {P : Matrix (Fin n) (Fin n) Ω} (hP : IsUnit P.det) (j : Fin n) : P j ≠ 0 := by
  intro h
  have := Matrix.det_eq_zero_of_row_eq_zero (A := P) j (fun l => by rw [h]; rfl)
  rw [this] at hP
  exact not_isUnit_zero hP

theorem sum_smul_rows_eq_vecMul {n : ℕ} (P : Matrix (Fin n) (Fin n) Ω) (c : Fin n → Ω) : ∑ l, c l • P l = c ᵥ* P := by
  funext m
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply]

theorem tauBasis_integral_bracketClosed_of_tauIsNorm (K : IntermediateField k Ω) (F : MonomialFrame K) (hL1 : DerivNormIsLatticeNorm K F) : LatticeBasisIntegral K F := by
  intro hS Ξ _ _ D hD P hP
  have hF := hS.2
  obtain ⟨-, -, -, -, hiii⟩ := hL1 hS Ξ D hD
  have htau0 : ∀ j, D.tauSeminorm F (P j) = 0 := fun j => by
    have := hiii P hP (Pi.single j 1)
    rw [single_one_vecMul_eq_row, iInf_nu_single_one_eq_zero] at this
    exact this
  have hphi : ∀ j, 0 ≤ D.algebroid.anchorOrder (P j) := fun j => htau0 j ▸ hD.tauSeminorm_le_anchorOrder _ (row_ne_zero_of_isUnit_det' hP.1 j)
  have hxL0 : ∀ l, F.valueCoord l ∈ frameFieldAlgClosure F := fun l =>
    Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩))
  have htL0 : ∀ q, F.residueCoord q ∈ frameFieldAlgClosure F := fun q =>
    Curves.Local.Derivations.le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨q, rfl⟩))

  have hi : ∀ j, D.tauSeminorm F (P j) = 0 ∧ 0 ≤ D.algebroid.anchorOrder (P j) ∧ (∀ l, ‖D.boundaryLogCoeff F (P j) l‖ ≤ 1) ∧
      (∀ q, ‖D.transcendentalCoordCoeff F (P j) q‖ ≤ 1) ∧ (∀ i, ‖D.algebroid.boundaryCoeffApply (P j) i‖ ≤ 1) ∧ (∀ a, ‖D.decomp₁.twistFormApply a (P j)‖ ≤ 1) ∧
      (∀ a, ‖D.decomp₂.twistFormApply a (P j)‖ ≤ 1) := by
    intro j
    obtain ⟨h0, h1, h2, h3⟩ := anchorOrderOnBase_nonneg_and_integral_of_tau_nonneg D F (P j) (le_of_eq (htau0 j).symm)
    refine ⟨htau0 j, hphi j, fun l => ?_, fun q => ?_, h1, h2, h3⟩
    · have hn := norm_apply_le_of_derivationOrderOn_nonneg h0 (F.valueCoord l) (hxL0 l)
      have hx : 0 < ‖F.valueCoord l‖ := norm_pos_iff.mpr (hF.valueCoord_ne_zero l)
      simp only [TerminalCoordData.boundaryLogCoeff, norm_div]
      exact (div_le_one hx).mpr hn
    · have hn := norm_apply_le_of_derivationOrderOn_nonneg h0 (F.residueCoord q) (htL0 q)
      exact hn.trans (hF.norm_residueCoord_le_one q)
  refine ⟨hi, ?_⟩

  have hbr : ∀ i j, 0 ≤ D.tauSeminorm F (D.algebroid.bracket (P i) (P j)) := by
    intro i j
    have hXi := norm_apply_le_of_phi_nonneg (hphi i)
    have hXj := norm_apply_le_of_phi_nonneg (hphi j)
    obtain ⟨-, -, -, -, hai, hb1i, hb2i⟩ := hi i
    obtain ⟨-, -, -, -, haj, hb1j, hb2j⟩ := hi j
    have key : ∀ (g g' : Ω), ‖g‖ ≤ 1 → ‖g'‖ ≤ 1 →
        ‖D.algebroid.anchor (P i) g - D.algebroid.anchor (P j) g'‖ ≤ 1 := fun g g' hg hg' =>
      (norm_sub_le_max_norm_ultrametric _ _).trans (max_le ((hXi g).trans hg) ((hXj g').trans hg'))
    refine tau_nonneg_of_anchorOrderOnBase_nonneg_of_integral D F _ ?_ ?_ ?_ ?_
    · have hphib : 0 ≤ derivationOrder (D.algebroid.anchor (D.algebroid.bracket (P i) (P j))) := by
        rw [hat_brk_eq_lie_hat hD.isAlgebroid]
        have := le_phi_bracket (c := 0) (c' := 0) (by rw [EReal.coe_zero]; exact hphi i)
          (by rw [EReal.coe_zero]; exact hphi j)
        simpa using this
      exact hphib.trans (phi_le_derivationOrderOn_of_derivation _ _)
    · intro l
      have := sum_brk_mul_cocycleForm_eq D.algebroid (fun m => D.algebroid.boundaryCoeff m l) (fun a b => hD.isAlgebroid.boundaryCoeff_bracket a b l) (P i) (P j)
      simp only [AlgebroidData.boundaryCoeffApply]
      rw [this]
      exact key _ _ (haj l) (hai l)
    · intro a
      have := sum_brk_mul_cocycleForm_eq D.algebroid (fun m => D.decomp₁.twistForm a m) (fun x y => hD.decomp₁_isTurrittin.cocycle a x y) (P i) (P j)
      simp only [TurrittinDecomp.twistFormApply]
      rw [this]
      exact key _ _ (hb1j a) (hb1i a)
    · intro a
      have := sum_brk_mul_cocycleForm_eq D.algebroid (fun m => D.decomp₂.twistForm a m) (fun x y => hD.decomp₂_isTurrittin.cocycle a x y) (P i) (P j)
      simp only [TurrittinDecomp.twistFormApply]
      rw [this]
      exact key _ _ (hb2j a) (hb2i a)
  refine ⟨fun i j l => (D.algebroid.bracket (P i) (P j) ᵥ* P⁻¹) l, ?_, ?_⟩
  · intro i j l
    exact ((hP.2 _).mp (hbr i j)) l
  · intro i j
    rw [sum_smul_rows_eq_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP.1, Matrix.vecMul_one]

end Foliation.AllRanks.Local.TerminalCase
