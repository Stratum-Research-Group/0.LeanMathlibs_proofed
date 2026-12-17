import Foliation.AllRanks.Local.TerminalCase.HomogeneousClasses
import Foliation.AllRanks.Local.TerminalCase.TauBasisIntegralBrackets
import Foliation.AllRanks.Local.TerminalCase.LevelNormAndIntegrality
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.MonomialIndependence

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Gen

variable {A : Type*} [CommRing A] [Algebra k A]

theorem lie_smul_smul (u v : A) (X Y : Derivation k A A) :
    ⁅u • X, v • Y⁆ = (u * v) • ⁅X, Y⁆ + (u * X v) • Y - (v * Y u) • X := by
  ext w
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz,
    Derivation.add_apply, Derivation.sub_apply]
  ring

theorem lie_sum_smul_sum_smul {ι : Type*} [Fintype ι] (u v : ι → A) (Xs : ι → Derivation k A A) (C : ι → ι → ι → A)
    (hC : ∀ a b, ⁅Xs a, Xs b⁆ = ∑ m, C a b m • Xs m) :
    ⁅∑ a, u a • Xs a, ∑ b, v b • Xs b⁆ =
      ∑ m, (∑ a, ∑ b, u a * v b * C a b m + ∑ a, u a * Xs a (v m) - ∑ b, v b * Xs b (u m)) • Xs m := by
  rw [sum_lie]
  simp_rw [lie_sum, lie_smul_smul, hC, Finset.smul_sum, smul_smul]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_smul, sub_smul, Finset.sum_smul]
  congr 1
  congr 1
  · exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  · exact Finset.sum_comm

end Gen

theorem pi_sum_smul_apply {ι n R : Type*} [Fintype ι] [CommRing R] (a : ι → R) (v : ι → n → R) (m : n) :
    (∑ l, a l • v l) m = ∑ l, a l * v l m := by
  simp [Finset.sum_apply]

open Matrix in

theorem coeffs_eq_of_rows_of_isUnit_det {n : ℕ} (P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det) (a b : Fin n → Ω)
    (h : ∑ l, a l • P l = ∑ l, b l • P l) : a = b := by
  have hv : a ᵥ* P = b ᵥ* P := by
    funext m
    have e1 : (∑ l, a l • P l) m = ∑ l, a l * P l m := pi_sum_smul_apply a (fun l => P l) m
    have e2 : (∑ l, b l • P l) m = ∑ l, b l * P l m := pi_sum_smul_apply b (fun l => P l) m
    simp only [Matrix.vecMul, dotProduct]
    rw [← e1, ← e2]; exact congrFun h m
  calc a = a ᵥ* P ᵥ* P⁻¹ := by rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one]
    _ = b ᵥ* P ᵥ* P⁻¹ := by rw [hv]
    _ = b := by rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one]

section Logd

variable {F : Type*} [Field F] [Algebra k F]

theorem derivation_logDeriv_mul (D : Derivation k F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring

theorem derivation_logDeriv_zpow (D : Derivation k F F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    D (a ^ n) / a ^ n = n * (D a / a) := by
  rw [Derivation.leibniz_zpow, zpow_sub_one₀ ha, zsmul_eq_mul, smul_eq_mul]
  have : a ^ n ≠ 0 := zpow_ne_zero n ha
  field_simp

theorem derivation_logDeriv_prod (D : Derivation k F F) {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    D (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      derivation_logDeriv_mul D (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem derivation_logDeriv_of_pow_eq_prod [CharZero F] (D : Derivation k F F) {y : F} (hy : y ≠ 0) {ι : Type*} [Fintype ι]
    (xs : ι → F) (hxs : ∀ i, xs i ≠ 0) (N : ℕ) (hN : 0 < N) (nn : ι → ℤ) (h : y ^ N = ∏ i, xs i ^ nn i) :
    D y / y = (N : F)⁻¹ * ∑ i, (nn i : F) * (D (xs i) / xs i) := by
  have h1 : D (y ^ N) / y ^ N = (N : F) * (D y / y) := by
    have := derivation_logDeriv_zpow D hy (N : ℤ); simpa [zpow_natCast] using this
  have h2 : D (∏ i, xs i ^ nn i) / ∏ i, xs i ^ nn i = ∑ i, (nn i : F) * (D (xs i) / xs i) := by
    rw [derivation_logDeriv_prod D _ _ (fun i _ => zpow_ne_zero _ (hxs i))]
    exact Finset.sum_congr rfl fun i _ => derivation_logDeriv_zpow D (hxs i) _
  rw [h] at h1
  have h3 := h1.symm.trans h2
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [← h3]; field_simp

end Logd

section Pow

variable {S : StrictHenselianSetting k Ω E}

theorem lx_ne_zero (hS : S.IsStandardRings) (i : Fin S.frame.valueRank) : S.monomialCoordLift i ≠ 0 := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction (Sum.inl i)
  have ha0 : (a : E) ≠ 0 := fun h => ha (by rw [show a = 0 from Subtype.ext h]; exact S.centrePrime.zero_mem)
  have hb0 : (b : E) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact S.centrePrime.zero_mem)
  show S.residueCoordLift (Sum.inl i) ≠ 0
  rw [he]; exact div_ne_zero ha0 hb0

theorem X_pow_eq_prod_lx_pow (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    ∃ N : ℕ, 0 < N ∧ ∃ nn : Fin S.frame.valueRank → ℤ, S.liftedMonomial γ ^ N = ∏ i, S.monomialCoordLift i ^ nn i ∧
      S.frame.valuePow γ ^ N = ∏ i, S.frame.valueCoord i ^ nn i := by
  classical
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hF.valueCoord_span γ hγ)
  let N : ℕ := ∏ i, (c i).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (c i).den_pos
  have hdvd : ∀ i, (c i).den ∣ N := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let nn : Fin S.frame.valueRank → ℤ := fun i => (c i).num * ((N / (c i).den : ℕ) : ℤ)
  have hnnq : ∀ i, ((nn i : ℤ) : ℚ) = (N : ℚ) * c i := by
    intro i
    obtain ⟨q, hq⟩ := hdvd i
    have hq' : N / (c i).den = q := by rw [hq, Nat.mul_div_cancel_left _ (c i).den_pos]
    simp only [nn, hq']
    rw [hq]
    push_cast
    rw [← Rat.mul_den_eq_num (c i)]
    ring
  have hnn : ∀ i, (nn i : ℝ) = (N : ℝ) * (c i : ℝ) := by
    intro i; have := congrArg (fun q : ℚ => (q : ℝ)) (hnnq i); push_cast at this; exact this
  have hvx : ∀ i, addValReal (S.frame.valueCoord i) ∈ divisibleValueGroup S.residueField := fun i =>
    Submodule.subset_span ⟨S.frame.valueCoord i, ⟨hF.valueCoord_mem i, hF.valueCoord_ne_zero i⟩, rfl⟩
  have hsum : ((N : ℤ) • γ) = ∑ i, nn i • addValReal (S.frame.valueCoord i) := by
    rw [← hc]
    simp only [zsmul_eq_mul, Finset.mul_sum, hnn]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]; push_cast; ring
  have hmem : ∀ i, nn i • addValReal (S.frame.valueCoord i) ∈ divisibleValueGroup S.residueField := fun i => (divisibleValueGroup S.residueField).toAddSubgroup.zsmul_mem (hvx i) _
  refine ⟨N, hN, nn, ?_, ?_⟩
  · rw [← zpow_natCast, ← CodimOne.CurvesInputs.X_zsmul_of_coefficientFieldLifts_of_isStdRg hS h1 hγ, hsum, X_sum_eq_prod_of_coefficientFieldLifts_of_isStdRg h1 hS _ _ hmem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [CodimOne.CurvesInputs.X_zsmul_of_coefficientFieldLifts_of_isStdRg hS h1 (hvx i)]
    congr 1
    show S.residueEvalInv (S.frame.valuePow (addValReal (S.frame.valueCoord i))) = S.monomialCoordLift i
    rw [hF.valuePow_valueCoord i]
    exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1 (Sum.inl i)
  · rw [← zpow_natCast, ← xpow_zsmul hF hγ, hsum, xpow_sum hF _ _ fun i _ => hmem i]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [xpow_zsmul hF (hvx i), hF.valuePow_valueCoord i]

end Pow

section Main

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ}

theorem mem_K_of_mem_O (hS : S.IsStandardRings) {x : E} (hx : x ∈ S.localRing) : x ∈ S.functionField := by
  have : x ∈ (S.localRing : Set E) := hx
  rw [hS.localRing_eq] at this
  obtain ⟨a, b, -, rfl⟩ := this
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem ev_inv (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.strictHenselization) (ha' : a⁻¹ ∈ S.strictHenselization) (h0 : a ≠ 0) :
    S.residueEval a⁻¹ = (S.residueEval a)⁻¹ := by
  have h := hS.residueEval_mul _ ha _ ha'
  rw [mul_inv_cancel₀ h0, CodimOne.CurvesInputs.ev_one_of_isStdRg hS] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem ev_algebraMap (hS : S.IsStandardRings) (c : k) : S.residueEval (algebraMap k E c) = algebraMap k Ω c := hS.residueEval_algebraMap c

theorem logDeriv_X_eq_sum (hT : TS.IsTerminalSettingData) (m : Fin TS.ρ) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    ∃ N : ℕ, 0 < N ∧ ∃ nn : Fin S.frame.valueRank → ℤ,
      TS.derivBasis m (S.liftedMonomial γ) / S.liftedMonomial γ = (N : E)⁻¹ * ∑ i, (nn i : E) * (TS.derivBasis m (S.monomialCoordLift i) / S.monomialCoordLift i) ∧
      TS.anchor m (S.frame.valuePow γ) / S.frame.valuePow γ = (N : Ω)⁻¹ * ∑ i, (nn i : Ω) * (TS.anchor m (S.frame.valueCoord i) / S.frame.valueCoord i) := by
  have hS := hT.isStdG.toIsStandardRings
  have h1 := coefficientFieldLifts_of_toIsStandardRings hS
  have : CharZero k := hS.charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  obtain ⟨N, hN, nn, hE, hΩ⟩ := X_pow_eq_prod_lx_pow hS h1 hγ
  exact ⟨N, hN, nn, derivation_logDeriv_of_pow_eq_prod (TS.derivBasis m) (CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg hS h1 hγ) S.monomialCoordLift (lx_ne_zero hS) N hN nn hE,
    derivation_logDeriv_of_pow_eq_prod (TS.anchor m) (hF.valuePow_ne_zero γ hγ) S.frame.valueCoord hF.valueCoord_ne_zero N hN nn hΩ⟩

theorem logDeriv_X_mem_homogeneous_ev (hT : TS.IsTerminalSettingData) (m : Fin TS.ρ) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    TS.derivBasis m (S.liftedMonomial γ) / S.liftedMonomial γ ∈ S.kummerNormalization ∧ IsHomogeneousOfClass S TS.grading (TS.degree m) (TS.derivBasis m (S.liftedMonomial γ) / S.liftedMonomial γ) ∧
      S.residueEval (TS.derivBasis m (S.liftedMonomial γ) / S.liftedMonomial γ) = TS.anchor m (S.frame.valuePow γ) / S.frame.valuePow γ := by
  have hS := hT.isStdG.toIsStandardRings
  have hg : IsAdmissibleGrading S TS.grading := ⟨hT.isStdG, hT.grading_eq_zero_iff, hT.grading_surjective⟩
  obtain ⟨N, hN, nn, hE, hΩ⟩ := logDeriv_X_eq_sum hT m hγ
  have hNk : (N : E)⁻¹ = algebraMap k E ((N : k)⁻¹) := by rw [map_inv₀, map_natCast]
  have hnk : ∀ i, (nn i : E) = algebraMap k E (nn i : k) := fun i => by rw [map_intCast]
  have hlx : ∀ i, S.monomialCoordLift i ∈ S.localRing ∧ (S.monomialCoordLift i)⁻¹ ∈ S.localRing := fun i => residueCoordLift_mem_O_and_inv hS (Sum.inl i)
  have hlxs : ∀ i, S.monomialCoordLift i ∈ S.kummerNormalization := fun i => o_le_oSharp_of_isStdRg hS (hlx i).1
  have hq : ∀ i, TS.derivBasis m (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization := fun i => by
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hT.anchor_eq_ev m _ (hlxs i)).1 (o_le_oSharp_of_isStdRg hS (hlx i).2)
  have hterm : ∀ i, (nn i : E) * (TS.derivBasis m (S.monomialCoordLift i) / S.monomialCoordLift i) ∈ S.kummerNormalization := fun i => by
    rw [hnk]; exact S.kummerNormalization.mul_mem (S.kummerNormalization.algebraMap_mem _) (hq i)
  refine ⟨?_, ?_, ?_⟩
  · rw [hE, hNk]; exact S.kummerNormalization.mul_mem (S.kummerNormalization.algebraMap_mem _) (S.kummerNormalization.sum_mem fun i _ => hterm i)
  · rw [hE]
    have hK0 : IsHomogeneousOfClass S TS.grading 0 ((N : E)⁻¹) := IsHomogeneousOfClass.of_mem_K (by rw [hNk]; exact S.functionField.algebraMap_mem _)
    refine (hK0.mul hg (IsHomogeneousOfClass.sum hg (χ := TS.degree m) _ fun i _ => ?_)).congr (by simp)
    have hn0 : IsHomogeneousOfClass S TS.grading 0 (nn i : E) := IsHomogeneousOfClass.of_mem_K (by rw [hnk]; exact S.functionField.algebraMap_mem _)
    have hX : IsHomogeneousOfClass S TS.grading (TS.grading (TS.derivDegree m) + 0) (TS.derivBasis m (S.monomialCoordLift i)) :=
      (IsHomogeneousOfClass.of_mem_K (mem_K_of_mem_O hS (hlx i).1)).deriv (hT.derivBasis_homogeneous m).1
    have hinv : IsHomogeneousOfClass S TS.grading 0 (S.monomialCoordLift i)⁻¹ := IsHomogeneousOfClass.of_mem_K (mem_K_of_mem_O hS (hlx i).2)
    rw [div_eq_mul_inv]
    exact (hn0.mul hg (hX.mul hg hinv)).congr (by rw [(hT.derivBasis_homogeneous m).2]; abel)
  · have hosh : ∀ {x}, x ∈ S.kummerNormalization → x ∈ S.strictHenselization := fun h => hS.kummerNormalization_le h
    rw [hE, hΩ, hNk, hS.residueEval_mul _ (S.strictHenselization.algebraMap_mem _) _ (S.strictHenselization.sum_mem fun i _ => hosh (hterm i)),
      ev_algebraMap hS, map_inv₀, map_natCast, ev_finsetSum hS _ _ fun i _ => hosh (hterm i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlxne := lx_ne_zero hS i
    rw [hnk, hS.residueEval_mul _ (S.strictHenselization.algebraMap_mem _) _ (hosh (hq i)), ev_algebraMap hS, map_intCast, div_eq_mul_inv,
      hS.residueEval_mul _ (hosh (hT.anchor_eq_ev m _ (hlxs i)).1) _ (o_le_strictHensel_of_isStdRg hS (hlx i).2),
      ev_inv hS (o_le_strictHensel_of_isStdRg hS (hlx i).1) (o_le_strictHensel_of_isStdRg hS (hlx i).2) hlxne,
      ← (hT.anchor_eq_ev m _ (hlxs i)).2]
    have hx : S.residueEval (S.monomialCoordLift i) = S.frame.valueCoord i := ev_residueCoordLift hS (Sum.inl i)
    rw [hx, div_eq_mul_inv]

end Main

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition SplittingOperator Local.Statement Splitting Statement Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem bracketOfTerminalDerivations : FrameBracketIntegral (k := k) (Ω := Ω) (E := E) := by
  intro S Ξ _ _ TS hT
  classical
  have hS := hT.isStdG.toIsStandardRings
  have h1 := coefficientFieldLifts_of_toIsStandardRings hS
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have hg : IsAdmissibleGrading S TS.grading := ⟨hT.isStdG, hT.grading_eq_zero_iff, hT.grading_surjective⟩
  have hγ : ∀ i, TS.frame.frameExponent i ∈ divisibleValueGroup S.residueField := hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup
  have hosh : ∀ {x}, x ∈ S.kummerNormalization → x ∈ S.strictHenselization := fun h => hS.kummerNormalization_le h

  have hXne : ∀ i, S.liftedMonomial (TS.frame.frameExponent i) ≠ 0 := fun i => CodimOne.CurvesInputs.X_ne_zero_of_coefficientFieldLifts_of_isStdRg hS h1 (hγ i)
  have hXadd : ∀ {a b : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → S.liftedMonomial (a + b) = S.liftedMonomial a * S.liftedMonomial b :=
    fun ha hb => CodimOne.CurvesInputs.X_add_of_coefficientFieldLifts_of_isStdRg hS h1 ha hb
  have hX0 : S.liftedMonomial 0 = 1 := CodimOne.CurvesInputs.X_zero_of_coefficientFieldLifts_of_isStdRg hS h1

  choose C hC hCeq hCev using hT.structConst_eq_ev

  have hdet : IsUnit TS.frameLift.det := isUnit_iff_ne_zero.2 hT.frameLift_det_inv_mem.1
  have hinvh : TS.frameLift⁻¹ * TS.frameLift = 1 := Matrix.nonsing_inv_mul _ hdet
  have hhO : ∀ j a, TS.frameLift j a ∈ S.localRing := fun j a => (hT.frameLift_ev j a).1
  have hinvO : ∀ m l, TS.frameLift⁻¹ m l ∈ S.localRing := by
    intro m l
    let h' : Matrix (Fin TS.ρ) (Fin TS.ρ) S.localRing := fun j a => ⟨TS.frameLift j a, hhO j a⟩
    let f : S.localRing →+* E := S.localRing.val.toRingHom
    have hmap : f.mapMatrix h' = TS.frameLift := by ext j a; rfl
    have hadj : TS.frameLift.adjugate m l ∈ S.localRing := by
      rw [← hmap, ← RingHom.map_adjugate]; exact (h'.adjugate m l).2
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact S.localRing.mul_mem hT.frameLift_det_inv_mem.2 hadj
  have hblk : ∀ j a, TS.frameLift j a ≠ 0 → TS.degree a = TS.frame.frameDegree j := fun j a hne =>
    hT.isTerminalFrame.frameMatrix_homogeneous j a (fun h0 => hne ((hT.frameLift_ev j a).2.2 h0))
  have hiblk : ∀ m l, TS.frameLift⁻¹ m l ≠ 0 → TS.frame.frameDegree l = TS.degree m := inv_entry_eq_zero_of_graded TS.frameLift hdet TS.frame.frameDegree TS.degree hblk
  have hdeg : ∀ m, TS.degree m = TS.grading (TS.derivDegree m) := fun m => (hT.derivBasis_homogeneous m).2
  have hCH : ∀ a b m, IsHomogeneousOfClass S TS.grading (TS.degree a + TS.degree b - TS.degree m) (C a b m) := by
    intro a b m
    have := coeff_isHomogeneousOfClass hg TS.derivBasis TS.derivDegree (fun m => (hT.derivBasis_homogeneous m).1) hT.derivBasis_linearIndependent (TS.derivDegree a + TS.derivDegree b) _
      (isHomogeneousDerivation_lie (hT.derivBasis_homogeneous a).1 (hT.derivBasis_homogeneous b).1) (C a b) (hC a b) (hCeq a b) m
    rwa [map_add, ← hdeg a, ← hdeg b, ← hdeg m] at this

  let Lf : Fin TS.ρ → Fin TS.ρ → E := fun a i => TS.derivBasis a (S.liftedMonomial (TS.frame.frameExponent i)) / S.liftedMonomial (TS.frame.frameExponent i)
  have hL : ∀ a i, Lf a i ∈ S.kummerNormalization ∧ IsHomogeneousOfClass S TS.grading (TS.degree a) (Lf a i) ∧
      S.residueEval (Lf a i) = TS.anchor a (S.frame.valuePow (TS.frame.frameExponent i)) / S.frame.valuePow (TS.frame.frameExponent i) :=
    fun a i => logDeriv_X_mem_homogeneous_ev hT a (hγ i)
  have hXa : ∀ a i, TS.derivBasis a (S.liftedMonomial (TS.frame.frameExponent i)) = Lf a i * S.liftedMonomial (TS.frame.frameExponent i) := fun a i =>
    (div_mul_cancel₀ _ (hXne i)).symm
  have hXh : ∀ a j m, TS.derivBasis a (TS.frameLift j m) ∈ S.kummerNormalization := fun a j m => (hT.anchor_eq_ev a _ (h_mem_boundaryNormalization hT j m)).1

  let Gp : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → E := fun i j m =>
    (∑ a, ∑ b, TS.frameLift i a * TS.frameLift j b * C a b m) + (∑ a, TS.frameLift i a * (Lf a j * TS.frameLift j m + TS.derivBasis a (TS.frameLift j m))) -
      ∑ b, TS.frameLift j b * (Lf b i * TS.frameLift i m + TS.derivBasis b (TS.frameLift i m))
  have hGpO : ∀ i j m, Gp i j m ∈ S.kummerNormalization := by
    intro i j m
    refine S.kummerNormalization.sub_mem (S.kummerNormalization.add_mem (S.kummerNormalization.sum_mem fun a _ => S.kummerNormalization.sum_mem fun b _ =>
      S.kummerNormalization.mul_mem (S.kummerNormalization.mul_mem (h_mem_boundaryNormalization hT i a) (h_mem_boundaryNormalization hT j b)) (hC a b m))
      (S.kummerNormalization.sum_mem fun a _ => S.kummerNormalization.mul_mem (h_mem_boundaryNormalization hT i a) (S.kummerNormalization.add_mem
        (S.kummerNormalization.mul_mem (hL a j).1 (h_mem_boundaryNormalization hT j m)) (hXh a j m))))
      (S.kummerNormalization.sum_mem fun b _ => S.kummerNormalization.mul_mem (h_mem_boundaryNormalization hT j b) (S.kummerNormalization.add_mem
        (S.kummerNormalization.mul_mem (hL b i).1 (h_mem_boundaryNormalization hT i m)) (hXh b i m)))

  let c : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → E := fun i j l =>
    ∑ m, Gp i j m * TS.frameLift⁻¹ m l * S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l)
  have hγs : ∀ i j l, TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l ∈ divisibleValueGroup S.residueField := fun i j l =>
    (divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).add_mem (hγ i) (hγ j)) (hγ l)
  have hγs' : ∀ i j l, TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j ∈ divisibleValueGroup S.residueField := fun i j l =>
    (divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem (hγ l) (hγ i)) (hγ j)

  have hdE : ∀ i, TS.frameDeriv i = ∑ a, (S.liftedMonomial (TS.frame.frameExponent i) * TS.frameLift i a) • TS.derivBasis a := fun i => by
    simp only [TerminalSettingData.frameDeriv, Finset.smul_sum, smul_smul]

  have hK2 : ∀ i j, ⁅TS.frameDeriv i, TS.frameDeriv j⁆ =
      ∑ m, (S.liftedMonomial (TS.frame.frameExponent i) * S.liftedMonomial (TS.frame.frameExponent j) * Gp i j m) • TS.derivBasis m := by
    intro i j
    rw [hdE i, hdE j, lie_sum_smul_sum_smul _ _ TS.derivBasis C hCeq]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [Gp, Derivation.leibniz, smul_eq_mul, hXa, mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring

  have hXs : ∀ i j l, S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) * S.liftedMonomial (TS.frame.frameExponent l) =
      S.liftedMonomial (TS.frame.frameExponent i) * S.liftedMonomial (TS.frame.frameExponent j) := fun i j l => by
    rw [← hXadd (hγs i j l) (hγ l), sub_add_cancel, hXadd (hγ i) (hγ j)]
  have hsum1 : ∀ m b, ∑ l, TS.frameLift⁻¹ m l * TS.frameLift l b = if m = b then 1 else 0 := fun m b => by
    rw [← Matrix.mul_apply, hinvh, Matrix.one_apply]
  have hK3 : ∀ i j, ∑ l, c i j l • TS.frameDeriv l =
      ∑ m, (S.liftedMonomial (TS.frame.frameExponent i) * S.liftedMonomial (TS.frame.frameExponent j) * Gp i j m) • TS.derivBasis m := by
    intro i j
    simp_rw [hdE, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    calc ∑ l, c i j l * (S.liftedMonomial (TS.frame.frameExponent l) * TS.frameLift l b)
        = ∑ m, Gp i j m * (∑ l, TS.frameLift⁻¹ m l * TS.frameLift l b) * (S.liftedMonomial (TS.frame.frameExponent i) * S.liftedMonomial (TS.frame.frameExponent j)) := by
          simp only [c, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← hXs i j l]; ring
      _ = S.liftedMonomial (TS.frame.frameExponent i) * S.liftedMonomial (TS.frame.frameExponent j) * Gp i j b := by
          simp_rw [hsum1, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            if_true]
          ring

  have hK4 : ∀ i j l, S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * c i j l = ∑ m, Gp i j m * TS.frameLift⁻¹ m l := by
    intro i j l
    have e : S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) = 1 := by
      rw [← hXadd (hγs' i j l) (hγs i j l), show TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j +
        (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) = 0 by ring, hX0]
    simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * (Gp i j m * TS.frameLift⁻¹ m l *
          S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l))
        = Gp i j m * TS.frameLift⁻¹ m l * (S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) *
          S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l)) := by ring
      _ = Gp i j m * TS.frameLift⁻¹ m l := by rw [e, mul_one]

  have hKh : ∀ j a, IsHomogeneousOfClass S TS.grading 0 (TS.frameLift j a) := fun j a => IsHomogeneousOfClass.of_mem_K (mem_K_of_mem_O hS (hhO j a))
  have hGpH : ∀ i j m, IsHomogeneousOfClass S TS.grading (TS.frame.frameDegree i + TS.frame.frameDegree j - TS.degree m) (Gp i j m) := by
    intro i j m
    refine IsHomogeneousOfClass.sub hg (IsHomogeneousOfClass.add hg (IsHomogeneousOfClass.sum hg _ fun a _ => IsHomogeneousOfClass.sum hg _ fun b _ => ?_) (IsHomogeneousOfClass.sum hg _ fun a _ => ?_))
      (IsHomogeneousOfClass.sum hg _ fun b _ => ?_)
    · by_cases ha : TS.frameLift i a = 0
      · rw [ha, zero_mul, zero_mul]; exact IsHomogeneousOfClass.zero hg _
      by_cases hb : TS.frameLift j b = 0
      · rw [hb, mul_zero, zero_mul]; exact IsHomogeneousOfClass.zero hg _
      exact (((hKh i a).mul hg (hKh j b)).mul hg (hCH a b m)).congr
        (by rw [hblk i a ha, hblk j b hb]; abel)
    · by_cases ha : TS.frameLift i a = 0
      · rw [ha, zero_mul]; exact IsHomogeneousOfClass.zero hg _
      by_cases hm : TS.frameLift j m = 0
      · rw [hm, mul_zero, map_zero, add_zero, mul_zero]; exact IsHomogeneousOfClass.zero hg _
      have hin : IsHomogeneousOfClass S TS.grading (TS.degree a) (Lf a j * TS.frameLift j m + TS.derivBasis a (TS.frameLift j m)) :=
        IsHomogeneousOfClass.add hg (((hL a j).2.1.mul hg (hKh j m)).congr (by simp))
          (((hKh j m).deriv (hT.derivBasis_homogeneous a).1).congr (by rw [hdeg a]; simp))
      exact ((hKh i a).mul hg hin).congr (by rw [hblk i a ha, hblk j m hm]; abel)
    · by_cases hb : TS.frameLift j b = 0
      · rw [hb, zero_mul]; exact IsHomogeneousOfClass.zero hg _
      by_cases hm : TS.frameLift i m = 0
      · rw [hm, mul_zero, map_zero, add_zero, mul_zero]; exact IsHomogeneousOfClass.zero hg _
      have hin : IsHomogeneousOfClass S TS.grading (TS.degree b) (Lf b i * TS.frameLift i m + TS.derivBasis b (TS.frameLift i m)) :=
        IsHomogeneousOfClass.add hg (((hL b i).2.1.mul hg (hKh i m)).congr (by simp))
          (((hKh i m).deriv (hT.derivBasis_homogeneous b).1).congr (by rw [hdeg b]; simp))
      exact ((hKh j b).mul hg hin).congr (by rw [hblk j b hb, hblk i m hm]; abel)
  have hK5 : ∀ i j l, IsHomogeneousOfClass S TS.grading (TS.frame.frameDegree i + TS.frame.frameDegree j - TS.frame.frameDegree l) (∑ m, Gp i j m * TS.frameLift⁻¹ m l) := by
    intro i j l
    refine IsHomogeneousOfClass.sum hg _ fun m _ => ?_
    by_cases hne : TS.frameLift⁻¹ m l = 0
    · rw [hne, mul_zero]; exact IsHomogeneousOfClass.zero hg _
    exact ((hGpH i j m).mul hg (IsHomogeneousOfClass.of_mem_K (mem_K_of_mem_O hS (hinvO m l)))).congr (by rw [hiblk m l hne]; abel)

  let lam : Fin TS.ρ → Fin TS.ρ → Ω := fun a i =>
    TS.anchor a (S.frame.valuePow (TS.frame.frameExponent i)) / S.frame.valuePow (TS.frame.frameExponent i)
  let G : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → Ω := fun i j m =>
    (∑ a, ∑ b, TS.frame.frameMatrix i a * TS.frame.frameMatrix j b * TS.structConst a b m) +
      (∑ a, TS.frame.frameMatrix i a * (lam a j * TS.frame.frameMatrix j m + TS.anchor a (TS.frame.frameMatrix j m))) -
      ∑ b, TS.frame.frameMatrix j b * (lam b i * TS.frame.frameMatrix i m + TS.anchor b (TS.frame.frameMatrix i m))
  have evh : ∀ j a, S.residueEval (TS.frameLift j a) = TS.frame.frameMatrix j a := fun j a => (hT.frameLift_ev j a).2.1
  have evXh : ∀ a j m, S.residueEval (TS.derivBasis a (TS.frameLift j m)) = TS.anchor a (TS.frame.frameMatrix j m) := fun a j m => by
    rw [← (hT.anchor_eq_ev a _ (h_mem_boundaryNormalization hT j m)).2, evh]
  have hGev : ∀ i j m, S.residueEval (Gp i j m) = G i j m := by
    intro i j m
    let H := evAlgHom_of_isStdRg hS
    let lf : ∀ x : E, x ∈ S.kummerNormalization → S.strictHenselization := fun x hx => ⟨x, hosh hx⟩
    have hlf : ∀ x hx, H (lf x hx) = S.residueEval x := fun x hx => rfl
    let Gs : S.strictHenselization :=
      (∑ a, ∑ b, lf _ (h_mem_boundaryNormalization hT i a) * lf _ (h_mem_boundaryNormalization hT j b) * lf _ (hC a b m)) +
        (∑ a, lf _ (h_mem_boundaryNormalization hT i a) * (lf _ (hL a j).1 * lf _ (h_mem_boundaryNormalization hT j m) + lf _ (hXh a j m))) -
        ∑ b, lf _ (h_mem_boundaryNormalization hT j b) * (lf _ (hL b i).1 * lf _ (h_mem_boundaryNormalization hT i m) + lf _ (hXh b i m))
    have hGs : (Gs : E) = Gp i j m := by
      simp only [Gs, Gp, lf, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, AddMemClass.coe_add,
        AddSubgroupClass.coe_sub]
    rw [← hGs]
    show H Gs = G i j m
    simp only [Gs, map_add, map_sub, map_sum, map_mul, hlf, evh, evXh, hCev, (hL _ _).2.2, G, lam]
  have hevc : ∀ i j l, S.residueEval (c i j l) =
      ∑ m, G i j m * S.residueEval (TS.frameLift⁻¹ m l) * S.frame.valuePow (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) := by
    intro i j l
    have hm1 : ∀ m, Gp i j m * TS.frameLift⁻¹ m l ∈ S.strictHenselization := fun m =>
      S.strictHenselization.mul_mem (hosh (hGpO i j m)) (o_le_strictHensel_of_isStdRg hS (hinvO m l))
    have hXo : S.liftedMonomial (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) ∈ S.strictHenselization :=
      (CodimOne.CurvesInputs.X_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg hS h1 (hγs i j l)).1
    simp only [c]
    rw [ev_finsetSum hS _ _ fun m _ => S.strictHenselization.mul_mem (hm1 m) hXo]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hS.residueEval_mul _ (hm1 m) _ hXo, hS.residueEval_mul _ (hosh (hGpO i j m)) _ (o_le_strictHensel_of_isStdRg hS (hinvO m l)),
      hGev, CodimOne.CurvesInputs.ev_X_of_coefficientFieldLifts_of_isStdRg hS h1 (hγs i j l)]

  have hevsum : ∀ m m', ∑ l, S.residueEval (TS.frameLift⁻¹ m l) * TS.frame.frameMatrix l m' = if m = m' then 1 else 0 := by
    intro m m'
    have hmem : ∀ l, TS.frameLift⁻¹ m l * TS.frameLift l m' ∈ S.strictHenselization := fun l =>
      S.strictHenselization.mul_mem (o_le_strictHensel_of_isStdRg hS (hinvO m l)) (h_mem_Osh hT l m')
    have e := congrArg S.residueEval (hsum1 m m')
    rw [ev_finsetSum hS _ _ fun l _ => hmem l] at e
    simp_rw [hS.residueEval_mul _ (o_le_strictHensel_of_isStdRg hS (hinvO _ _)) _ (h_mem_Osh hT _ _), evh] at e
    rw [e]; split_ifs
    · exact CodimOne.CurvesInputs.ev_one_of_isStdRg hS
    · exact CodimOne.CurvesInputs.ev_zero_of_isStdRg hS
  have hxs : ∀ i j l, S.frame.valuePow (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l) * S.frame.valuePow (TS.frame.frameExponent l) =
      S.frame.valuePow (TS.frame.frameExponent i) * S.frame.valuePow (TS.frame.frameExponent j) := fun i j l => by
    rw [← hF.valuePow_add _ (hγs i j l) _ (hγ l), sub_add_cancel, hF.valuePow_add _ (hγ i) _ (hγ j)]
  have hxne : ∀ i, S.frame.valuePow (TS.frame.frameExponent i) ≠ 0 := fun i => hF.valuePow_ne_zero _ (hγ i)
  have hbrk : ∀ i j, TS.toCoordData.algebroid.bracket (TS.frame.scaledFrameMatrix S.frame i) (TS.frame.scaledFrameMatrix S.frame j) =
      ∑ l, S.residueEval (c i j l) • TS.frame.scaledFrameMatrix S.frame l := by
    intro i j
    refine funext fun (m' : Fin TS.ρ) => ?_
    have hR : (∑ l, S.residueEval (c i j l) • TS.frame.scaledFrameMatrix S.frame l) m' =
        S.frame.valuePow (TS.frame.frameExponent i) * S.frame.valuePow (TS.frame.frameExponent j) * G i j m' := by
      have e1 : (∑ l, S.residueEval (c i j l) • TS.frame.scaledFrameMatrix S.frame l) m' = ∑ l, S.residueEval (c i j l) * TS.frame.scaledFrameMatrix S.frame l m' :=
        pi_sum_smul_apply _ _ _
      rw [e1]
      simp only [hevc]
      calc ∑ l, (∑ m, G i j m * S.residueEval (TS.frameLift⁻¹ m l) * S.frame.valuePow (TS.frame.frameExponent i + TS.frame.frameExponent j - TS.frame.frameExponent l)) *
            TS.frame.scaledFrameMatrix S.frame l m'
          = ∑ m, G i j m * (∑ l : Fin TS.ρ, S.residueEval (TS.frameLift⁻¹ m l) * TS.frame.frameMatrix l m') *
              (S.frame.valuePow (TS.frame.frameExponent i) * S.frame.valuePow (TS.frame.frameExponent j)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
            rw [← hxs i j l]
            show _ * (S.frame.valuePow (TS.frame.frameExponent l) * TS.frame.frameMatrix l m') = _
            ring
        _ = ∑ m, G i j m * (if m = m' then (1 : Ω) else 0) *
              (S.frame.valuePow (TS.frame.frameExponent i) * S.frame.valuePow (TS.frame.frameExponent j)) :=
            Finset.sum_congr rfl fun m _ =>
              congrArg (fun t => G i j m * t * (S.frame.valuePow (TS.frame.frameExponent i) * S.frame.valuePow (TS.frame.frameExponent j))) (hevsum m m')
        _ = _ := by
            rw [Finset.sum_eq_single m' (fun m _ hm => by rw [if_neg hm, mul_zero, zero_mul]) (by simp), if_pos rfl]
            ring
    rw [hR]
    have hanc : ∀ a, TS.anchor a (S.frame.valuePow (TS.frame.frameExponent j)) = lam a j * S.frame.valuePow (TS.frame.frameExponent j) := fun a =>
      (div_mul_cancel₀ _ (hxne j)).symm
    have hanc' : ∀ a, TS.anchor a (S.frame.valuePow (TS.frame.frameExponent i)) = lam a i * S.frame.valuePow (TS.frame.frameExponent i) := fun a =>
      (div_mul_cancel₀ _ (hxne i)).symm
    change (∑ a, ∑ b, TS.frame.scaledFrameMatrix S.frame i a * TS.frame.scaledFrameMatrix S.frame j b * TS.structConst a b m') +
        (∑ a, TS.frame.scaledFrameMatrix S.frame i a • TS.anchor a) (TS.frame.scaledFrameMatrix S.frame j m') -
        (∑ a, TS.frame.scaledFrameMatrix S.frame j a • TS.anchor a) (TS.frame.scaledFrameMatrix S.frame i m') = _
    rw [derivation_sum_apply, derivation_sum_apply]
    simp only [Derivation.smul_apply, TerminalFrame.scaledFrameMatrix, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, hanc, hanc', G, mul_add, mul_sub,
      Finset.mul_sum]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    · exact Finset.sum_congr rfl fun b _ => by ring

  obtain ⟨-, cb, hcb, hbr⟩ := tauBasis_integral_bracketClosed_of_tauIsNorm S.residueField S.frame (tau_isNorm S.residueField S.frame) hS.frame_standard Ξ TS.toCoordData
    hT.isTerminalData (TS.frame.scaledFrameMatrix S.frame) hT.isTerminalFrame.scaledFrameMatrix_isLatticeBasis
  have hevcb : ∀ i j l, S.residueEval (c i j l) = cb i j l := by
    intro i j
    have := coeffs_eq_of_rows_of_isUnit_det (TS.frame.scaledFrameMatrix S.frame) hT.isTerminalFrame.scaledFrameMatrix_isLatticeBasis.1 _ _ ((hbrk i j).symm.trans (hbr i j))
    exact fun l => congrFun this l
  refine ⟨c, fun i j => ⟨(hK2 i j).trans (hK3 i j).symm, fun l => ⟨?_, ?_, ?_⟩, hbrk i j⟩⟩
  · rw [hK4]
    exact S.kummerNormalization.sum_mem fun m _ => S.kummerNormalization.mul_mem (hGpO i j m) (o_le_oSharp_of_isStdRg hS (hinvO m l))
  · obtain ⟨a, -, ha⟩ := hK5 i j l
    exact ⟨a, by rw [hK4]; exact ha⟩
  · show (0 : EReal) ≤ addVal (S.residueEval (c i j l))
    rw [hevcb]
    exact (nu_nonneg_iff_norm_le_one _).2 (hcb i j l)

end Foliation.AllRanks.Local.TerminalCase
