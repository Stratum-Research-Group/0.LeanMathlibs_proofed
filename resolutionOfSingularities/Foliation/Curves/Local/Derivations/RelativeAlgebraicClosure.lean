import Foliation.Curves.Local.Derivations.LocalDerivationStatements

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem mem_relAlgClosure_iff (E : IntermediateField k Ω) (a : Ω) : a ∈ relAlgClosure E ↔ IsIntegral E a := by
  unfold relAlgClosure
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff']

theorem le_relAlgClosure (E : IntermediateField k Ω) : E ≤ relAlgClosure E := by
  intro a ha
  rw [mem_relAlgClosure_iff]
  have : IsIntegral E (algebraMap E Ω ⟨a, ha⟩) := isIntegral_algebraMap
  simpa using this

theorem isIntegral_of_intermediateField_le {E E' : IntermediateField k Ω} (h : E ≤ E') {a : Ω}
    (ha : IsIntegral E a) : IsIntegral E' a := by
  have := IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id Ω)
    (by ext x; rfl) ha
  simpa using this

theorem relAlgClosure_mono {E E' : IntermediateField k Ω} (h : E ≤ E') : relAlgClosure E ≤ relAlgClosure E' := by
  intro a ha
  rw [mem_relAlgClosure_iff] at ha ⊢
  exact isIntegral_of_intermediateField_le h ha

theorem relAlgClosure_relAlgClosure_le (E : IntermediateField k Ω) : relAlgClosure (relAlgClosure E) ≤ relAlgClosure E := by
  intro a ha
  rw [mem_relAlgClosure_iff] at ha ⊢
  let φ : relAlgClosure E →+* algebraicClosure E Ω :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h2 : IsIntegral (algebraicClosure E Ω) a := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (by ext x; rfl) ha
    simpa using this
  exact isIntegral_trans a h2

theorem relAlgClosure_relAlgClosure (E : IntermediateField k Ω) : relAlgClosure (relAlgClosure E) = relAlgClosure E :=
  le_antisymm (relAlgClosure_relAlgClosure_le E) (le_relAlgClosure _)

theorem mem_relAlgClosure_of_pow {E : IntermediateField k Ω} {y : Ω} {n : ℕ} (hn : 0 < n)
    (hy : y ^ n ∈ E) : y ∈ relAlgClosure E := by
  rw [mem_relAlgClosure_iff]
  refine ⟨X ^ n - C ⟨y ^ n, hy⟩, monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [eval₂_sub]

theorem relAlgClosure_le_relAlgClosure_of_le_relAlgClosure {E E' : IntermediateField k Ω} (h : E ≤ relAlgClosure E') : relAlgClosure E ≤ relAlgClosure E' :=
  (relAlgClosure_mono h).trans (relAlgClosure_relAlgClosure_le E')

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem addValReal_x_mem_divisibleValueGroup (hF : F.IsMonomialFrame) (i : Fin F.valueRank) : addValReal (F.valueCoord i) ∈ divisibleValueGroup K :=
  Submodule.subset_span ⟨F.valueCoord i, ⟨hF.valueCoord_mem i, hF.valueCoord_ne_zero i⟩, rfl⟩

theorem xpow_zero (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h0 : (0 : ℝ) ∈ divisibleValueGroup K := (divisibleValueGroup K).zero_mem
  have h := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at h
  exact mul_left_cancel₀ (hF.valuePow_ne_zero 0 h0) (h.symm.trans (mul_one _).symm)

theorem xpow_neg (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    F.valuePow (-γ) = (F.valuePow γ)⁻¹ := by
  have h := hF.valuePow_add γ hγ (-γ) (neg_mem hγ)
  rw [add_neg_cancel, xpow_zero hF] at h
  exact (inv_eq_of_mul_eq_one_right h.symm).symm

theorem xpow_sub (hF : F.IsMonomialFrame) {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    F.valuePow (γ - δ) = F.valuePow γ / F.valuePow δ := by
  rw [sub_eq_add_neg, hF.valuePow_add γ hγ (-δ) (neg_mem hδ), xpow_neg hF hδ, div_eq_mul_inv]

theorem xpow_zsmul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℤ) :
    F.valuePow (n • γ) = F.valuePow γ ^ n := by
  have hne := hF.valuePow_ne_zero γ hγ
  induction n using Int.induction_on with
  | zero => rw [zero_smul, xpow_zero hF, zpow_zero]
  | succ n ih =>
    rw [add_smul, one_smul, hF.valuePow_add _ (zsmul_mem hγ _) γ hγ, ih, zpow_add_one₀ hne]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, hF.valuePow_add _ (zsmul_mem hγ _) _ (neg_mem hγ), ih,
      xpow_neg hF hγ, zpow_sub_one₀ hne]

theorem xpow_nsmul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) :
    F.valuePow (n • γ) = F.valuePow γ ^ n := by
  have := xpow_zsmul hF hγ (n : ℤ)
  rwa [natCast_zsmul, zpow_natCast] at this

theorem x_mem_frameField (i : Fin F.valueRank) : F.valueCoord i ∈ frameField F :=
  IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)

theorem t_mem_frameField (j : Fin F.residueTrdeg) : F.residueCoord j ∈ frameField F :=
  IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)

theorem xpow_mem_frameFieldAlgClosure (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ frameFieldAlgClosure F := by
  refine (Submodule.span_induction (p := fun x _ => x ∈ divisibleValueGroup K ∧ F.valuePow x ∈ frameFieldAlgClosure F)
    ?_ ?_ ?_ ?_ (hF.valueCoord_span γ hγ)).2
  · rintro _ ⟨i, rfl⟩
    refine ⟨addValReal_x_mem_divisibleValueGroup hF i, ?_⟩
    rw [hF.valuePow_valueCoord]
    exact le_relAlgClosure _ (x_mem_frameField i)
  · exact ⟨(divisibleValueGroup K).zero_mem, by rw [xpow_zero hF]; exact one_mem _⟩
  · rintro x y - - ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨add_mem hx hy, by rw [hF.valuePow_add x hx y hy]; exact mul_mem hx' hy'⟩
  · rintro a x - ⟨hx, hx'⟩
    have hax : a • x ∈ divisibleValueGroup K := Submodule.smul_mem _ a hx
    refine ⟨hax, ?_⟩
    apply relAlgClosure_relAlgClosure_le
    apply mem_relAlgClosure_of_pow a.den_pos
    have key : ((a.den : ℤ) • (a • x) : ℝ) = a.num • x := by
      rw [zsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc]
      congr 1
      have := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num a)
      push_cast at this
      exact this
    rw [← zpow_natCast, ← xpow_zsmul hF hax, key, xpow_zsmul hF hx]
    exact zpow_mem hx' _

theorem BlockTower.L_zero (T : BlockTower Ω) (F : MonomialFrame K) : T.stageField F 0 = frameFieldAlgClosure F := rfl

theorem BlockTower.L_succ_of_lt (T : BlockTower Ω) (F : MonomialFrame K) {j : ℕ} (hj : j < T.numBlocks) :
    T.stageField F (j + 1) = relAlgClosureAdjoin (T.stageField F j) (Set.range (T.generator ⟨j, hj⟩)) := by
  simp only [stageField, dif_pos hj]

theorem BlockTower.L_succ_of_not_lt (T : BlockTower Ω) (F : MonomialFrame K) {j : ℕ} (hj : ¬ j < T.numBlocks) :
    T.stageField F (j + 1) = T.stageField F j := by
  simp only [stageField, dif_neg hj]

theorem le_relAlgClosureAdjoin (L : IntermediateField k Ω) (s : Set Ω) : L ≤ relAlgClosureAdjoin L s := fun a ha =>
  le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inl ha))

theorem subset_relAlgClosureAdjoin (L : IntermediateField k Ω) (s : Set Ω) : s ⊆ relAlgClosureAdjoin L s := fun _ ha =>
  le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ha))

theorem BlockTower.L_le_succ (T : BlockTower Ω) (F : MonomialFrame K) (j : ℕ) : T.stageField F j ≤ T.stageField F (j + 1) := by
  by_cases hj : j < T.numBlocks
  · rw [T.L_succ_of_lt F hj]; exact le_relAlgClosureAdjoin _ _
  · rw [T.L_succ_of_not_lt F hj]

theorem BlockTower.L_mono (T : BlockTower Ω) (F : MonomialFrame K) : Monotone (T.stageField F) :=
  monotone_nat_of_le_succ (T.L_le_succ F)

theorem BlockTower.y_mem_L_succ (T : BlockTower Ω) (F : MonomialFrame K) (j : Fin T.numBlocks) (t : Fin (T.blockLen j)) :
    T.generator j t ∈ T.stageField F (j.val + 1) := by
  rw [T.L_succ_of_lt F j.isLt]
  exact subset_relAlgClosureAdjoin _ _ ⟨t, rfl⟩

theorem residueCoordAlgClosure_le_frameFieldAlgClosure : residueCoordAlgClosure F ≤ frameFieldAlgClosure F := by
  apply relAlgClosure_mono
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact t_mem_frameField j

theorem frameFieldAlgClosure_le_Ka (hF : F.IsMonomialFrame) : frameFieldAlgClosure F ≤ algClosureInCompletion K := by
  apply relAlgClosure_mono
  unfold frameField
  rw [IntermediateField.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact hF.valueCoord_mem i
  · exact hF.residueCoord_mem j

theorem BlockTower.L_le_Ka (T : BlockTower Ω) (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) :
    ∀ j, T.stageField F j ≤ algClosureInCompletion K := by
  intro j
  induction j with
  | zero => exact frameFieldAlgClosure_le_Ka hF
  | succ j ih =>
    by_cases hj : j < T.numBlocks
    · rw [T.L_succ_of_lt F hj]
      apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset ih ?_
      rintro _ ⟨t, rfl⟩
      exact (hT ⟨j, hj⟩).2.1 t
    · rw [T.L_succ_of_not_lt F hj]; exact ih

end Foliation.Curves.Local.Derivations
