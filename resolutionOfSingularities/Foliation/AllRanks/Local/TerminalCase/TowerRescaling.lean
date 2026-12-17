import Foliation.AllRanks.Local.TerminalCase.Statement.FrameAndLattices
import Foliation.Curves.Local.Derivations.FrameTowerBasics

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ereal_add_coe_sub (x : EReal) (r : ℝ) : x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe v => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

theorem ereal_add_coe_le_iff (x y : EReal) (r : ℝ) : x + (r : EReal) ≤ y + (r : EReal) ↔ x ≤ y := by
  constructor
  · intro h
    have := add_le_add h (le_refl ((-r : ℝ) : EReal))
    rwa [ereal_add_coe_sub, ereal_add_coe_sub] at this
  · intro h; exact add_le_add h le_rfl

theorem ereal_add_coe_lt_iff (x y : EReal) (r : ℝ) : x + (r : EReal) < y + (r : EReal) ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, ereal_add_coe_le_iff, ereal_add_coe_le_iff]

theorem ereal_add_coe_inj (x y : EReal) (r : ℝ) : x + (r : EReal) = y + (r : EReal) ↔ x = y := by
  constructor
  · intro h; exact le_antisymm ((ereal_add_coe_le_iff _ _ r).1 h.le) ((ereal_add_coe_le_iff _ _ r).1 h.ge)
  · intro h; rw [h]

theorem ereal_iSup_add_coe {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨆ i, (f i + (r : EReal))) = (⨆ i, f i) + (r : EReal) := by
  apply le_antisymm
  · exact iSup_le fun i => add_le_add (le_iSup f i) le_rfl
  · have h : (⨆ i, f i) ≤ (⨆ i, (f i + (r : EReal))) + ((-r : ℝ) : EReal) := by
      refine iSup_le fun i => ?_
      rw [← ereal_add_coe_sub (f i) r]
      exact add_le_add (le_iSup (fun i => f i + (r : EReal)) i) le_rfl
    have := add_le_add h (le_refl (r : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at this

theorem ereal_sub_coe (x : EReal) (r : ℝ) : x - (r : EReal) = x + ((-r : ℝ) : EReal) := by
  rw [sub_eq_add_neg, EReal.coe_neg]

theorem ereal_sub_coe_ne_top (x : EReal) (r : ℝ) : x - (r : EReal) ≠ ⊤ ↔ x ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe v => simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, iff_true]; rw [← EReal.coe_sub]; exact EReal.coe_ne_top _

theorem ereal_sub_sub_coe (x : EReal) (g ρ : ℝ) : x - (g : EReal) - ((ρ - g : ℝ) : EReal) = x - (ρ : EReal) := by
  induction x using EReal.rec with
  | bot => rw [EReal.bot_sub, EReal.bot_sub, EReal.bot_sub]
  | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe v => rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring

theorem nu_mul_eq_add (a b : Ω) : addVal (a * b) = addVal a + addVal b := by
  by_cases ha : a = 0
  · simp [ha, addVal, EReal.top_add_of_ne_bot]
    by_cases hb : b = 0 <;> simp [hb]
  by_cases hb : b = 0
  · simp [hb, addVal]
    simp [ha]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [addVal, ha, hb, hab, if_false, norm_mul]
  rw [← EReal.coe_add]; congr 1
  rw [Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)]; ring

theorem nu_eq_addValReal_of_ne_zero {a : Ω} (ha : a ≠ 0) : addVal a = ((addValReal a : ℝ) : EReal) := by
  simp [addVal, ha, addValReal]

theorem br_mul (M : IntermediateField k Ω) {c : Ω} (hc : c ∈ M) (hc0 : c ≠ 0) (h : Ω) :
    breadth M (c * h) = breadth M h + ((addValReal c : ℝ) : EReal) := by
  unfold breadth
  rw [← ereal_iSup_add_coe]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    have ha' : c⁻¹ * (a : Ω) ∈ M := M.mul_mem (M.inv_mem hc) a.2
    refine le_trans ?_ (le_iSup (fun a : M => addVal (h - (a : Ω)) + ((addValReal c : ℝ) : EReal)) ⟨_, ha'⟩)
    have e : c * h - (a : Ω) = c * (h - c⁻¹ * (a : Ω)) := by field_simp
    rw [e, nu_mul_eq_add, nu_eq_addValReal_of_ne_zero hc0, add_comm]
  · refine iSup_le fun a => ?_
    have ha' : c * (a : Ω) ∈ M := M.mul_mem hc a.2
    refine le_trans ?_ (le_iSup (fun a : M => addVal (c * h - (a : Ω))) ⟨_, ha'⟩)
    have e : c * h - c * (a : Ω) = c * (h - (a : Ω)) := by ring
    show addVal (h - (a : Ω)) + ((addValReal c : ℝ) : EReal) ≤ addVal (c * h - c * (a : Ω))
    rw [e, nu_mul_eq_add, nu_eq_addValReal_of_ne_zero hc0, add_comm]

theorem adjoin_scale (M : IntermediateField k Ω) {q : ℕ} (c y : Fin q → Ω) (hc : ∀ t, c t ∈ M)
    (hc0 : ∀ t, c t ≠ 0) (S : Set (Fin q)) :
    IntermediateField.adjoin k ((M : Set Ω) ∪ (fun t => c t * y t) '' S) =
      IntermediateField.adjoin k ((M : Set Ω) ∪ y '' S) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl hz)
    · exact mul_mem (IntermediateField.subset_adjoin _ _ (Or.inl (hc t)))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, ht, rfl⟩))
  · rw [IntermediateField.adjoin_le_iff]
    rintro z (hz | ⟨t, ht, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl hz)
    · have e : y t = (c t)⁻¹ * (c t * y t) := by field_simp [hc0 t]
      rw [e]
      exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ (Or.inl (hc t))))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, ht, rfl⟩))

theorem relAlgClosureAdjoin_scale (M : IntermediateField k Ω) {q : ℕ} (c y : Fin q → Ω) (hc : ∀ t, c t ∈ M)
    (hc0 : ∀ t, c t ≠ 0) (S : Set (Fin q)) :
    relAlgClosureAdjoin M ((fun t => c t * y t) '' S) = relAlgClosureAdjoin M (y '' S) := by
  unfold relAlgClosureAdjoin; rw [adjoin_scale M c y hc hc0 S]

theorem relAlgClosureAdjoin_scale_range (M : IntermediateField k Ω) {q : ℕ} (c y : Fin q → Ω) (hc : ∀ t, c t ∈ M)
    (hc0 : ∀ t, c t ≠ 0) :
    relAlgClosureAdjoin M (Set.range fun t => c t * y t) = relAlgClosureAdjoin M (Set.range y) := by
  rw [← Set.image_univ, ← Set.image_univ]; exact relAlgClosureAdjoin_scale M c y hc hc0 _

theorem algIndep_scale (M : IntermediateField k Ω) {q : ℕ} (c : Fin q → M) (hc0 : ∀ t, c t ≠ 0)
    (y : Fin q → Ω) (hy : AlgebraicIndependent M y) :
    AlgebraicIndependent M (fun t => (c t : Ω) * y t) := by
  rw [algebraicIndependent_iff_injective_aeval] at hy ⊢
  let φ : MvPolynomial (Fin q) M →ₐ[M] MvPolynomial (Fin q) M :=
    MvPolynomial.aeval (fun t => MvPolynomial.C (c t) * MvPolynomial.X t)
  let ψ : MvPolynomial (Fin q) M →ₐ[M] MvPolynomial (Fin q) M :=
    MvPolynomial.aeval (fun t => MvPolynomial.C (c t)⁻¹ * MvPolynomial.X t)
  have hψφ : ψ.comp φ = AlgHom.id M _ := by
    apply MvPolynomial.algHom_ext; intro t
    simp only [φ, ψ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      AlgHom.id_apply]
    rw [← mul_assoc, MvPolynomial.algebraMap_eq, ← map_mul, mul_inv_cancel₀ (hc0 t), map_one, one_mul]
  have hinj : Function.Injective φ := by
    intro a b h
    have := congrArg ψ h
    simpa [← AlgHom.comp_apply, hψφ] using this
  have e : (MvPolynomial.aeval (fun t => (c t : Ω) * y t) : MvPolynomial (Fin q) M →ₐ[M] Ω) =
      (MvPolynomial.aeval y).comp φ := by
    apply MvPolynomial.algHom_ext; intro t
    simp [φ, MvPolynomial.aeval_X]
  rw [e]
  exact hy.comp hinj

theorem algIndep_scale_iff (M : IntermediateField k Ω) {q : ℕ} (c : Fin q → M) (hc0 : ∀ t, c t ≠ 0)
    (y : Fin q → Ω) :
    AlgebraicIndependent M (fun t => (c t : Ω) * y t) ↔ AlgebraicIndependent M y := by
  refine ⟨fun h => ?_, algIndep_scale M c hc0 y⟩
  have h2 := algIndep_scale M (fun t => (c t)⁻¹) (fun t => inv_ne_zero (hc0 t)) _ h
  have e : (fun t => (((c t)⁻¹ : M) : Ω) * ((c t : Ω) * y t)) = y := by
    funext t
    have : (c t : Ω) ≠ 0 := by exact_mod_cast hc0 t
    rw [IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ this, one_mul]
  rwa [e] at h2

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Std
variable (hstd : IsStandardFramedSetup K F)
include hstd

theorem isFrame_of_std : F.IsMonomialFrame := hstd.2

theorem xpow_mem_tower_L (T : BlockTower Ω) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (j : ℕ) : F.valuePow γ ∈ T.stageField F j :=
  BlockTower.L_mono T F (Nat.zero_le j) ((towerFieldsBasicFacts K F hstd).1 γ hγ)

theorem rescaledTower_L (T : BlockTower Ω) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K) :
    ∀ j, (rescaledTower F T g).stageField F j = T.stageField F j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases hj : j < T.numBlocks
    · rw [BlockTower.L_succ_of_lt _ F (show j < (rescaledTower F T g).numBlocks from hj), BlockTower.L_succ_of_lt _ F hj, ih]
      show relAlgClosureAdjoin (T.stageField F j) (Set.range fun t => F.valuePow (-(g ⟨⟨j, hj⟩, t⟩)) * T.generator ⟨j, hj⟩ t) = _
      exact relAlgClosureAdjoin_scale_range _ _ _ (fun t => xpow_mem_tower_L hstd T (neg_mem (hg _)) j)
        (fun t => hstd.2.valuePow_ne_zero _ (neg_mem (hg _)))
    · rw [BlockTower.L_succ_of_not_lt _ F (show ¬ j < (rescaledTower F T g).numBlocks from hj), BlockTower.L_succ_of_not_lt _ F hj, ih]

theorem addValReal_xpow {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : addValReal (F.valuePow γ) = γ := hstd.2.addValReal_valuePow γ hγ

theorem rescaledTower_b (T : BlockTower Ω) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K) (p : T.Index) :
    (rescaledTower F T g).breadthAt F p = T.breadthAt F p - ((g p : ℝ) : EReal) := by
  unfold BlockTower.breadthAt
  rw [rescaledTower_L hstd T g hg]
  show breadth (T.stageField F p.1) (F.valuePow (-(g p)) * T.elemAt p) = _
  rw [br_mul _ (xpow_mem_tower_L hstd T (neg_mem (hg p)) _) (hstd.2.valuePow_ne_zero _ (neg_mem (hg p))),
    addValReal_xpow hstd (neg_mem (hg p)), ereal_sub_coe]

theorem isBreadthBlock_scale (M : IntermediateField k Ω) (hM : frameFieldAlgClosure F ≤ M) {q : ℕ} (y : Fin q → Ω)
    (g : Fin q → ℝ) (hg : ∀ t, g t ∈ divisibleValueGroup K) :
    IsBreadthBlock K M (fun t => F.valuePow (-(g t)) * y t) ↔ IsBreadthBlock K M y := by
  have hc : ∀ t, F.valuePow (-(g t)) ∈ M := fun t => hM ((towerFieldsBasicFacts K F hstd).1 _ (neg_mem (hg t)))
  have hc0 : ∀ t, F.valuePow (-(g t)) ≠ 0 := fun t => hstd.2.valuePow_ne_zero _ (neg_mem (hg t))
  have hKa : ∀ t, F.valuePow (-(g t)) ∈ algClosureInCompletion K := fun t => hstd.2.valuePow_mem _ (neg_mem (hg t))
  have hyKa : ∀ t, (F.valuePow (-(g t)) * y t ∈ algClosureInCompletion K ↔ y t ∈ algClosureInCompletion K) := by
    intro t; constructor
    · intro h
      have e : y t = (F.valuePow (-(g t)))⁻¹ * (F.valuePow (-(g t)) * y t) := by field_simp [hc0 t]
      rw [e]; exact mul_mem (inv_mem (hKa t)) h
    · intro h; exact mul_mem (hKa t) h
  have hind : AlgebraicIndependent M (fun t => F.valuePow (-(g t)) * y t) ↔ AlgebraicIndependent M y :=
    algIndep_scale_iff M (fun t => ⟨_, hc t⟩) (fun t h => hc0 t (congrArg Subtype.val h)) y
  have hbr : ∀ t : Fin q, (breadth M (F.valuePow (-(g t)) * y t) =
      breadth (relAlgClosureAdjoin M ((fun t => F.valuePow (-(g t)) * y t) '' {s | s < t})) (F.valuePow (-(g t)) * y t) ↔
      breadth M (y t) = breadth (relAlgClosureAdjoin M (y '' {s | s < t})) (y t)) := by
    intro t
    rw [relAlgClosureAdjoin_scale M _ y hc hc0, br_mul M (hc t) (hc0 t),
      br_mul _ (le_relAlgClosureAdjoin M _ (hc t)) (hc0 t), ereal_add_coe_inj]
  unfold IsBreadthBlock
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, fun t => (hyKa t).1 (h1 t), hind.1 h2, fun t => (hbr t).1 (h3 t)⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, fun t => (hyKa t).2 (h1 t), hind.2 h2, fun t => (hbr t).2 (h3 t)⟩

theorem rescaledTower_isTower (T : BlockTower Ω) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K) :
    T.IsBlockTower F ↔ (rescaledTower F T g).IsBlockTower F := by
  unfold BlockTower.IsBlockTower
  refine forall_congr' fun j => ?_
  rw [rescaledTower_L hstd T g hg]
  exact (isBreadthBlock_scale hstd _ (BlockTower.L_mono T F (Nat.zero_le _)) (T.generator j) (fun t => g ⟨j, t⟩)
    (fun t => hg _)).symm

theorem rescaledTower_isMaxThick (T : BlockTower Ω) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K) :
    T.IsMaximalThick F ↔ (rescaledTower F T g).IsMaximalThick F := by
  unfold BlockTower.IsMaximalThick BlockTower.IsThick
  rw [rescaledTower_isTower hstd T g hg]
  have h2 : (∀ p : T.Index, T.breadthAt F p ≠ ⊤) ↔ ∀ p : (rescaledTower F T g).Index, (rescaledTower F T g).breadthAt F p ≠ ⊤ :=
    forall_congr' fun p => by rw [rescaledTower_b hstd T g hg, ereal_sub_coe_ne_top]
  rw [h2]
  show _ ∧ _ ∧ (∀ z ∈ K, breadth (T.stageField F T.numBlocks) z = ⊤) ↔ _ ∧ _ ∧ (∀ z ∈ K, breadth ((rescaledTower F T g).stageField F T.numBlocks) z = ⊤)
  rw [rescaledTower_L hstd T g hg]

theorem exists_monomialProd_pow_mul_xpow_mem_R_zero (T : BlockTower Ω) (c : TowerChart F T) (hb : c.toBaseChart.IsBaseChart) {g : ℝ} (hg : g ∈ c.lattice) :
    ∃ M : ℕ, c.monomialProd ^ M * F.valuePow g ∈ c.stageRing 0 ∧ c.monomialProd ^ M * F.valuePow (-g) ∈ c.stageRing 0 := by
  have hF := hstd.2
  have hxp : ∀ i, c.monomial i ∈ c.stageRing 0 := fun i =>
    subset_henselizationIn' (k := k) _ (Or.inr ⟨i, rfl⟩)
  have hprod : c.monomialProd ∈ c.stageRing 0 := by
    unfold TowerChart.monomialProd; exact prod_mem fun i _ => hxp i
  have hLatG : ∀ x ∈ c.lattice, x ∈ divisibleValueGroup K := by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun x _ => x ∈ divisibleValueGroup K) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩; exact hb.exponent_mem i
    · exact zero_mem _
    · intro a b _ _ ha hb'; exact add_mem ha hb'
    · intro a _ ha; exact neg_mem ha
  refine AddSubgroup.closure_induction
    (p := fun x _ => ∃ M : ℕ, c.monomialProd ^ M * F.valuePow x ∈ c.stageRing 0 ∧ c.monomialProd ^ M * F.valuePow (-x) ∈ c.stageRing 0)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩
    refine ⟨1, ?_, ?_⟩
    · exact mul_mem (by simpa using hprod) (hxp i)
    · have hne : F.valuePow (c.exponent i) ≠ 0 := hF.valuePow_ne_zero _ (hb.exponent_mem i)
      have e : c.monomialProd ^ 1 * F.valuePow (-(c.exponent i)) = ∏ i' ∈ Finset.univ.erase i, c.monomial i' := by
        rw [pow_one, xpow_neg hF (hb.exponent_mem i), TowerChart.monomialProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        show F.valuePow (c.exponent i) * _ * _ = _
        field_simp
      rw [e]; exact prod_mem fun i' _ => hxp i'
  · refine ⟨0, ?_, ?_⟩ <;> simp [xpow_zero hF, one_mem]
  · rintro a b ha hb' ⟨M, h1, h2⟩ ⟨M', h1', h2'⟩
    refine ⟨M + M', ?_, ?_⟩
    · rw [hF.valuePow_add a (hLatG a ha) b (hLatG b hb'), pow_add]
      have := mul_mem h1 h1'
      convert this using 1; ring
    · rw [neg_add, hF.valuePow_add _ (neg_mem (hLatG a ha)) _ (neg_mem (hLatG b hb')), pow_add]
      have := mul_mem h2 h2'
      convert this using 1; ring
  · rintro a _ ⟨M, h1, h2⟩
    exact ⟨M, h2, by rwa [neg_neg]⟩

theorem rescaledChart_u (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (hrho : ∀ p, c.radius p ∈ divisibleValueGroup K) (p : T.Index) : (rescaledChart c g).normalizedCoord p = c.normalizedCoord p := by
  have hF := hstd.2
  unfold TowerChart.normalizedCoord
  show (F.valuePow (-(g p)) * T.elemAt p - F.valuePow (-(g p)) * c.center p) / F.valuePow (c.radius p - g p) = _
  rw [sub_eq_add_neg (c.radius p), hF.valuePow_add _ (hrho p) _ (neg_mem (hg p))]
  have h1 := hF.valuePow_ne_zero _ (neg_mem (hg p))
  have h2 := hF.valuePow_ne_zero _ (hrho p)
  field_simp

theorem rescaledChart_R (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (hrho : ∀ p, c.radius p ∈ divisibleValueGroup K) : ∀ j, (rescaledChart c g).stageRing j = c.stageRing j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold TowerChart.stageRing
    by_cases hj : j < T.numBlocks
    · rw [dif_pos (show j < (rescaledTower F T g).numBlocks from hj), dif_pos hj]
      have e : (Set.range fun t => (rescaledChart c g).normalizedCoord ⟨⟨j, hj⟩, t⟩) = Set.range fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩ := by
        congr 1; funext t; exact rescaledChart_u hstd T c g hg hrho _
      rw [e]
      show henselizationIn k (((rescaledChart c g).stageRing j : Set Ω) ∪ _) = henselizationIn k ((c.stageRing j : Set Ω) ∪ _)
      rw [ih]
    · rw [dif_neg (show ¬ j < (rescaledTower F T g).numBlocks from hj), dif_neg hj]
      exact ih

omit hstd in
theorem chart_R_le_succ (T : BlockTower Ω) (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  simp only [TowerChart.stageRing]
  split_ifs
  · exact subset_henselizationIn' (k := k) _ (Or.inl hx)
  · exact hx

omit hstd in
theorem chart_R_zero_le (T : BlockTower Ω) (c : TowerChart F T) : ∀ j, c.stageRing 0 ≤ c.stageRing j := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (chart_R_le_succ T c j)

theorem isBlockData_rescaledTower_rescaledChart_iff (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (j : Fin T.numBlocks) :
    IsBlockData K ((rescaledTower F T g).stageField F j) ((rescaledTower F T g).generator j) ((rescaledChart c g).blockData j) ↔
      IsBlockData K (T.stageField F j) (T.generator j) (c.blockData j) := by
  have hF := hstd.2
  rw [rescaledTower_L hstd T g hg]
  unfold IsBlockData
  refine forall_congr' fun t => ?_
  have hgm := hg ⟨j, t⟩
  have hc := xpow_mem_tower_L hstd T (neg_mem hgm) j
  have hc' := xpow_mem_tower_L hstd T hgm j
  have hc0 := hF.valuePow_ne_zero _ (neg_mem hgm)
  show F.valuePow (-(g ⟨j, t⟩)) * c.center ⟨j, t⟩ ∈ T.stageField F j ∧ c.radius ⟨j, t⟩ - g ⟨j, t⟩ ∈ divisibleValueGroup K ∧
      ((c.radius ⟨j, t⟩ - g ⟨j, t⟩ : ℝ) : EReal) < addVal (F.valuePow (-(g ⟨j, t⟩)) * T.generator j t - F.valuePow (-(g ⟨j, t⟩)) * c.center ⟨j, t⟩) ↔
    c.center ⟨j, t⟩ ∈ T.stageField F j ∧ c.radius ⟨j, t⟩ ∈ divisibleValueGroup K ∧ ((c.radius ⟨j, t⟩ : ℝ) : EReal) < addVal (T.generator j t - c.center ⟨j, t⟩)
  have ea : (F.valuePow (-(g ⟨j, t⟩)) * c.center ⟨j, t⟩ ∈ T.stageField F j) ↔ c.center ⟨j, t⟩ ∈ T.stageField F j := by
    constructor
    · intro h
      have e : c.center ⟨j, t⟩ = (F.valuePow (-(g ⟨j, t⟩)))⁻¹ * (F.valuePow (-(g ⟨j, t⟩)) * c.center ⟨j, t⟩) := by field_simp
      rw [e]; exact mul_mem (inv_mem hc) h
    · intro h; exact mul_mem hc h
  have eg : c.radius ⟨j, t⟩ - g ⟨j, t⟩ ∈ divisibleValueGroup K ↔ c.radius ⟨j, t⟩ ∈ divisibleValueGroup K := by
    constructor
    · intro h; have := add_mem h hgm; simpa using this
    · intro h; exact sub_mem h hgm
  have en : addVal (F.valuePow (-(g ⟨j, t⟩)) * T.generator j t - F.valuePow (-(g ⟨j, t⟩)) * c.center ⟨j, t⟩) =
      addVal (T.generator j t - c.center ⟨j, t⟩) + ((-(g ⟨j, t⟩) : ℝ) : EReal) := by
    rw [← mul_sub, nu_mul_eq_add, nu_eq_addValReal_of_ne_zero hc0, addValReal_xpow hstd (neg_mem hgm), add_comm]
  have el : ((c.radius ⟨j, t⟩ - g ⟨j, t⟩ : ℝ) : EReal) = ((c.radius ⟨j, t⟩ : ℝ) : EReal) + ((-(g ⟨j, t⟩) : ℝ) : EReal) := by
    rw [← EReal.coe_add, sub_eq_add_neg]
  rw [ea, eg, en, el, ereal_add_coe_lt_iff]

theorem rescaledChart_isChart (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (hgl : ∀ p, g p ∈ c.lattice) : (rescaledChart c g).IsTowerChart ↔ c.IsTowerChart := by
  have hF := hstd.2
  constructor
  · intro h
    have hrho : ∀ p, c.radius p ∈ divisibleValueGroup K := by
      intro p
      have := ((h.isBlockData p.1) p.2).2.1
      have h3 : c.radius p - g p ∈ divisibleValueGroup K := this
      have := add_mem h3 (hg p)
      simpa using this
    have hR := rescaledChart_R hstd T c g hg hrho
    refine ⟨h.isBaseChart, fun j => (isBlockData_rescaledTower_rescaledChart_iff hstd T c g hg j).1 (h.isBlockData j), fun p => ?_, fun p => ?_⟩
    · have h1 : c.radius p - g p ∈ c.lattice := h.radius_mem_lattice p
      have := add_mem h1 (hgl p)
      simpa using this
    · obtain ⟨n, hn⟩ := h.center_mem p
      obtain ⟨M, hM1, -⟩ := exists_monomialProd_pow_mul_xpow_mem_R_zero hstd T c h.isBaseChart (hgl p)
      refine ⟨n + M, ?_⟩
      have hn' : c.monomialProd ^ n * (F.valuePow (-(g p)) * c.center p) ∈ c.stageRing p.1.val := by
        rw [← hR]; exact hn
      have := mul_mem (chart_R_zero_le T c p.1.val hM1) hn'
      have hg0 := hF.valuePow_ne_zero _ (hg p)
      have e : c.monomialProd ^ (n + M) * c.center p = c.monomialProd ^ M * F.valuePow (g p) * (c.monomialProd ^ n * (F.valuePow (-(g p)) * c.center p)) := by
        rw [xpow_neg hF (hg p)]; field_simp; ring
      rw [e]; exact this
  · intro h
    have hrho : ∀ p, c.radius p ∈ divisibleValueGroup K := fun p => ((h.isBlockData p.1) p.2).2.1
    have hR := rescaledChart_R hstd T c g hg hrho
    refine ⟨h.isBaseChart, fun j => (isBlockData_rescaledTower_rescaledChart_iff hstd T c g hg j).2 (h.isBlockData j), fun p => ?_, fun p => ?_⟩
    · exact sub_mem (h.radius_mem_lattice p) (hgl p)
    · obtain ⟨n, hn⟩ := h.center_mem p
      obtain ⟨M, -, hM2⟩ := exists_monomialProd_pow_mul_xpow_mem_R_zero hstd T c h.isBaseChart (hgl p)
      refine ⟨n + M, ?_⟩
      show (rescaledChart c g).monomialProd ^ (n + M) * (F.valuePow (-(g p)) * c.center p) ∈ (rescaledChart c g).stageRing p.1.val
      rw [hR]
      have := mul_mem (chart_R_zero_le T c p.1.val hM2) hn
      have e : (rescaledChart c g).monomialProd ^ (n + M) * (F.valuePow (-(g p)) * c.center p) =
          c.monomialProd ^ M * F.valuePow (-(g p)) * (c.monomialProd ^ n * c.center p) := by
        show c.monomialProd ^ (n + M) * _ = _
        ring
      rw [e]; exact this

theorem rescaledChart_eta (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K) :
    (rescaledChart c g).totalGap = c.totalGap := by
  unfold TowerChart.totalGap
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := rescaledTower_b hstd T g hg p
  exact (congrArg (fun x => x - ((c.radius p - g p : ℝ) : EReal)) h).trans (ereal_sub_sub_coe _ _ _)

theorem rescaledRules_meets (T : BlockTower Ω) (c : TowerChart F T) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (hrho : ∀ p, c.radius p ∈ divisibleValueGroup K) (Q : RequirementRules (rescaledTower F T g)) :
    (rescaledRules F g Q).Meets c ↔ Q.Meets (rescaledChart c g) := by
  have hR := rescaledChart_R hstd T c g hg hrho
  unfold RequirementRules.Meets
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  simp only [hR]
  exact Iff.rfl

theorem rescaledRules_isAdmissible (T : BlockTower Ω) (g : T.Index → ℝ) (hg : ∀ p, g p ∈ divisibleValueGroup K)
    (Q : RequirementRules (rescaledTower F T g)) (hQ : Q.IsAdmissible F) : (rescaledRules F g Q).IsAdmissible F := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hQ
  let sh : (T.Index → Ω × ℝ) → (T.Index → Ω × ℝ) := fun d p => (F.valuePow (-(g p)) * (d p).1, (d p).2 - g p)
  have hsh : ∀ j (d d' : T.Index → Ω × ℝ), (∀ p : T.Index, j ≤ p.1.val → d p = d' p) →
      ∀ p : T.Index, j ≤ p.1.val → sh d p = sh d' p := by
    intro j d d' hdd p hp; simp only [sh, hdd p hp]
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_⟩, fun j d => ?_, fun j d => h3 j (sh d), fun j d => h4 j (sh d),
    fun j d => h5 j (sh d)⟩
  · intro d d' hdd; exact (h1 j).1 (sh d) (sh d') (hsh j d d' hdd)
  · intro d d' hdd; exact (h1 j).2.1 (sh d) (sh d') (hsh j d d' hdd)
  · intro d d' hdd; exact (h1 j).2.2.1 (sh d) (sh d') (hsh j d d' hdd)
  · intro d d' hdd; exact (h1 j).2.2.2 (sh d) (sh d') (hsh j d d' hdd)
  · have := h2 j (sh d)
    rw [rescaledTower_L hstd T g hg] at this
    exact this

end Std

theorem towerRescaling_holds (K : IntermediateField k Ω) (F : MonomialFrame K) : RescaledTowerCharts K F := by
  intro hstd T g hg
  refine ⟨rescaledTower_L hstd T g hg, rescaledTower_b hstd T g hg, rescaledTower_isTower hstd T g hg,
    rescaledTower_isMaxThick hstd T g hg, ?_, ?_, fun Q hQ => rescaledRules_isAdmissible hstd T g hg Q hQ⟩
  · intro c hc hgl
    have hrho : ∀ p, c.radius p ∈ divisibleValueGroup K := fun p => ((hc.isBlockData p.1) p.2).2.1
    exact ⟨(rescaledChart_isChart hstd T c g hg hgl).2 hc, rescaledChart_R hstd T c g hg hrho,
      rescaledChart_u hstd T c g hg hrho, rescaledChart_eta hstd T c g hg,
      fun Q => rescaledRules_meets hstd T c g hg hrho Q⟩
  · intro c hc hgl; exact (rescaledChart_isChart hstd T c g hg hgl).1 hc

end Foliation.AllRanks.Local.TerminalCase
