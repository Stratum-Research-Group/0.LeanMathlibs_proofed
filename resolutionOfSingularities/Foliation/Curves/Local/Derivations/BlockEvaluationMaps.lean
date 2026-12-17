import Foliation.Curves.Local.Derivations.ChartRingTowerBasics

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem IsLocalEvaluation.congr {A : Subalgebra k Ω} {B U : Set Ω} {f g : Ω → Ω} (hU : U ⊆ A)
    (hfg : ∀ a ∈ A, g a = f a) (hf : IsLocalEvaluation A B U f) : IsLocalEvaluation A B U g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  refine ⟨fun a ha => hfg a ha ▸ h1 a ha, fun b hb hbA => (hfg b hbA).trans (h2 b hb hbA),
    fun v hv => (hfg v (hU hv)).trans (h3 v hv), fun a ha a' ha' => ?_,
    fun a ha hn => (hfg a ha).symm ▸ h5 a ha hn⟩
  rw [hfg a ha, hfg a' ha', hfg _ (A.add_mem ha ha'), hfg _ (A.mul_mem ha ha')]
  exact h4 a ha a' ha'

theorem localEvaluation_eq_of_unique {A : Subalgebra k Ω} {B U : Set Ω} {f : Ω → Ω} (hf : IsLocalEvaluation A B U f)
    (huniq : ∀ g, IsLocalEvaluation A B U g → ∀ a ∈ A, g a = f a) {a : Ω} (ha : a ∈ A) :
    localEvaluation A B U a = f a := by
  unfold localEvaluation
  rw [dif_pos ⟨f, hf⟩]
  exact huniq _ (Classical.choose_spec (⟨f, hf⟩ : ∃ f, IsLocalEvaluation A B U f)) a ha

namespace TowerChart

variable (c : TowerChart F T)

theorem blockData_u (j : Fin T.numBlocks) : (c.blockData j).normalizedCoord F (T.generator j) = fun t => c.normalizedCoord ⟨j, t⟩ := rfl

theorem isBaseField_L (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F) (j : ℕ) : IsBaseField F (T.stageField F j) := by
  refine ⟨?_, T.L_mono F (Nat.zero_le j), T.L_le_Ka hF hT j⟩
  induction j with
  | zero => exact relAlgClosure_relAlgClosure _
  | succ j ih =>
    by_cases hj : j < T.numBlocks
    · rw [T.L_succ_of_lt F hj]; exact relAlgClosure_relAlgClosure _
    · rw [T.L_succ_of_not_lt F hj]; exact ih

noncomputable abbrev blockEval (j : Fin T.numBlocks) : Ω → Ω := blockEvaluation F (T.stageField F j) (T.generator j) (c.blockData j)

structure EvaluationHypotheses (c : TowerChart F T) : Prop where
  isStandardFramedSetup : IsStandardFramedSetup K F
  blockRingHenselisationOverHenselianBase : BlockRingHenselisationOverHenselianBase K F
  chartRingsRegularHenselisation : ChartRingsRegularHenselisation K F
  isTower : T.IsBlockTower F
  isChart : c.IsTowerChart

variable {c}

theorem EvaluationHypotheses.isLocalEvaluation_blockEval_and_unique (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) :
    IsLocalEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) (c.blockEval j) ∧
    ∀ f, IsLocalEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) f →
      ∀ a ∈ c.stageRing (j.val + 1), f a = c.blockEval j a := by
  have hsub := R_subset_normLeOneIn H.chartRingsRegularHenselisation H.isTower H.isChart j.isLt.le
  have hhens := R_isDominatedHenselianSubring H.chartRingsRegularHenselisation H.isTower H.isChart j.isLt.le
  have hIC := R_isIntegrallyClosed H.chartRingsRegularHenselisation H.isTower H.isChart j.isLt.le
  have h5 := (H.blockRingHenselisationOverHenselianBase (T.stageField F j) (isBaseField_L H.isStandardFramedSetup.2 H.isTower j) (T.generator j) (H.isTower j)
    (c.blockData j) (H.isChart.isBlockData j)).1 (c.stageRing j) hsub hhens hIC
  rw [c.R_fin_succ j]
  exact ⟨h5.2.2.1, h5.2.2.2⟩

theorem EvaluationHypotheses.blockEval_mem (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a : Ω} (ha : a ∈ c.stageRing (j.val + 1)) :
    c.blockEval j a ∈ c.stageRing j := (H.isLocalEvaluation_blockEval_and_unique j).1.1 a ha

theorem EvaluationHypotheses.blockEval_eq_self (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a : Ω} (ha : a ∈ c.stageRing j) : c.blockEval j a = a :=
  (H.isLocalEvaluation_blockEval_and_unique j).1.2.1 a ha (c.R_le_succ' j ha)

theorem EvaluationHypotheses.blockEval_add (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a b : Ω} (ha : a ∈ c.stageRing (j.val + 1))
    (hb : b ∈ c.stageRing (j.val + 1)) : c.blockEval j (a + b) = c.blockEval j a + c.blockEval j b :=
  ((H.isLocalEvaluation_blockEval_and_unique j).1.2.2.2.1 a ha b hb).1

theorem EvaluationHypotheses.blockEval_mul (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a b : Ω} (ha : a ∈ c.stageRing (j.val + 1))
    (hb : b ∈ c.stageRing (j.val + 1)) : c.blockEval j (a * b) = c.blockEval j a * c.blockEval j b :=
  ((H.isLocalEvaluation_blockEval_and_unique j).1.2.2.2.1 a ha b hb).2

theorem EvaluationHypotheses.blockEval_mul_left_of_mem (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a b : Ω} (ha : a ∈ c.stageRing j)
    (hb : b ∈ c.stageRing (j.val + 1)) : c.blockEval j (a * b) = a * c.blockEval j b := by
  rw [H.blockEval_mul j (c.R_le_succ' j ha) hb, H.blockEval_eq_self j ha]

theorem EvaluationHypotheses.localEvaluation_eq_blockEval (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a : Ω} (ha : a ∈ c.stageRing (j.val + 1)) :
    localEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) a = c.blockEval j a :=
  localEvaluation_eq_of_unique (H.isLocalEvaluation_blockEval_and_unique j).1 (H.isLocalEvaluation_blockEval_and_unique j).2 ha

theorem EvaluationHypotheses.evalLevel_eq_of_monomialProd_pow_mul_mem (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {h : Ω} (n : ℕ)
    (hn : c.monomialProd ^ n * h ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j h = (c.monomialProd ^ n)⁻¹ * c.blockEval j (c.monomialProd ^ n * h) := by
  have hne : c.monomialProd ≠ 0 := c.monomialProd_ne_zero H.isStandardFramedSetup.2 H.isChart.isBaseChart

  have key : ∀ m n : ℕ, n ≤ m → c.monomialProd ^ n * h ∈ c.stageRing (j.val + 1) →
      (c.monomialProd ^ m)⁻¹ * c.blockEval j (c.monomialProd ^ m * h) = (c.monomialProd ^ n)⁻¹ * c.blockEval j (c.monomialProd ^ n * h) := by
    intro m n hnm hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have e : c.monomialProd ^ (n + d) * h = c.monomialProd ^ d * (c.monomialProd ^ n * h) := by ring
    rw [e, H.blockEval_mul_left_of_mem j (Subalgebra.pow_mem _ (c.monomialProd_mem_R _) _) hn, pow_add]
    field_simp
  unfold evalLevel
  rw [dif_pos j.isLt, dif_pos ⟨n, hn⟩]
  have hm := (⟨n, hn⟩ : ∃ n : ℕ, c.monomialProd ^ n * h ∈ c.stageRing (j.val + 1)).choose_spec
  set m := (⟨n, hn⟩ : ∃ n : ℕ, c.monomialProd ^ n * h ∈ c.stageRing (j.val + 1)).choose
  rw [H.localEvaluation_eq_blockEval j hm]
  rcases le_total n m with hnm | hmn
  · exact key m n hnm hn
  · exact (key n m hmn hm).symm

theorem EvaluationHypotheses.evalLevel_eq_blockEval (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {a : Ω} (ha : a ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j a = c.blockEval j a := by
  rw [H.evalLevel_eq_of_monomialProd_pow_mul_mem j 0 (by simpa using ha)]
  simp

theorem EvaluationHypotheses.evalLevel_isLocalEvaluation (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) :
    IsLocalEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) (c.evalLevel j) :=
  IsLocalEvaluation.congr (by rintro _ ⟨t, rfl⟩; exact c.u_mem_R _ (Nat.lt_succ_self _))
    (fun a ha => H.evalLevel_eq_blockEval j ha) (H.isLocalEvaluation_blockEval_and_unique j).1

theorem EvaluationHypotheses.evalLevel_xpow_linear (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) (h : Ω) {C : ℝ} (hC : C ∈ c.lattice)
    (hCh : F.valuePow C * h ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j h = F.valuePow (-C) * c.evalLevel j (F.valuePow C * h) := by
  have hF := H.isStandardFramedSetup.2
  have hb := H.isChart.isBaseChart
  obtain ⟨N, P, hP, hPN⟩ := c.exists_mul_xpow_eq_monomialProd_pow hF hb hC
  have hC' : C ∈ divisibleValueGroup K := BaseChart.lat_le_divisibleValueGroup hb hC
  have hxC : F.valuePow C ≠ 0 := hF.valuePow_ne_zero C hC'
  have hN : c.monomialProd ^ N * h = P * (F.valuePow C * h) := by rw [← hPN, mul_assoc]
  rw [H.evalLevel_eq_of_monomialProd_pow_mul_mem j N (hN ▸ Subalgebra.mul_mem _ (hP _) hCh), H.evalLevel_eq_blockEval j hCh, hN,
    H.blockEval_mul_left_of_mem j (hP j) hCh, xpow_neg hF hC', ← hPN]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hPN
    exact pow_ne_zero N (c.monomialProd_ne_zero hF hb) hPN.symm
  field_simp

theorem EvaluationHypotheses.evalLevel_mem_Rx (H : c.EvaluationHypotheses) (j : Fin T.numBlocks) {h : Ω} (hh : h ∈ c.ringLocalizedMonomial (j.val + 1)) :
    c.evalLevel j h ∈ c.ringLocalizedMonomial j := by
  obtain ⟨n, hn⟩ := hh
  refine ⟨n, ?_⟩
  rw [H.evalLevel_eq_of_monomialProd_pow_mul_mem j n hn, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _
    (c.monomialProd_ne_zero H.isStandardFramedSetup.2 H.isChart.isBaseChart)), one_mul]
  exact H.blockEval_mem j hn

end TowerChart

end Foliation.Curves.Local.Derivations
