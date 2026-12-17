import Foliation.Curves.Local.Derivations.BlockEvaluationMaps

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem foldl_comp_eq_comp_foldl_id {α : Type*} (f : α → α) (l : List (α → α)) :
    l.foldl (· ∘ ·) f = f ∘ l.foldl (· ∘ ·) id := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    simp only [List.foldl_cons]
    rw [ih (f ∘ g), ih (id ∘ g)]
    rfl

namespace TowerChart

variable (c : TowerChart F T)

theorem evalFrom_of_ge {j : ℕ} (hj : T.numBlocks ≤ j) : c.evalFrom j = id := by
  unfold evalFrom
  rw [Nat.sub_eq_zero_of_le hj]
  rfl

theorem evalFrom_succ {j : ℕ} (hj : j < T.numBlocks) : c.evalFrom j = c.evalLevel j ∘ c.evalFrom (j + 1) := by
  unfold evalFrom
  obtain ⟨d, hd⟩ : ∃ d, T.numBlocks - j = d + 1 := ⟨T.numBlocks - j - 1, by omega⟩
  have hd' : T.numBlocks - (j + 1) = d := by omega
  rw [hd, hd', List.range_succ_eq_map, List.map_cons, List.map_map, List.foldl_cons,
    foldl_comp_eq_comp_foldl_id]
  have : ((fun i => c.evalLevel (j + i)) ∘ Nat.succ) = fun i => c.evalLevel (j + 1 + i) := by
    funext i; simp only [Function.comp_apply]; congr 1; omega
  rw [this, Nat.add_zero]
  rfl

variable {c}

structure EvalFromProperties (c : TowerChart F T) (j : ℕ) : Prop where
  map_mem : ∀ h ∈ c.stageRing T.numBlocks, c.evalFrom j h ∈ c.stageRing j
  map_add : ∀ a ∈ c.stageRing T.numBlocks, ∀ b ∈ c.stageRing T.numBlocks, c.evalFrom j (a + b) = c.evalFrom j a + c.evalFrom j b
  map_mul : ∀ a ∈ c.stageRing T.numBlocks, ∀ b ∈ c.stageRing T.numBlocks, c.evalFrom j (a * b) = c.evalFrom j a * c.evalFrom j b
  fixes : ∀ h ∈ c.stageRing j, c.evalFrom j h = h
  kills_u : ∀ p : T.Index, j ≤ p.1.val → c.evalFrom j (c.normalizedCoord p) = 0
  monomialProd_pow_linear : ∀ (n : ℕ) (h : Ω), c.monomialProd ^ n * h ∈ c.stageRing T.numBlocks →
                         c.evalFrom j h = (c.monomialProd ^ n)⁻¹ * c.evalFrom j (c.monomialProd ^ n * h)

theorem EvaluationHypotheses.evalFromProperties (H : c.EvaluationHypotheses) : ∀ j ≤ T.numBlocks, EvalFromProperties c j := by
  have hne : c.monomialProd ≠ 0 := c.monomialProd_ne_zero H.isStandardFramedSetup.2 H.isChart.isBaseChart
  suffices ∀ d j, j + d = T.numBlocks → EvalFromProperties c j from fun j hj => this (T.numBlocks - j) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j hj
    simp only [add_zero] at hj
    subst hj
    have he := c.evalFrom_of_ge (le_refl T.numBlocks)
    refine ⟨fun h hh => by rw [he]; exact hh, fun _ _ _ _ => by rw [he]; rfl,
      fun _ _ _ _ => by rw [he]; rfl, fun _ _ => by rw [he]; rfl,
      fun p hp => absurd p.1.isLt (by omega), fun n h _ => ?_⟩
    rw [he]; simp only [id]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hne), one_mul]
  | succ d ih =>
    intro j hj
    have hjJ : j < T.numBlocks := by omega
    have IH := ih (j + 1) (by omega)
    set jj : Fin T.numBlocks := ⟨j, hjJ⟩
    have hE : ∀ a ∈ c.stageRing (j + 1), c.evalLevel j a = c.blockEval jj a := fun a ha => H.evalLevel_eq_blockEval jj ha
    have he := c.evalFrom_succ hjJ
    refine ⟨fun h hh => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun h hh => ?_,
      fun p hp => ?_, fun n h hh => ?_⟩ <;> rw [he]
    · simp only [Function.comp_apply]
      rw [hE _ (IH.map_mem h hh)]; exact H.blockEval_mem jj (IH.map_mem h hh)
    · simp only [Function.comp_apply]
      rw [IH.map_add a ha b hb, hE _ (Subalgebra.add_mem _ (IH.map_mem a ha) (IH.map_mem b hb)),
        hE _ (IH.map_mem a ha), hE _ (IH.map_mem b hb)]
      exact H.blockEval_add jj (IH.map_mem a ha) (IH.map_mem b hb)
    · simp only [Function.comp_apply]
      rw [IH.map_mul a ha b hb, hE _ (Subalgebra.mul_mem _ (IH.map_mem a ha) (IH.map_mem b hb)),
        hE _ (IH.map_mem a ha), hE _ (IH.map_mem b hb)]
      exact H.blockEval_mul jj (IH.map_mem a ha) (IH.map_mem b hb)
    · simp only [Function.comp_apply]
      rw [IH.fixes h (c.R_le_succ' j hh), hE _ (c.R_le_succ' j hh)]
      exact H.blockEval_eq_self jj hh
    · simp only [Function.comp_apply]
      rcases Nat.eq_or_lt_of_le hp with hpj | hpj
      · have hp1 : p.1 = jj := Fin.ext hpj.symm
        have hmem : c.normalizedCoord p ∈ c.stageRing (j + 1) := c.u_mem_R p (by omega)
        rw [IH.fixes _ hmem, hE _ hmem]
        refine (H.isLocalEvaluation_blockEval_and_unique jj).1.2.2.1 _ ⟨hp1 ▸ p.2, ?_⟩
        obtain ⟨p1, p2⟩ := p
        simp only at hp1
        subst hp1
        rfl
      · rw [IH.kills_u p (by omega)]
        have h0 : (0 : Ω) ∈ c.stageRing (j + 1) := Subalgebra.zero_mem _
        rw [hE _ h0]
        have := H.blockEval_add jj h0 h0
        rw [add_zero] at this
        linear_combination (-1 : Ω) * this
    · simp only [Function.comp_apply]
      rw [IH.monomialProd_pow_linear n h hh]
      set w := c.evalFrom (j + 1) (c.monomialProd ^ n * h)
      have hw : w ∈ c.stageRing (j + 1) := IH.map_mem _ hh
      have : c.monomialProd ^ n * ((c.monomialProd ^ n)⁻¹ * w) ∈ c.stageRing (jj.val + 1) := by
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]; exact hw
      rw [H.evalLevel_eq_of_monomialProd_pow_mul_mem jj n this, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul,
        hE _ hw]

end TowerChart

end Foliation.Curves.Local.Derivations
