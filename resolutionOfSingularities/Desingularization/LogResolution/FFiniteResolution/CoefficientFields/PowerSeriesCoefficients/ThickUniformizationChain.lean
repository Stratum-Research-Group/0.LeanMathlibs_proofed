import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

private lemma isStepFull_cast {s t s' t' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (e : s = t) (e' : s' = t')
    (rc : StepRecord p w t.toUniformizationState) (h : IsStepFull p w t t' rc) :
    IsStepFull p w s s' (cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) e.symm) rc) := by
  subst e; subst e'; exact h

private lemma stepRecord_cast_kind_pExponent_approx {s t : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (e : s = t) (r : StepRecord p w s.toUniformizationState) :
    (cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) e) r).kind = r.kind ∧
    (cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) e) r).j = r.j ∧
    (cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) e) r).a = r.a := by
  subst e; exact ⟨rfl, rfl, rfl⟩

private lemma exists_thickUniformizationChain_nil (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) :
    ∃ ch : ThickUniformizationChain p w κ₀ K₀ n₀ r₀ d₀ ψ, ch.st 0 = σ ∧ ch.st (Fin.last ch.len) = σ ∧ ch.AdjoinFollowedByMatchingStep :=
  ⟨⟨0, fun _ => σ, fun i => i.elim0, fun i => i.elim0⟩, rfl, rfl, fun i => i.elim0⟩

private lemma exists_thickUniformizationChain_cons {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (rc : StepRecord p w σ.toUniformizationState)
    (h : IsStepFull p w σ σ' rc) (ch : ThickUniformizationChain p w κ₀ K₀ n₀ r₀ d₀ ψ) (h0 : ch.st 0 = σ') (hok : ch.AdjoinFollowedByMatchingStep)
    (hk : rc.kind = 3 → ∃ hz : 0 < ch.len, ((ch.rc ⟨0, hz⟩).kind = 1 ∨ (ch.rc ⟨0, hz⟩).kind = 2) ∧
      (ch.rc ⟨0, hz⟩).j = rc.j ∧ (ch.rc ⟨0, hz⟩).a = rc.a) :
    ∃ ch' : ThickUniformizationChain p w κ₀ K₀ n₀ r₀ d₀ ψ, ch'.st 0 = σ ∧
      ch'.st (Fin.last ch'.len) = ch.st (Fin.last ch.len) ∧ ch'.AdjoinFollowedByMatchingStep ∧
      ∃ hz : 0 < ch'.len, (ch'.rc ⟨0, hz⟩).kind = rc.kind ∧ (ch'.rc ⟨0, hz⟩).j = rc.j ∧
        (ch'.rc ⟨0, hz⟩).a = rc.a := by
  obtain ⟨len, st, rcs, rel⟩ := ch
  simp only at h0 hok hk ⊢
  subst h0
  let st' : Fin (len + 1 + 1) → ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ :=
    Fin.cons (α := fun _ => ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) σ st
  have hz : st' (Fin.castSucc 0) = σ := by simp [st']
  have hz1 : st' (Fin.succ 0) = st 0 := by simp [st']
  have hs : ∀ i : Fin len, st' (Fin.castSucc (Fin.succ i)) = st (Fin.castSucc i) := by
    intro i; rw [← Fin.succ_castSucc]; simp [st']
  have hs1 : ∀ i : Fin len, st' (Fin.succ (Fin.succ i)) = st (Fin.succ i) := by
    intro i; simp [st']
  let rc' : (i : Fin (len + 1)) → StepRecord p w (st' (Fin.castSucc i)).toUniformizationState := fun i =>
    Fin.cases (motive := fun i => StepRecord p w (st' (Fin.castSucc i)).toUniformizationState)
      (cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) hz.symm) rc)
      (fun i => cast (congrArg (fun x : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ => StepRecord p w x.toUniformizationState) (hs i).symm) (rcs i)) i
  have hc0 : (rc' 0).kind = rc.kind ∧ (rc' 0).j = rc.j ∧ (rc' 0).a = rc.a := by
    simp only [rc', Fin.cases_zero]; exact stepRecord_cast_kind_pExponent_approx hz.symm rc
  have hcs : ∀ i : Fin len, (rc' i.succ).kind = (rcs i).kind ∧ (rc' i.succ).j = (rcs i).j ∧
      (rc' i.succ).a = (rcs i).a := by
    intro i; simp only [rc', Fin.cases_succ]; exact stepRecord_cast_kind_pExponent_approx (hs i).symm (rcs i)
  refine ⟨⟨len + 1, st', rc', ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [rc', Fin.cases_zero]
      exact isStepFull_cast hz hz1 rc h
    · simp only [rc', Fin.cases_succ]
      exact isStepFull_cast (hs i) (hs1 i) (rcs i) (rel i)
  · simp [st']
  · simp only [st']
    rw [← Fin.succ_last, Fin.cons_succ]
  · intro i hi
    dsimp only at hi ⊢
    cases i using Fin.cases with
    | zero =>
      rw [hc0.1] at hi
      obtain ⟨hz', hk12, hj, ha⟩ := hk hi
      have e : ∀ h' : (0 : Fin (len + 1)).val + 1 < len + 1,
          (⟨(0 : Fin (len + 1)).val + 1, h'⟩ : Fin (len + 1)) = Fin.succ ⟨0, hz'⟩ := fun _ => Fin.ext (by simp)
      refine ⟨by simp; omega, ?_⟩
      rw [e, hc0.2.1, hc0.2.2, (hcs ⟨0, hz'⟩).1, (hcs ⟨0, hz'⟩).2.1, (hcs ⟨0, hz'⟩).2.2]
      exact ⟨hk12, hj, ha⟩
    | succ i =>
      rw [(hcs i).1] at hi
      obtain ⟨h', hk12, hj, ha⟩ := hok i hi
      have e : ∀ h'' : (Fin.succ i).val + 1 < len + 1,
          (⟨(Fin.succ i).val + 1, h''⟩ : Fin (len + 1)) = Fin.succ ⟨i.val + 1, h'⟩ := fun _ => Fin.ext (by simp)
      refine ⟨by simp; omega, ?_⟩
      rw [e, (hcs i).2.1, (hcs i).2.2, (hcs ⟨i.val + 1, h'⟩).1, (hcs ⟨i.val + 1, h'⟩).2.1,
        (hcs ⟨i.val + 1, h'⟩).2.2]
      exact ⟨hk12, hj, ha⟩
  · refine ⟨Nat.succ_pos _, ?_⟩
    have e0 : (⟨0, Nat.succ_pos len⟩ : Fin (len + 1)) = 0 := Fin.ext (by simp)
    rw [e0]; exact hc0

private lemma enat_le_of_mul_natCast_le {x y : ℕ∞} {k : ℕ} (hk : 1 ≤ k) (h : x * (k : ℕ∞) ≤ y) : x ≤ y := by
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * (k : ℕ∞) := by gcongr; exact_mod_cast hk
    _ ≤ y := h

private lemma enat_lt_of_mul_natCast_le {x y : ℕ∞} {k : ℕ} (hk : 2 ≤ k) (hy : y < ⊤) (hy0 : 0 < y)
    (h : x * (k : ℕ∞) ≤ y) : x < y := by
  obtain ⟨b, rfl⟩ := ENat.ne_top_iff_exists.mp hy.ne
  have hx : x ≠ ⊤ := by
    rintro rfl
    rw [ENat.top_mul (by exact_mod_cast (show k ≠ 0 by omega))] at h
    exact (ENat.natCast_ne_top b) (top_le_iff.mp h)
  obtain ⟨a, rfl⟩ := ENat.ne_top_iff_exists.mp hx
  have h' : a * k ≤ b := by exact_mod_cast h
  have hb : 0 < b := by exact_mod_cast hy0
  have : a < b := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    · nlinarith
  exact_mod_cast this

end

theorem admissibleChainToZeroPotential_of_steps : AdmissibleChainToZeroPotentialOfSteps.{u} p := by
  intro h32 hP hRamifiedStep h34 hF Ω _ _ _ w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE hK
  have hPriorStepAt := h32 Ω w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE hK
  have hP' := hP Ω w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE
  have hRamifiedStepAt := hRamifiedStep Ω w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE hK
  have h34' := h34 Ω w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE hK
  have hF' := hF Ω w hcw κ₀ K₀ n r₀ d₀ ψ hψ hE
  simp only at hPriorStepAt hP' hRamifiedStepAt h34' hF' ⊢
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have prepStep : ∀ (τ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω), IsPrepared p w τ.toUniformizationState j a →
      ∃ (τ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w τ.toUniformizationState),
        IsStepFull p w τ τ' rc ∧ (rc.kind = 1 ∨ rc.kind = 2) ∧ rc.j = j ∧ rc.a = a ∧ τ'.potential ≤ τ.potential ∧
        (0 < τ.potential → τ'.potential < τ.potential) := by
    intro τ j a hpr
    have hfin : τ.potential < ⊤ := (hF' τ.toUniformizationState).1
    by_cases hc : ∃ c ∈ τ.l, w (τ.U - c) = infDist w τ.U τ.l ∧ ∀ g ∈ τ.l, w (τ.U - c) ≠ w g
    · obtain ⟨τ', rc, hrel, hj, ha, hle⟩ := hRamifiedStepAt τ j a hpr hc
      exact ⟨τ', rc, Or.inr (Or.inr (Or.inl hrel)), Or.inl hrel.1, hj, ha,
        enat_le_of_mul_natCast_le (by omega) hle, fun hpos => enat_lt_of_mul_natCast_le hp2 hfin hpos hle⟩
    · obtain ⟨τ', rc, hrel, hj, ha, hle⟩ := h34' τ j a hpr hc
      have hj1 : 1 ≤ j := hpr.1
      have hk : 2 ≤ p ^ j := le_trans hp2 (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1)
      exact ⟨τ', rc, Or.inr (Or.inr (Or.inr hrel)), Or.inr hrel.1, hj, ha,
        enat_le_of_mul_natCast_le (by omega) hle, fun hpos => enat_lt_of_mul_natCast_le hk hfin hpos hle⟩
  let m : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ → ℕ∞ × ℕ∞ := fun σ => (σ.potential, σ.degree)
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) m) :=
    InvImage.wf m (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  intro σ
  induction σ using hwf.induction with
  | _ σ IH =>
  have next : ∀ (σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState), IsStepFull p w σ σ' rc →
      rc.kind ≠ 3 → Prod.Lex (· < ·) (· < ·) (m σ') (m σ) →
      ∃ ch : ThickUniformizationChain p w κ₀ K₀ (n + 1) r₀ d₀ ψ, ch.st 0 = σ ∧ (ch.st (Fin.last ch.len)).potential = 0 ∧ ch.AdjoinFollowedByMatchingStep := by
    intro σ' rc hrel hk hlt
    obtain ⟨ch, h0, hl, hok⟩ := IH σ' hlt
    obtain ⟨ch', h0', hl', hok', -⟩ := exists_thickUniformizationChain_cons rc hrel ch h0 hok (fun h => absurd h hk)
    exact ⟨ch', h0', hl' ▸ hl, hok'⟩
  have k12 : ∀ {k : Fin 4}, (k = 1 ∨ k = 2) → k ≠ 3 := by
    intro k hk; rcases hk with rfl | rfl <;> decide
  by_cases h0 : σ.potential = 0
  · obtain ⟨ch, h0', hl, hok⟩ := exists_thickUniformizationChain_nil σ
    exact ⟨ch, h0', hl ▸ h0, hok⟩
  have hpos : 0 < σ.potential := pos_iff_ne_zero.mpr h0
  by_cases hst : StableDiscsNear w (closureSubfield w (σ.l : Set Ω)) σ.U (infDist w σ.U σ.l)
  · obtain ⟨j, a, hpr⟩ := hP' σ.toUniformizationState hpos hst
    obtain ⟨τ, rc, hrel, hk, -, -, -, hlt⟩ := prepStep σ j a hpr
    exact next τ rc hrel (k12 hk) (Prod.Lex.left _ _ (hlt hpos))
  · rcases hPriorStepAt σ hpos hst with ⟨σ', rc, hrel, hle, hlt⟩ | ⟨σ', rc, hrel, hpr, hle⟩
    · refine next σ' rc (Or.inl hrel) (by rw [hrel.1]; decide) ?_
      rw [Prod.lex_def]
      rcases hlt with hlt | hlt
      · exact Or.inl hlt
      · rcases hle.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, hlt⟩
    · obtain ⟨τ, rc', hrel', hk', hj', ha', hle', hlt'⟩ := prepStep σ' rc.j rc.a hpr
      have tail : ∃ ch : ThickUniformizationChain p w κ₀ K₀ (n + 1) r₀ d₀ ψ, ch.st 0 = τ ∧
          (ch.st (Fin.last ch.len)).potential = 0 ∧ ch.AdjoinFollowedByMatchingStep := by
        by_cases hτ : τ.potential = 0
        · obtain ⟨ch, h0'', hl, hok⟩ := exists_thickUniformizationChain_nil τ
          exact ⟨ch, h0'', hl ▸ hτ, hok⟩
        · have hσ' : 0 < σ'.potential := pos_iff_ne_zero.mpr (fun h => hτ (nonpos_iff_eq_zero.mp (h ▸ hle')))
          exact IH τ (Prod.Lex.left _ _ (lt_of_lt_of_le (hlt' hσ') hle))
      obtain ⟨ch, h0'', hl, hok⟩ := tail
      obtain ⟨ch1, h01, hl1, hok1, hz1⟩ := exists_thickUniformizationChain_cons rc' hrel' ch h0'' hok (fun h => absurd h (k12 hk'))
      obtain ⟨hz, hk1, hj1, ha1⟩ := hz1
      obtain ⟨ch2, h02, hl2, hok2, -⟩ := exists_thickUniformizationChain_cons rc (Or.inr (Or.inl hrel)) ch1 h01 hok1
        (fun _ => ⟨hz, hk1 ▸ hk', hj1.trans hj', ha1.trans ha'⟩)
      exact ⟨ch2, h02, by rw [hl2, hl1]; exact hl, hok2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
