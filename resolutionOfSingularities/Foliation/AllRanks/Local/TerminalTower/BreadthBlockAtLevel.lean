import Foliation.AllRanks.Local.TerminalTower.TowerInductionStep

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def HasApproximatedIndependentFamily {ρ : ℕ} (F : MonomialFrame K) (gam : Fin ρ → ℝ) (M : IntermediateField k Ω) (β e : ℝ) (n : ℕ) : Prop :=
  ∃ (y a : ℕ → Ω) (gg : ℕ → ℝ), (∀ t, y t ∈ algClosureInCompletion K) ∧
    (∀ t < n, gg t ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(gg t)) * y t ∈ K ∧ a t ∈ M ∧
      F.valuePow (-(gg t)) * (y t - a t) ∈ completionIn K ∧ ((β - e : ℝ) : EReal) < addVal (y t - a t) ∧
      (β : EReal) ≤ differentialVal M (boundedDifferential M (y t))) ∧
    GrClassesIndependent M (fun t => boundedDifferential M (y t)) (fun _ => β) n

theorem exists_pos_forall_le_of_fintype {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : ∀ i, 0 < f i) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i, μ ≤ f i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i0, h i0, fun i => hi0 i (Finset.mem_univ _)⟩

variable {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ} {Dp : Fin ρ → Derivation k Ω Ω} {τ : ℝ}

theorem exists_breadthBlock_at_level (H : Foliation.AllRanks.Local.TerminalTower.TowerHypotheses F ρ gam Dp τ) {C : Foliation.AllRanks.Local.TerminalTower.CyclicBlockData Ω} {cs : Fin ρ → ℕ → ℕ → ℕ → Ω}
    {g : ℕ → ℕ → ℝ} {m : ℕ} (hS : Foliation.AllRanks.Local.TerminalTower.BlockAndLieNextConditionsAll F ρ gam Dp C cs g m)
    (y0 : Ω) (hy0 : y0 ∈ K) (hbr : breadth (C.level (frameFieldAlgClosure F) m) y0 ≠ ⊤) :
    ∃ (q : ℕ) (y : ℕ → Ω) (β : ℝ) (c : Fin ρ → ℕ → ℕ → Ω) (μ ε : ℝ) (gg : ℕ → ℝ),
      IsBreadthBlock K (C.level (frameFieldAlgClosure F) m) (fun t : Fin q => y t) ∧
      (∀ t : Fin q, breadth (C.level (frameFieldAlgClosure F) m) (y t) = ((β : ℝ) : EReal)) ∧
      IsValuationOrthogonal (C.level (frameFieldAlgClosure F) m) (fun t : Fin q => boundedDifferential (C.level (frameFieldAlgClosure F) m) (y t)) ∧
      (∀ t : Fin q, differentialVal (C.level (frameFieldAlgClosure F) m) (boundedDifferential (C.level (frameFieldAlgClosure F) m) (y t)) = ((β : ℝ) : EReal)) ∧
      0 < μ ∧ 0 < ε ∧ (∀ i t s, c i t s ∈ residueCoordAlgClosure F) ∧
      (∀ i, ∀ t < q, ∀ ω : BoundedDifferentials (frameFieldAlgClosure F), ω - boundedDifferential (frameFieldAlgClosure F) (y t) ∈ spanDifferentials (frameFieldAlgClosure F) (C.level (frameFieldAlgClosure F) m) →
        ((β - ε : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω →
        ((β + μ : ℝ) : EReal) ≤ differentialVal (C.level (frameFieldAlgClosure F) m)
          (restrictForm (frameFieldAlgClosure F) (C.level (frameFieldAlgClosure F) m) (lieDerivative (frameFieldAlgClosure F) (Dp i) ω) -
            boundedDifferential (C.level (frameFieldAlgClosure F) m) (∑ s ∈ Finset.range q, c i t s * y s))) ∧
      (∀ t < q, gg t ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(gg t)) * y t ∈ K) := by
  classical
  set M := C.level (frameFieldAlgClosure F) m with hM
  have hF := H.std.2
  have hO := H.omegaFacts
  have hMF := Foliation.AllRanks.Local.TerminalTower.levelFieldFacts_of_blockAndLieNextConditionsAll H hS

  have hbot : breadth M y0 ≠ ⊥ := fun h => by
    have := nu_le_br M y0; rw [h, le_bot_iff] at this; exact Foliation.Curves.Local.ThickTowers.nu_ne_bot' y0 this
  set β := (breadth M y0).toReal with hβdef
  have hβ : breadth M y0 = (β : EReal) := (EReal.coe_toReal hbr hbot).symm
  have hv0 : differentialVal M (boundedDifferential M y0) = β := by rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper, hβ]

  obtain ⟨μs, hμs, hμsle⟩ := exists_pos_le_of_forall_lt_pos C.μ m (fun l hl => (hS.1 l hl).2.2.2.2.1)
  have he : 0 < μs / 2 := by linarith
  have heμ : ∀ l < m, μs / 2 ≤ C.μ l / 2 := fun l hl => by have := hμsle l hl; linarith

  have hG1 : Foliation.AllRanks.Local.TerminalTower.HasApproximatedIndependentFamily F gam M β (μs / 2) 1 := by
    have hz : F.valuePow (-(0 : ℝ)) * y0 ∈ K := by rw [neg_zero, Foliation.AllRanks.Local.TerminalTower.xpow_zero_eq_one hF, one_mul]; exact hy0
    obtain ⟨a0, ha0M, ha0K, ha0⟩ := Foliation.AllRanks.Local.TerminalTower.exists_approx_in_level H hMF (zero_mem _) hz (b := β - μs / 2)
      (by rw [hβ]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
    exact ⟨fun _ => y0, fun _ => a0, fun _ => 0, fun _ => Foliation.Curves.Local.Derivations.le_relAlgClosure K hy0,
      fun t _ => ⟨zero_mem _, hz, ha0M, ha0K, ha0, le_of_eq hv0.symm⟩, grClassesIndependent_one hv0⟩

  have hbound : ∀ n, Foliation.AllRanks.Local.TerminalTower.HasApproximatedIndependentFamily F gam M β (μs / 2) n → n ≤ Module.finrank Ω (BoundedDifferentials M) := by
    rintro n ⟨y, a, gg, -, hf, hG⟩
    exact le_finrank_of_grClassesIndependent hO hMF.isMember_upper hG (fun t ht => (hf t ht).2.2.2.2.2)
  have hex : ∃ n, ¬ Foliation.AllRanks.Local.TerminalTower.HasApproximatedIndependentFamily F gam M β (μs / 2) (n + 1) :=
    ⟨Module.finrank Ω (BoundedDifferentials M), fun h => by have := hbound _ h; omega⟩

  set n0 := Nat.find hex with hn0def
  have hmax : ¬ Foliation.AllRanks.Local.TerminalTower.HasApproximatedIndependentFamily F gam M β (μs / 2) (n0 + 1) := Nat.find_spec hex
  have hn0pos : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with h | h
    · exfalso; apply hmax; rw [h]; exact hG1
    · exact h
  have hgood : Foliation.AllRanks.Local.TerminalTower.HasApproximatedIndependentFamily F gam M β (μs / 2) n0 := by
    have := Nat.find_min hex (show n0 - 1 < n0 by omega)
    rw [show n0 - 1 + 1 = n0 by omega] at this
    exact not_not.mp this
  obtain ⟨y, a, gg, hyKa, hf, hGI⟩ := hgood

  have hrel : ∀ (i : Fin ρ) (t : ℕ), ∃ c' : ℕ → Ω, (∀ s, c' s ∈ residueCoordAlgClosure F) ∧ (t < n0 →
      (β : EReal) < differentialVal M (boundedDifferential M (Dp i (y t - a t)) - ∑ s ∈ Finset.range n0, c' s • boundedDifferential M (y s))) := by
    intro i t
    by_cases ht : t < n0
    swap
    · exact ⟨0, fun _ => zero_mem _, fun h => absurd h ht⟩
    obtain ⟨hgt, -, hat, hKh, hnu, hv⟩ := hf t ht
    obtain ⟨y', a', hy'K, hy'Ka, ha'M, ha'Kh, ha', hv', hclose⟩ :=
      Foliation.AllRanks.Local.TerminalTower.exists_candidate H hS he heμ β i hgt hat hKh hnu hv
    let y2 : ℕ → Ω := fun s => if s = n0 then y' else y s
    let a2 : ℕ → Ω := fun s => if s = n0 then a' else a s
    let g2 : ℕ → ℝ := fun s => if s = n0 then gg t + gam i else gg s
    let ω : ℕ → BoundedDifferentials M := fun s => if s ≤ n0 then boundedDifferential M (y2 s) else 0
    have hωlow : ∀ s < n0, ω s = boundedDifferential M (y s) := fun s hs => by
      simp [ω, y2, hs.le, Nat.ne_of_lt hs]
    have hωn : ω n0 = boundedDifferential M y' := by simp [ω, y2]
    have hGω : GrClassesIndependent M ω (fun _ => β) n0 := Foliation.AllRanks.Local.TerminalTower.grClassesIndependent_congr (fun s hs => (hωlow s hs).symm) hGI
    by_cases hG1' : GrClassesIndependent M ω (fun _ => β) (n0 + 1)
    · exfalso; apply hmax
      refine ⟨y2, a2, g2, fun s => ?_, fun s hs => ?_, Foliation.AllRanks.Local.TerminalTower.grClassesIndependent_congr (fun s hs => ?_) hG1'⟩
      · by_cases h : s = n0
        · simp only [y2, if_pos h]; exact hy'Ka
        · simp only [y2, if_neg h]; exact hyKa s
      · by_cases h : s = n0
        · simp only [y2, a2, g2, if_pos h]
          exact ⟨AddSubmonoid.add_mem _ hgt (AddSubmonoid.subset_closure ⟨i, rfl⟩), hy'K, ha'M, ha'Kh,
            ha', hv'⟩
        · simp only [y2, a2, g2, if_neg h]; exact hf s (by omega)
      · simp [ω, show s ≤ n0 by omega]
    · obtain ⟨gc, hgc, hrl⟩ := exists_homogeneous_relation hGω hG1'
      have hge : ∀ s, (((fun _ : ℕ => β) s : ℝ) : EReal) ≤ differentialVal M (ω s) := by
        intro s
        by_cases hs : s ≤ n0
        · rcases Nat.lt_or_ge s n0 with h | h
          · rw [hωlow s h]; exact (hf s h).2.2.2.2.2
          · rw [show s = n0 by omega, hωn]; exact hv'
        · simp only [ω, if_neg hs, Foliation.Curves.Local.ThickTowers.differentialVal_zero]; exact le_top
      obtain ⟨c', hc'κ, -, hc'⟩ := exists_residue_constants_of_relation hF hO hMF.isMember_upper (ω := ω) (lam := fun _ => β) 0
        (fun t => by simp) hge hgc hrl
      refine ⟨c', hc'κ, fun _ => ?_⟩
      have hsum : ∑ s ∈ Finset.range n0, (c' s * F.valuePow (((n0 : ℝ) - s) * 0)) • ω s =
          ∑ s ∈ Finset.range n0, c' s • boundedDifferential M (y s) :=
        Finset.sum_congr rfl fun s hs => by
          rw [mul_zero, Foliation.AllRanks.Local.TerminalTower.xpow_zero_eq_one hF, mul_one, hωlow s (Finset.mem_range.mp hs)]
      rw [hsum, hωn] at hc'
      have h2 : (β : EReal) < differentialVal M (boundedDifferential M (y' - Dp i (y t - a t))) := by
        rw [hO.differentialVal_boundedDifferential_eq_breadth M hMF.isMember_upper]; exact lt_of_lt_of_le hclose (nu_le_br _ _)
      have heq : boundedDifferential M (Dp i (y t - a t)) - ∑ s ∈ Finset.range n0, c' s • boundedDifferential M (y s) =
          (boundedDifferential M y' - ∑ s ∈ Finset.range n0, c' s • boundedDifferential M (y s)) - boundedDifferential M (y' - Dp i (y t - a t)) := by
        rw [boundedDifferential_sub']; abel
      rw [heq]
      exact lt_of_lt_of_le (lt_min hc' h2) (differentialVal_sub M _ _)
  choose c hcκ hcrel using hrel

  have hge0 : ∀ t < n0, (((fun _ : ℕ => β) t : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M (y t)) :=
    fun t ht => (hf t ht).2.2.2.2.2
  obtain ⟨horth, hv⟩ := orth_and_differentialVal_eq_of_grClassesIndependent hO hMF.isMember_upper hGI hge0
  obtain ⟨T, hT, hTh, hJ, hlev⟩ := Foliation.AllRanks.Local.TerminalTower.levels_eq_thickTower_of_blockConditions hS.1
  have hTM : T.stageField F T.numBlocks = M := by rw [hJ]; exact hlev m le_rfl
  obtain ⟨hblk, hbrq⟩ := isBreadthBlock_and_br_eq_of_orth_boundedDifferential hO hT hTh hTM hMF.isBaseField_upper.1 hn0pos y (fun _ => β) hyKa horth hv

  have herr : ∀ p : Fin ρ × Fin n0, ∃ η : ℝ, 0 < η ∧ ((β + η : ℝ) : EReal) ≤
      differentialVal M (boundedDifferential M (Dp p.1 (y p.2 - a p.2)) - ∑ s ∈ Finset.range n0, c p.1 p.2 s • boundedDifferential M (y s)) := by
    intro p
    obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp (hcrel p.1 p.2 p.2.isLt)
    refine ⟨x - β, by rw [EReal.coe_lt_coe_iff] at hx1; linarith, ?_⟩
    rw [show β + (x - β) = x by ring]; exact hx2.le
  choose η hηpos hηle using herr
  obtain ⟨μ0, hμ0, hμ0le⟩ := Foliation.AllRanks.Local.TerminalTower.exists_pos_forall_le_of_fintype η hηpos
  refine ⟨n0, y, β, c, min μ0 (μs / 2), μs / 2, gg, hblk, fun t => hbrq t t.isLt, horth,
    fun t => hv t t.isLt, lt_min hμ0 he, he, hcκ, ?_, fun t ht => ⟨(hf t ht).1, (hf t ht).2.1⟩⟩
  intro i t ht ω' hω' hv'
  obtain ⟨-, -, haM, -, hnu, -⟩ := hf t ht
  have hH := H.isStandard i
  have hDD : Dp i ∈ Foliation.Curves.Local.Derivations.boundedDerivations k Ω := hH.splitting_mem_boundedDerivations
  have hDL : ∀ a ∈ frameFieldAlgClosure F, Dp i a ∈ frameFieldAlgClosure F := hH.splitting_mapsTo_baseField
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ω' - boundedDifferential (frameFieldAlgClosure F) (y t - a t) := ⟨_, rfl⟩
  have hδ : δ ∈ spanDifferentials (frameFieldAlgClosure F) M := by
    have : δ = (ω' - boundedDifferential (frameFieldAlgClosure F) (y t)) + boundedDifferential (frameFieldAlgClosure F) (a t) := by rw [hδdef, boundedDifferential_sub']; abel
    rw [this]; exact add_mem hω' (Submodule.subset_span ⟨a t, haM, rfl⟩)
  have hvω1 : ((β - μs / 2 : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) (boundedDifferential (frameFieldAlgClosure F) (y t - a t)) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth (frameFieldAlgClosure F) hMF.isMember_lower]; exact lt_of_lt_of_le hnu (nu_le_br _ _)
  have hvδ : ((β - μs / 2 : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) δ := by
    rw [hδdef]; exact lt_of_lt_of_le (lt_min hv' hvω1) (differentialVal_sub _ _ _)

  have hA := H.lieDerivativeResBound i hH (Foliation.AllRanks.Local.TerminalTower.withCoeff C (cs i)) m (Foliation.AllRanks.Local.TerminalTower.blockAndLieNextConditions_of_all hS i) δ (by
      show δ ∈ spanDifferentials (frameFieldAlgClosure F) ((Foliation.AllRanks.Local.TerminalTower.withCoeff C (cs i)).level (frameFieldAlgClosure F) m); rw [Foliation.AllRanks.Local.TerminalTower.level_withCoeff]; exact hδ)
    (β - μs / 2) hvδ.le
  have hA' : ((β - μs / 2 : ℝ) : EReal) + C.infMu m ≤
      differentialVal M (restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) (Dp i) δ)) := by
    have := hA; rw [Foliation.AllRanks.Local.TerminalTower.level_withCoeff] at this; exact this
  have hμstar : ((μs : ℝ) : EReal) ≤ C.infMu m :=
    le_iInf₂ fun l hl => EReal.coe_le_coe_iff.mpr (hμsle l hl)
  have h1 : ((β + min μ0 (μs / 2) : ℝ) : EReal) ≤ differentialVal M (restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) (Dp i) δ)) := by
    refine le_trans ?_ hA'
    calc ((β + min μ0 (μs / 2) : ℝ) : EReal) ≤ ((β - μs / 2 + μs : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.mpr (by have := min_le_right μ0 (μs / 2); linarith)
      _ = ((β - μs / 2 : ℝ) : EReal) + (μs : EReal) := by rw [EReal.coe_add]
      _ ≤ _ := add_le_add le_rfl hμstar
  have hnext : boundedDifferential M (∑ s ∈ Finset.range n0, c i t s * y s) =
      ∑ s ∈ Finset.range n0, c i t s • boundedDifferential M (y s) := by
    rw [boundedDifferential_sum']
    exact Finset.sum_congr rfl fun s _ =>
      boundedDifferential_mul_of_mem (hMF.isBaseField_upper.2.1 (residueCoordAlgClosure_le_frameFieldAlgClosure (hcκ i t s))) _
  have h2 : ((β + min μ0 (μs / 2) : ℝ) : EReal) ≤
      differentialVal M (boundedDifferential M (Dp i (y t - a t)) - boundedDifferential M (∑ s ∈ Finset.range n0, c i t s * y s)) := by
    rw [hnext]
    exact le_trans (EReal.coe_le_coe_iff.mpr (by
      have := min_le_left μ0 (μs / 2); have := hμ0le (i, ⟨t, ht⟩); linarith)) (hηle (i, ⟨t, ht⟩))
  have hsplit : restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) (Dp i) ω') - boundedDifferential M (∑ s ∈ Finset.range n0, c i t s * y s) =
      restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) (Dp i) δ) +
        (boundedDifferential M (Dp i (y t - a t)) - boundedDifferential M (∑ s ∈ Finset.range n0, c i t s * y s)) := by
    have : ω' = δ + boundedDifferential (frameFieldAlgClosure F) (y t - a t) := by rw [hδdef]; abel
    rw [this, lieDerivative_add hDD hDL, map_add, lieDerivative_boundedDifferential hDD hDL, restrictForm_boundedDifferential hMF.lower_le_upper]
    abel
  rw [hsplit]
  exact le_trans (le_min h1 h2) (differentialVal_add M _ _)

end

end Foliation.AllRanks.Local.TerminalTower
