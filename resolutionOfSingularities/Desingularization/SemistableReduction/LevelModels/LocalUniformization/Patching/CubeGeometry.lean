import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.Domination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.PointwiseToGerm
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry
open Set
variable {G : PointwiseModelSystem}

def variableIndex : VariableIndex → ℕ := Sum.elim id fun _ => 0
def radii {n} (z : G.L (cubeVariables n)) : cubeVariables n → ℝ := fun v => G.lg (G.mu v.1 v.2) z
def RadiiInBox (B : ValuationSpaceTower.LogBox) {n} (r : cubeVariables n → ℝ) : Prop := ∀ v, B.lo (variableIndex v.1) ≤ r v ∧ r v ≤ B.hi (variableIndex v.1)
def RadiiOnBoxBoundary (B : ValuationSpaceTower.LogBox) {n} (r : cubeVariables n → ℝ) : Prop := ∃ v, r v = B.lo (variableIndex v.1) ∨ r v = B.hi (variableIndex v.1)
def cube (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (n) : Set (G.L (cubeVariables n)) := {z | toBase z ∈ valueFiber w ∧ RadiiInBox B (radii z)}
def cubeBoundary (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (n) : Set (G.L (cubeVariables n)) := {z ∈ cube w B n | RadiiOnBoxBoundary B (radii z)}

theorem continuous_rad {n} : Continuous (radii (G := G) (n := n)) := continuous_pi fun _ => G.lg_cont _
theorem isCompact_setOf_inBox (B : ValuationSpaceTower.LogBox) (n) : IsCompact {r : cubeVariables n → ℝ | RadiiInBox B r} := by
  convert isCompact_univ_pi fun v : cubeVariables n => isCompact_Icc (a := B.lo (variableIndex v.1)) (b := B.hi (variableIndex v.1)) using 1
  ext r; simp only [RadiiInBox, mem_ofPred_eq, mem_univ_pi, mem_Icc]
theorem isClosed_setOf_onBox (B : ValuationSpaceTower.LogBox) (n) : IsClosed {r : cubeVariables n → ℝ | RadiiOnBoxBoundary B r} := by
  simp only [RadiiOnBoxBoundary, ofPred_exists]
  exact isClosed_iUnion_of_finite fun v => (isClosed_eq (continuous_apply v) continuous_const).union
    (isClosed_eq (continuous_apply v) continuous_const)
theorem isClosed_levelClass (w : G.L ∅) : IsClosed (valueFiber w) := by
  simp only [valueFiber, ofPred_forall]
  exact isClosed_iInter fun J => isClosed_eq (G.lg_cont J) continuous_const
theorem isClosed_cube (w : G.L ∅) (B n) : IsClosed (cube w B n) :=
  ((isClosed_levelClass w).preimage (G.pr_cont _)).inter ((isCompact_setOf_inBox B n).isClosed.preimage continuous_rad)
theorem isClosed_cubeBoundary (w : G.L ∅) (B n) : IsClosed (cubeBoundary w B n) :=
  (isClosed_cube w B n).inter ((isClosed_setOf_onBox B n).preimage continuous_rad)

noncomputable def boxBoundaryDist {i} (lo hi : ℕ → ℝ) (r : cubeVariables (i+1) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨_, inl_mem_cubeVariables_succ i⟩, Finset.mem_univ _⟩ fun v => min (r v - lo (variableIndex v.1)) (hi (variableIndex v.1) - r v)
theorem continuous_boxFaceDistance {i} (lo hi : ℕ → ℝ) : Continuous (boxBoundaryDist (i := i) lo hi) :=
  Continuous.finset_inf'_apply _ fun v _ => by fun_prop
theorem boxFaceDistance_le_iff {i} {lo hi : ℕ → ℝ} {r : cubeVariables (i+1) → ℝ} {x} :
    boxBoundaryDist lo hi r ≤ x ↔ ∃ v, r v - lo (variableIndex v.1) ≤ x ∨ hi (variableIndex v.1) - r v ≤ x := by
  simp [boxBoundaryDist, Finset.inf'_le_iff]

set_option maxHeartbeats 1600000 in
theorem exists_continuous_gauge (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (i) {N : Set (G.L (cubeVariables (i+1)))} (hN : IsOpen N)
    (h : cubeBoundary w B (i+1) ⊆ N) : ∃ γ : (cubeVariables (i+1) → ℝ) → ℝ, Continuous γ ∧
      IsLogOfSeenQuotient (G.one _) (fun z => γ (radii z)) ∧ (∀ r, RadiiOnBoxBoundary B r → γ r < 1) ∧
      ∀ z ∈ cube w B (i+1), γ (radii z) ≤ 3 → z ∈ N := by
  obtain ⟨d, hd, H⟩ := ValuationSpaceTower.exists_pos_forall_le_mem_of_le_zero (isClosed_cube w B (i+1)).isCompact hN
    ((continuous_boxFaceDistance B.lo B.hi).comp continuous_rad) fun z hz h0 => by
      obtain ⟨v, hv⟩ := boxFaceDistance_le_iff.1 h0
      have := hz.2 v
      refine h ⟨hz, v, hv.imp (fun _ => ?_) fun _ => ?_⟩ <;> linarith [this.1, this.2]
  obtain ⟨e, he0, he⟩ := exists_rat_btwn (show 0 < d / 4 by linarith)
  choose lo hlo using fun l => exists_rat_btwn (show B.lo l < B.lo l + e by linarith)
  choose hi hhi using fun l => exists_rat_btwn (show B.hi l - e < B.hi l by linarith)
  refine ⟨fun r => ((e⁻¹ : ℚ) : ℝ) * boxBoundaryDist (fun l => lo l) (fun l => hi l) r,
    continuous_const.mul (continuous_boxFaceDistance (i := i) (fun l => (lo l : ℝ)) (fun l => (hi l : ℝ))),
    IsLogOfSeenQuotient.const_mul (IsLogOfSeenQuotient.finset_inf _ fun v => ?_) _, fun r ⟨v, hv⟩ => ?_,
    fun z hz h3 => H z hz ?_⟩
  · exact ((IsLogOfSeenQuotient.logNorm_of_dom (dom_mu v.2)).sub (IsLogOfSeenQuotient.const _)).min ((IsLogOfSeenQuotient.const _).sub (IsLogOfSeenQuotient.logNorm_of_dom (dom_mu v.2)))
  · have : boxBoundaryDist (fun l => lo l) (fun l => hi l) r ≤ 0 := boxFaceDistance_le_iff.2 ⟨v, hv.imp
      (fun _ => by linarith [(hlo (variableIndex v.1)).1]) fun _ => by linarith [(hhi (variableIndex v.1)).2]⟩
    have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 he0).le this
    push_cast; linarith
  · have : boxBoundaryDist (fun l => lo l) (fun l => hi l) (radii z) ≤ 3 * e := by
      push_cast at h3
      rwa [inv_mul_le_iff₀ he0, mul_comm] at h3
    obtain ⟨v, hv⟩ := boxFaceDistance_le_iff.1 this
    exact boxFaceDistance_le_iff.2 ⟨v, hv.imp (fun _ => by linarith [(hlo (variableIndex v.1)).2])
      fun _ => by linarith [(hhi (variableIndex v.1)).1]⟩

theorem exists_lift_model_near_cubeBoundary (hG : G.GluingProperty) (hS : G.SlicingProperty) (hL : G.LocallyCoversCube) (h2 : G.ExistsExtensionToAddedVariable) (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (i)
    (Ξ : G.Mod (cubeVariables (i+1))) (J₀ : G.LogFunctionIndex ∅)
    (h : cubeBoundary w B (i+1) ⊆ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀))) :
    ∃ (U : Finset VariableIndex) (c : VariableIndex → ℝ) (Z₀ : G.Mod (cubeVariables (i+1) ∪ U)) (O : Set (G.L (cubeVariables (i+1)))),
      (∀ u ∈ U, u ∉ cubeVariables (i+1)) ∧ (∀ u ∈ U, -variableBound u < c u ∧ c u < 0) ∧ IsOpen O ∧ cubeBoundary w B (i+1) ⊆ O ∧
      O ⊆ G.PS Ξ (G.pull (Finset.empty_subset _) J₀) ∧
      (∀ z, G.pr Finset.subset_union_left z ∈ cube w B (i+1) → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
        z ∈ G.PS Z₀ (G.pull (Finset.empty_subset _) J₀)) ∧
      ∀ z, G.pr Finset.subset_union_left z ∈ O → z ∈ equivalenceLocus Z₀ (G.up Finset.subset_union_left Ξ) := by
  obtain ⟨γ, hγ, hF, hγ1, hγ3⟩ := exists_continuous_gauge w B i isOpen_interior h
  obtain ⟨U, c, W, hU, hW⟩ := hL (i+1) w Ξ J₀ ({r | RadiiInBox B r} ∩ {r | γ r ≤ 3}) B
    ((isCompact_setOf_inBox B _).inter_right (isClosed_le hγ continuous_const))
    ⟨fun v => B.lo (variableIndex v.1), fun v => ⟨le_rfl, (B.h _).2.1.le⟩,
      (hγ1 _ ⟨⟨_, inl_mem_cubeVariables_succ i⟩, Or.inl rfl⟩).le.trans (by norm_num)⟩
    (fun r hr v => by
      have := hr.1 v
      have h' := B.h (variableIndex v.1)
      constructor <;> linarith [this.1, this.2, h'.1, h'.2.2])
    fun z hz hq => interior_mono (G.ps_sub _ _) (hγ3 z ⟨hz, hq.1⟩ hq.2)
  have hT : cubeVariables (i+1) ⊆ cubeVariables (i+1) ∪ U := Finset.subset_union_left
  let J := G.pull (Finset.empty_subset (cubeVariables (i+1) ∪ U)) J₀
  let t := G.up hT Ξ
  let F : G.L (cubeVariables (i+1) ∪ U) → ℝ := fun z => γ (radii (G.pr hT z))
  have hF' : IsLogOfSeenQuotient (G.one _) F := (hF.pullback hT).mono (dom_of_logNorm_eq fun w => by simp only [G.lg_pull, G.lg_one])
  let C₁ : Set (G.L (cubeVariables (i+1) ∪ U)) :=
    {z | G.pr hT z ∈ cube w B (i+1) ∧ ∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u}
  let O : Set (G.L (cubeVariables (i+1))) :=
    interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) ∩ {z | γ (radii z) < 1}
  have tJ : ∀ z, G.pr hT z ∈ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) → z ∈ G.PS t J := fun z hz =>
    mem_seeingLocus_congr (fun w => by simp only [J, G.lg_pull, G.pr_pr]) (G.ps_up hT Ξ _ (show G.pr hT z ∈ _ from interior_subset hz))
  have hW' : ∀ z ∈ C₁, z ∈ G.PS W J ∧ (F z ≤ 3 → G.Rho t W z) := fun z hz => by
    have e : (fun v : cubeVariables (i+1) => G.lg (G.mu v.1 (Finset.mem_union_left U v.2)) z) = radii (G.pr hT z) :=
      funext fun v => G.lg_mu hT _ _ _
    have := hW z (by have := hz.1.1; simpa only [toBase, G.pr_pr] using this) (fun u hu => hz.2 u hu _)
      fun l hl => by have := hz.1.2 ⟨_, hl⟩; rw [← e] at this; exact this
    exact ⟨this.1, fun h3 => this.2 (by rw [e]; exact ⟨hz.1.2, h3⟩)⟩
  obtain ⟨v, α, α₁, X, hv, hα, hα', hα₁, hX⟩ := h2 _ t W {z ∈ C₁ | F z ≤ 3}
    (fun z hz => G.ps_sub _ _ (tJ z (hγ3 _ hz.1.1 hz.2))) fun z hz => (hW' z hz.1).2 hz.2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hα'
  let m : G.L (cubeVariables (i+1) ∪ U) → ℝ := fun z =>
    max (a : ℝ) (min ((-1/2 : ℚ) : ℝ) (((-1/2 : ℚ) : ℝ) + ((a + 1/2 : ℚ) : ℝ) * (F z - (1 : ℚ))))
  have hm : IsLogOfSeenQuotient (G.one _) m :=
    (IsLogOfSeenQuotient.const _).max ((IsLogOfSeenQuotient.const _).min ((IsLogOfSeenQuotient.const _).add ((hF'.sub (IsLogOfSeenQuotient.const _)).const_mul _)))
  have m1 : ∀ z, α ≤ m z := fun z => ha1.le.trans (le_max_left _ _)
  have m2 : ∀ z, m z < 0 := fun z => max_lt (by linarith) ((min_le_left _ _).trans_lt (by norm_num))
  have m3 : ∀ z, F z < 1 → -1 ≤ m z := fun z hz =>
    le_max_of_le_right (le_min (by norm_num) (by push_cast; nlinarith))
  have m4 : ∀ z, 2 ≤ F z → m z ≤ α₁ := fun z hz =>
    max_le ha2.le ((min_le_right _ _).trans (by push_cast; nlinarith))
  obtain ⟨W₁, hW₁⟩ := exists_model_of_slicingProperty_single hS (Finset.subset_insert v _) (Finset.mem_insert_self v _) hv
    (fun x hx => (Finset.mem_insert.1 hx).symm) (J := G.idl t) (Or.inl hm) X t W
  have k1 : ∀ z ∈ C₁, F z ≤ 3 → z ∈ G.PS W₁ J ∧ (2 ≤ F z → z ∈ equivalenceLocus W₁ W) := fun z hz h3 => by
    have := hW₁ z (hα.trans_le (m1 z)) (m2 z) fun u hu hl =>
      (hX u).1 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z)
    refine ⟨G.ps_trans _ t _ ⟨this.1, tJ z (hγ3 _ hz.1 h3)⟩, fun h2 => this.2 W (Or.inr rfl)
      (G.ps_sub _ _ (hW' z hz).1) (fun u hu hl => ?_) (Or.inl hm)⟩
    exact (hX u).2.2 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z) (by rw [hl]; exact m4 z h2)
  have k2 : ∀ z, G.pr hT z ∈ O → z ∈ equivalenceLocus W₁ t := fun z hz => by
    have ht := G.ps_sub _ _ (tJ z hz.1)
    have hq : ∀ u, G.pr (Finset.subset_insert v _) u = z → G.lg (G.mu v (Finset.mem_insert_self v _)) u = m z →
        u ∈ equivalenceLocus X (G.up (Finset.subset_insert v _) t) := fun u hu hl =>
      (hX u).2.1 (by rw [hu]; exact ht) (by rw [hl]; exact m3 z hz.2)
    exact (hW₁ z (hα.trans_le (m1 z)) (m2 z) fun u hu hl => by
      rw [← G.idl_up]; exact (hq u hu hl).1).2 t (Or.inl rfl) ht hq (Or.inl hm)
  obtain ⟨p, q, hp, hq, hpq⟩ := hF'
  have big : ∀ z ∈ C₁ ∪ G.pr hT ⁻¹' O, 2 ≤ F z → z ∈ C₁ := fun z hz h2 =>
    hz.resolve_right fun ho => by have : F z < 1 := ho.2; linarith
  obtain ⟨Z₀, z1, z2⟩ := hG _ (C₁ ∪ G.pr hT ⁻¹' O) p q 2 3 W₁ W (by norm_num)
    (fun z hz h3 => by
      rw [hpq] at h3
      have : z ∈ G.PS W₁ (G.one _) := hz.elim (fun hz => G.ps_sub _ _ (k1 z hz h3).1)
        fun hz => G.ps_sub _ _ (k2 z hz).1
      exact ⟨hp.mem_seeingLocus this, hq.mem_seeingLocus this⟩)
    (fun z hz h2 => by
      rw [hpq] at h2
      have := G.ps_sub _ _ (hW' z (big z hz h2)).1
      exact ⟨hp.mem_seeingLocus this, hq.mem_seeingLocus this⟩)
    fun z hz h2 h3 => by
      rw [hpq] at h2 h3
      exact (k1 z (big z hz h2) h3).2 h2
  simp only [hpq] at z1 z2
  refine ⟨U, c, Z₀, O, fun u hu hc => ?_, fun u hu => (hU u hu).2,
    isOpen_interior.inter (isOpen_lt (hγ.comp continuous_rad) continuous_const), fun z hz => ⟨h hz, hγ1 _ hz.2⟩,
    fun z hz => interior_subset hz.1, fun z hz hc => ?_, fun z hz => ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_cubeVariables.1 hc
    simpa using (hU _ hu).1
  · rcases le_total (F z) 3 with h3 | h3
    · exact mem_seeingLocus_of_mem_equivalenceLocus (z1 z (Or.inl ⟨hz, hc⟩) h3) (k1 z ⟨hz, hc⟩ h3).1
    · exact mem_seeingLocus_of_mem_equivalenceLocus (z2 z (Or.inl ⟨hz, hc⟩) (by linarith)) (hW' z ⟨hz, hc⟩).1
  · exact mem_equivalenceLocus_trans (z1 z (Or.inr hz) (by have : F z < 1 := hz.2; linarith)) (k2 z hz)
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.PointwiseModelSystem.CubeBoxGeometry
