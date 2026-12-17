import Desingularization.SemistableReduction.Patching.LogQFunction
import Desingularization.CubePatching.PointwiseToGerm
namespace Desingularization.Patching.PointwiseModelSystem.BoxBoundary
open Set
variable {G : Desingularization.Patching.PointwiseModelSystem}

def varIndex : Desingularization.Patching.Variable → ℕ := Sum.elim id fun _ => 0
def radii {n} (z : G.L (Desingularization.Patching.cubeVariables n)) : Desingularization.Patching.cubeVariables n → ℝ := fun v => G.lg (G.mu v.1 v.2) z
def RadiiInBox (B : Desingularization.Patching.UniformizationData.LogBox) {n} (r : Desingularization.Patching.cubeVariables n → ℝ) : Prop := ∀ v, B.lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1) ≤ r v ∧ r v ≤ B.hi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)
def RadiiOnBoxBoundary (B : Desingularization.Patching.UniformizationData.LogBox) {n} (r : Desingularization.Patching.cubeVariables n → ℝ) : Prop := ∃ v, r v = B.lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1) ∨ r v = B.hi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)
def boxCubePoints (w : G.L ∅) (B : Desingularization.Patching.UniformizationData.LogBox) (n) : Set (G.L (Desingularization.Patching.cubeVariables n)) := {z | base z ∈ Desingularization.Patching.PointwiseModelSystem.valueClass w ∧ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.RadiiInBox B (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z)}
def boxBoundaryCubePoints (w : G.L ∅) (B : Desingularization.Patching.UniformizationData.LogBox) (n) : Set (G.L (Desingularization.Patching.cubeVariables n)) := {z ∈ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B n | RadiiOnBoxBoundary B (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z)}

theorem continuous_radii {n} : Continuous (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii (G := G) (n := n)) := continuous_pi fun _ => G.lg_cont _
theorem isCompact_setOf_radiiInBox (B : Desingularization.Patching.UniformizationData.LogBox) (n) : IsCompact {r : Desingularization.Patching.cubeVariables n → ℝ | RadiiInBox B r} := by
  convert isCompact_univ_pi fun v : Desingularization.Patching.cubeVariables n => isCompact_Icc (a := B.lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)) (b := B.hi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)) using 1
  ext r; simp only [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.RadiiInBox, mem_ofPred_eq, mem_univ_pi, mem_Icc]
theorem isClosed_setOf_radiiOnBoxBoundary (B : Desingularization.Patching.UniformizationData.LogBox) (n) : IsClosed {r : Desingularization.Patching.cubeVariables n → ℝ | RadiiOnBoxBoundary B r} := by
  simp only [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.RadiiOnBoxBoundary, ofPred_exists]
  exact isClosed_iUnion_of_finite fun v => (isClosed_eq (continuous_apply v) continuous_const).union
    (isClosed_eq (continuous_apply v) continuous_const)
theorem isClosed_levelClass (w : G.L ∅) : IsClosed (Desingularization.Patching.PointwiseModelSystem.valueClass w) := by
  simp only [Desingularization.Patching.PointwiseModelSystem.valueClass, ofPred_forall]
  exact isClosed_iInter fun J => isClosed_eq (G.lg_cont J) continuous_const
theorem isClosed_boxCubePoints (w : G.L ∅) (B n) : IsClosed (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B n) :=
  ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_levelClass w).preimage (G.pr_cont _)).inter ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isCompact_setOf_radiiInBox B n).isClosed.preimage Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_radii)
theorem isClosed_boxBoundaryCubePoints (w : G.L ∅) (B n) : IsClosed (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B n) :=
  (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_boxCubePoints w B n).inter ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_setOf_radiiOnBoxBoundary B n).preimage Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_radii)

noncomputable def distToBoxBoundary {i} (lo hi : ℕ → ℝ) (r : Desingularization.Patching.cubeVariables (i+1) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨_, Desingularization.Patching.inl_mem_cubeVariables_succ i⟩, Finset.mem_univ _⟩ fun v => min (r v - lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)) (hi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1) - r v)
theorem continuous_distToBoxBoundary {i} (lo hi : ℕ → ℝ) : Continuous (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary (i := i) lo hi) :=
  Continuous.finset_inf'_apply _ fun v _ => by fun_prop
theorem distToBoxBoundary_le_iff {i} {lo hi : ℕ → ℝ} {r : Desingularization.Patching.cubeVariables (i+1) → ℝ} {x} :
    Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary lo hi r ≤ x ↔ ∃ v, r v - lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1) ≤ x ∨ hi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1) - r v ≤ x := by
  simp [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary, Finset.inf'_le_iff]

set_option maxHeartbeats 1600000 in
theorem exists_gauge_of_boxBoundaryCubePoints_subset (w : G.L ∅) (B : Desingularization.Patching.UniformizationData.LogBox) (i) {N : Set (G.L (Desingularization.Patching.cubeVariables (i+1)))} (hN : IsOpen N)
    (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B (i+1) ⊆ N) : ∃ γ : (Desingularization.Patching.cubeVariables (i+1) → ℝ) → ℝ, Continuous γ ∧
      Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one _) (fun z => γ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z)) ∧ (∀ r, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.RadiiOnBoxBoundary B r → γ r < 1) ∧
      ∀ z ∈ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B (i+1), γ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z) ≤ 3 → z ∈ N := by
  obtain ⟨d, hd, H⟩ := Desingularization.Patching.UniformizationData.exists_pos_le_mem_of_isCompact (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isClosed_boxCubePoints w B (i+1)).isCompact hN
    ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_distToBoxBoundary B.lo B.hi).comp Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_radii) fun z hz h0 => by
      obtain ⟨v, hv⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary_le_iff.1 h0
      have := hz.2 v
      refine h ⟨hz, v, hv.imp (fun _ => ?_) fun _ => ?_⟩ <;> linarith [this.1, this.2]
  obtain ⟨e, he0, he⟩ := exists_rat_btwn (show 0 < d / 4 by linarith)
  choose lo hlo using fun l => exists_rat_btwn (show B.lo l < B.lo l + e by linarith)
  choose hi hhi using fun l => exists_rat_btwn (show B.hi l - e < B.hi l by linarith)
  refine ⟨fun r => ((e⁻¹ : ℚ) : ℝ) * Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary (fun l => lo l) (fun l => hi l) r,
    continuous_const.mul (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_distToBoxBoundary (fun l => lo l) (fun l => hi l)), Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const_mul (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.finset_inf _ fun v => ?_) _, fun r ⟨v, hv⟩ => ?_,
    fun z hz h3 => H z hz ?_⟩
  · exact ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.logAbs (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_coordinate v.2)).sub (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _)).min ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _).sub (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.logAbs (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_coordinate v.2)))
  · have : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary (fun l => lo l) (fun l => hi l) r ≤ 0 := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary_le_iff.2 ⟨v, hv.imp
      (fun _ => by linarith [(hlo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)).1]) fun _ => by linarith [(hhi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)).2]⟩
    have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 he0).le this
    push_cast; linarith
  · have : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary (fun l => lo l) (fun l => hi l) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z) ≤ 3 * e := by
      push_cast at h3
      rwa [inv_mul_le_iff₀ he0, mul_comm] at h3
    obtain ⟨v, hv⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary_le_iff.1 this
    exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.distToBoxBoundary_le_iff.2 ⟨v, hv.imp (fun _ => by linarith [(hlo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)).2])
      fun _ => by linarith [(hhi (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)).1]⟩

theorem exists_extendedModel_of_boxBoundary_subset_interior (hG : G.GluingProperty) (hS : G.SliceGluingProperty) (hL : G.LocalCubeCondition) (h2 : G.ExtensionByVariable) (w : G.L ∅) (B : Desingularization.Patching.UniformizationData.LogBox) (i)
    (Ξ : G.Mod (Desingularization.Patching.cubeVariables (i+1))) (J₀ : G.LogFunctionIndex ∅)
    (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B (i+1) ⊆ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀))) :
    ∃ (U : Finset Desingularization.Patching.Variable) (c : Desingularization.Patching.Variable → ℝ) (Z₀ : G.Mod (Desingularization.Patching.cubeVariables (i+1) ∪ U)) (O : Set (G.L (Desingularization.Patching.cubeVariables (i+1)))),
      (∀ u ∈ U, u ∉ Desingularization.Patching.cubeVariables (i+1)) ∧ (∀ u ∈ U, -Desingularization.Patching.logRadiusBound u < c u ∧ c u < 0) ∧ IsOpen O ∧ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxBoundaryCubePoints w B (i+1) ⊆ O ∧
      O ⊆ G.PS Ξ (G.pull (Finset.empty_subset _) J₀) ∧
      (∀ z, G.pr Finset.subset_union_left z ∈ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B (i+1) → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
        z ∈ G.PS Z₀ (G.pull (Finset.empty_subset _) J₀)) ∧
      ∀ z, G.pr Finset.subset_union_left z ∈ O → z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Z₀ (G.up Finset.subset_union_left Ξ) := by
  obtain ⟨γ, hγ, hF, hγ1, hγ3⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_gauge_of_boxBoundaryCubePoints_subset w B i isOpen_interior h
  obtain ⟨U, c, W, hU, hW⟩ := hL (i+1) w Ξ J₀ ({r | RadiiInBox B r} ∩ {r | γ r ≤ 3}) B
    ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.isCompact_setOf_radiiInBox B _).inter_right (isClosed_le hγ continuous_const))
    ⟨fun v => B.lo (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1), fun v => ⟨le_rfl, (B.h _).2.1.le⟩,
      (hγ1 _ ⟨⟨_, Desingularization.Patching.inl_mem_cubeVariables_succ i⟩, Or.inl rfl⟩).le.trans (by norm_num)⟩
    (fun r hr v => by
      have := hr.1 v
      have h' := B.h (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.varIndex v.1)
      constructor <;> linarith [this.1, this.2, h'.1, h'.2.2])
    fun z hz hq => interior_mono (G.ps_sub _ _) (hγ3 z ⟨hz, hq.1⟩ hq.2)
  have hT : Desingularization.Patching.cubeVariables (i+1) ⊆ Desingularization.Patching.cubeVariables (i+1) ∪ U := Finset.subset_union_left
  let J := G.pull (Finset.empty_subset (Desingularization.Patching.cubeVariables (i+1) ∪ U)) J₀
  let t := G.up hT Ξ
  let F : G.L (Desingularization.Patching.cubeVariables (i+1) ∪ U) → ℝ := fun z => γ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii (G.pr hT z))
  have hF' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one _) F := (hF.comp_proj hT).mono (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_of_logAbs_eq fun w => by simp only [G.lg_pull, G.lg_one])
  let C₁ : Set (G.L (Desingularization.Patching.cubeVariables (i+1) ∪ U)) :=
    {z | G.pr hT z ∈ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.boxCubePoints w B (i+1) ∧ ∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u}
  let O : Set (G.L (Desingularization.Patching.cubeVariables (i+1))) :=
    interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) ∩ {z | γ (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii z) < 1}
  have tJ : ∀ z, G.pr hT z ∈ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) → z ∈ G.PS t J := fun z hz =>
    Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [J, G.lg_pull, G.pr_pr]) (G.ps_up hT Ξ _ (show G.pr hT z ∈ _ from interior_subset hz))
  have hW' : ∀ z ∈ C₁, z ∈ G.PS W J ∧ (F z ≤ 3 → G.Rho t W z) := fun z hz => by
    have e : (fun v : Desingularization.Patching.cubeVariables (i+1) => G.lg (G.mu v.1 (Finset.mem_union_left U v.2)) z) = Desingularization.Patching.PointwiseModelSystem.BoxBoundary.radii (G.pr hT z) :=
      funext fun v => G.lg_mu hT _ _ _
    have := hW z (by have := hz.1.1; simpa only [Desingularization.Patching.PointwiseModelSystem.base, G.pr_pr] using this) (fun u hu => hz.2 u hu _)
      fun l hl => by have := hz.1.2 ⟨_, hl⟩; rw [← e] at this; exact this
    exact ⟨this.1, fun h3 => this.2 (by rw [e]; exact ⟨hz.1.2, h3⟩)⟩
  obtain ⟨v, α, α₁, X, hv, hα, hα', hα₁, hX⟩ := h2 _ t W {z ∈ C₁ | F z ≤ 3}
    (fun z hz => G.ps_sub _ _ (tJ z (hγ3 _ hz.1.1 hz.2))) fun z hz => (hW' z hz.1).2 hz.2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hα'
  let m : G.L (Desingularization.Patching.cubeVariables (i+1) ∪ U) → ℝ := fun z =>
    max (a : ℝ) (min ((-1/2 : ℚ) : ℝ) (((-1/2 : ℚ) : ℝ) + ((a + 1/2 : ℚ) : ℝ) * (F z - (1 : ℚ))))
  have hm : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one _) m :=
    (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _).max ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _).min ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _).add ((hF'.sub (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const _)).const_mul _)))
  have m1 : ∀ z, α ≤ m z := fun z => ha1.le.trans (le_max_left _ _)
  have m2 : ∀ z, m z < 0 := fun z => max_lt (by linarith) ((min_le_left _ _).trans_lt (by norm_num))
  have m3 : ∀ z, F z < 1 → -1 ≤ m z := fun z hz =>
    le_max_of_le_right (le_min (by norm_num) (by push_cast; nlinarith))
  have m4 : ∀ z, 2 ≤ F z → m z ≤ α₁ := fun z hz =>
    max_le ha2.le ((min_le_right _ _).trans (by push_cast; nlinarith))
  obtain ⟨W₁, hW₁⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_principalLocus_of_single_variable hS (Finset.subset_insert v _) (Finset.mem_insert_self v _) hv
    (fun x hx => (Finset.mem_insert.1 hx).symm) (J := G.idl t) (Or.inl hm) X t W
  have k1 : ∀ z ∈ C₁, F z ≤ 3 → z ∈ G.PS W₁ J ∧ (2 ≤ F z → z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus W₁ W) := fun z hz h3 => by
    have := hW₁ z (hα.trans_le (m1 z)) (m2 z) fun u hu hl =>
      (hX u).1 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z)
    refine ⟨G.ps_trans _ t _ ⟨this.1, tJ z (hγ3 _ hz.1 h3)⟩, fun h2 => this.2 W (Or.inr rfl)
      (G.ps_sub _ _ (hW' z hz).1) (fun u hu hl => ?_) (Or.inl hm)⟩
    exact (hX u).2.2 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z) (by rw [hl]; exact m4 z h2)
  have k2 : ∀ z, G.pr hT z ∈ O → z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus W₁ t := fun z hz => by
    have ht := G.ps_sub _ _ (tJ z hz.1)
    have hq : ∀ u, G.pr (Finset.subset_insert v _) u = z → G.lg (G.mu v (Finset.mem_insert_self v _)) u = m z →
        u ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus X (G.up (Finset.subset_insert v _) t) := fun u hu hl =>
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
      exact ⟨hp.mem_principalLocus this, hq.mem_principalLocus this⟩)
    (fun z hz h2 => by
      rw [hpq] at h2
      have := G.ps_sub _ _ (hW' z (big z hz h2)).1
      exact ⟨hp.mem_principalLocus this, hq.mem_principalLocus this⟩)
    fun z hz h2 h3 => by
      rw [hpq] at h2 h3
      exact (k1 z (big z hz h2) h3).2 h2
  simp only [hpq] at z1 z2
  refine ⟨U, c, Z₀, O, fun u hu hc => ?_, fun u hu => (hU u hu).2,
    isOpen_interior.inter (isOpen_lt (hγ.comp Desingularization.Patching.PointwiseModelSystem.BoxBoundary.continuous_radii) continuous_const), fun z hz => ⟨h hz, hγ1 _ hz.2⟩,
    fun z hz => interior_subset hz.1, fun z hz hc => ?_, fun z hz => ?_⟩
  · obtain ⟨l, -, rfl⟩ := Desingularization.Patching.mem_cubeVariables.1 hc
    simpa using (hU _ hu).1
  · rcases le_total (F z) 3 with h3 | h3
    · exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_mem_equivLocus (z1 z (Or.inl ⟨hz, hc⟩) h3) (k1 z ⟨hz, hc⟩ h3).1
    · exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_mem_equivLocus (z2 z (Or.inl ⟨hz, hc⟩) (by linarith)) (hW' z ⟨hz, hc⟩).1
  · exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_trans (z1 z (Or.inr hz) (by have : F z < 1 := hz.2; linarith)) (k2 z hz)
end Desingularization.Patching.PointwiseModelSystem.BoxBoundary
