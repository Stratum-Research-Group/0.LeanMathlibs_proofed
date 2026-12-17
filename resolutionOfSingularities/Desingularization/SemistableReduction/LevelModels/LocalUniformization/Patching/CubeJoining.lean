import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.SeeingLocus
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace CubeFilling
theorem mem_cube_mono {K K' : Set (G.L 0)} {B i} {w : G.L i} (hw : w ∈ cube K B i) (h : ∀ v ∈ K, v ∈ K') :
    w ∈ cube K' B i := cube_mono h hw
theorem mem_cubeBoundary_mono {K K' : Set (G.L 0)} {B i} {w : G.L i} (hw : w ∈ cubeBoundary K B i) (h : ∀ v ∈ K, v ∈ K') :
    w ∈ cubeBoundary K' B i := cubeBoundary_mono h hw

theorem exists_model_filling_cube (hG : G.GluingProperty) {i k} (hC : G.ExtendsFromCubeBoundary i k) {K' : Set (G.L 0)} (hK : IsSaturatedCompact K') (hW : HasWalls K' k) (B : LogBox)
    (I : G.LogFunctionIndex 0) (s t : G.Str i) (hs : cube K' B i ⊆ G.See s (pullbackToLevel i I))
    (ht : cube K' B i ⊆ G.See t (pullbackToLevel i I)) (hst : cubeBoundary K' B i ⊆ equivalenceLocus s t) :
    ∃ Ξ : G.Str (i+1), cube K' B (i+1) ⊆ G.See Ξ (pullbackToLevel (i+1) I) ∧
      (∀ u ∈ cube K' B (i+1), G.lg (G.mu i) u = B.lo i → u ∈ equivalenceLocus Ξ (G.up s)) ∧
      (∀ u ∈ cube K' B (i+1), G.lg (G.mu i) u = B.hi i → u ∈ equivalenceLocus Ξ (G.up t)) ∧
      (∀ u ∈ cube K' B (i+1), G.pr i u ∈ cubeBoundary K' B i → u ∈ equivalenceLocus Ξ (G.up s)) := by
  have hlh := (B.h i).2.1
  have us : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ G.See (G.up s) (pullbackToLevel (i+1) I) := fun u hu => G.see_up s _ (hs hu.1.1)
  have ut : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ G.See (G.up t) (pullbackToLevel (i+1) I) := fun u hu => G.see_up t _ (ht hu.1.1)
  obtain ⟨r, hr1, hr2⟩ := hG (i+1) (cubeBoundary K' B (i+1)) (QFunction.ofIdeal (G.mu i)) ((2 * B.lo i + B.hi i) / 3)
    ((B.lo i + 2 * B.hi i) / 3) (G.up s) (G.up t) (hK.cubeBoundary B _).1 (by linarith)
    (fun u hu => mem_seeingLocusOfQFunction_ofIdeal (G.see_mu _ (G.see_sub _ _ (us u hu.1))))
    (fun u hu => mem_seeingLocusOfQFunction_ofIdeal (G.see_mu _ (G.see_sub _ _ (ut u hu.1))))
    (fun u hu => by
      have h1 := hu.1.2
      have h2 := hu.2
      rw [QFunction.logAbs_ofIdeal] at h1 h2
      rcases hu.1.1.2 with h | h | h
      · exact equivalenceLocus.lift (hst h)
      · linarith
      · linarith)
  have hcase : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ equivalenceLocus r (G.up s) ∨ u ∈ equivalenceLocus r (G.up t) := fun u hu => by
    rcases le_total ((QFunction.ofIdeal (G.mu i)).logAbs u) ((B.lo i + 2 * B.hi i) / 3) with h | h
    · exact Or.inl (hr1 ⟨hu, h⟩)
    · exact Or.inr (hr2 ⟨hu, by linarith⟩)
  obtain ⟨Ξ, h1, h2⟩ := hC K' hK hW B r I fun u hu =>
    (hcase u hu).elim (fun h => equivalenceLocus.mem_seeingLocus_of_mem h (us u hu)) fun h => equivalenceLocus.mem_seeingLocus_of_mem h (ut u hu)
  refine ⟨Ξ, h1, fun u hu h => ?_, fun u hu h => ?_, fun u hu h => ?_⟩
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inr (Or.inl h)⟩
    exact equivalenceLocus.trans (h2 hb) (hr1 ⟨hb, by rw [QFunction.logAbs_ofIdeal]; linarith⟩)
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inr (Or.inr h)⟩
    exact equivalenceLocus.trans (h2 hb) (hr2 ⟨hb, by rw [QFunction.logAbs_ofIdeal]; linarith⟩)
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inl h⟩
    exact equivalenceLocus.trans (h2 hb) ((hcase u hb).elim id fun h' => equivalenceLocus.trans h' (equivalenceLocus.symm (equivalenceLocus.lift (hst h))))

theorem exists_collar_of_cube_levelSet {i} {K : Set (G.L 0)} (hK : IsSaturatedCompact K) (B : LogBox) (ψ : G.QFunction 0) (c : ℝ) (I : G.LogFunctionIndex (i+1))
    (Ξ s t : G.Str (i+1)) (h0 : cube {w ∈ K | ψ.logAbs w = c} B (i+1) ⊆ G.See Ξ I)
    (h1 : ∀ u ∈ cube {w ∈ K | ψ.logAbs w = c} B (i+1), G.lg (G.mu i) u = B.lo i → u ∈ equivalenceLocus Ξ s)
    (h2 : ∀ u ∈ cube {w ∈ K | ψ.logAbs w = c} B (i+1), G.lg (G.mu i) u = B.hi i → u ∈ equivalenceLocus Ξ t)
    (h3 : ∀ u ∈ cube {w ∈ K | ψ.logAbs w = c} B (i+1), G.pr i u ∈ cubeBoundary {w ∈ K | ψ.logAbs w = c} B i → u ∈ equivalenceLocus Ξ s) :
    ∃ d > 0, ∀ u ∈ cube K B (i+1), |ψ.logAbs (projToBase (i+1) u) - c| ≤ d → u ∈ G.See Ξ I ∧
      (G.lg (G.mu i) u ≤ B.lo i + d → u ∈ equivalenceLocus Ξ s) ∧ (B.hi i - d ≤ G.lg (G.mu i) u → u ∈ equivalenceLocus Ξ t) ∧
      (G.pr i u ∈ cubeBoundary K B i → u ∈ equivalenceLocus Ξ s) := by
  have hf : Continuous fun u => |ψ.logAbs (projToBase (i+1) u) - c| :=
    ((ψ.continuous_logAbs.comp (continuous_projToBase _)).sub continuous_const).abs
  have hA := (hK.cube B (i+1)).1
  have key : ∀ u ∈ cube K B (i+1), |ψ.logAbs (projToBase (i+1) u) - c| ≤ 0 → projToBase (i+1) u ∈ {w ∈ K | ψ.logAbs w = c} :=
    fun u hu h => ⟨cube.projToBase_mem hu, sub_eq_zero.1 (abs_nonpos_iff.1 h)⟩
  obtain ⟨d0, p0, e0⟩ := exists_pos_forall_le_mem_of_le_zero hA (G.see_open Ξ I) hf fun u hu h => h0 (cube.of_projToBase_mem hu (key u hu h))
  obtain ⟨d1, p1, e1⟩ := exists_pos_forall_le_mem_of_le_zero hA (isOpen_equivalenceLocus Ξ s)
    (hf.max ((G.lg_cont (G.mu i)).sub (continuous_const (y := B.lo i)))) fun u hu h =>
      h1 u (cube.of_projToBase_mem hu (key u hu (max_le_iff.1 h).1)) (le_antisymm (sub_nonpos.1 (max_le_iff.1 h).2) hu.2.1)
  obtain ⟨d2, p2, e2⟩ := exists_pos_forall_le_mem_of_le_zero hA (isOpen_equivalenceLocus Ξ t)
    (hf.max ((continuous_const (y := B.hi i)).sub (G.lg_cont (G.mu i)))) fun u hu h =>
      h2 u (cube.of_projToBase_mem hu (key u hu (max_le_iff.1 h).1)) (le_antisymm hu.2.2 (sub_nonpos.1 (max_le_iff.1 h).2))
  obtain ⟨d3, p3, e3⟩ := exists_pos_forall_le_mem_of_le_zero (hA.inter (hK.cubeBoundary B i).preimage_proj.1) (isOpen_equivalenceLocus Ξ s) hf fun u hu h =>
    h3 u (cube.of_projToBase_mem hu.1 (key u hu.1 h)) (cubeBoundary.of_projToBase_mem hu.2 (key u hu.1 h))
  refine ⟨min (min d0 d1) (min d2 d3), by positivity, fun u hu h => ?_⟩
  have m0 : min (min d0 d1) (min d2 d3) ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
  have m1 : min (min d0 d1) (min d2 d3) ≤ d1 := (min_le_left _ _).trans (min_le_right _ _)
  have m2 : min (min d0 d1) (min d2 d3) ≤ d2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min (min d0 d1) (min d2 d3) ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨e0 u hu (h.trans m0), fun h' => e1 u hu (max_le (h.trans m1) (by simp only [Pi.sub_apply]; linarith)),
    fun h' => e2 u hu (max_le (h.trans m2) (by simp only [Pi.sub_apply]; linarith)), fun h' => e3 u ⟨hu, h'⟩ (h.trans m3)⟩

theorem exists_qFunction_bounded_interpolating (ψ : G.QFunction 0) {lo hi c d : ℝ} (hlh : lo < hi) (hd : 0 < d) :
    ∃ m : G.QFunction 0, (∀ S, IsClosedUnderIdealOperations S → QFunction.NumDenMem S ψ → QFunction.NumDenMem S m) ∧ (∀ w, lo ≤ m.logAbs w ∧ m.logAbs w ≤ hi) ∧
      (∀ w, ψ.logAbs w ≤ c - d / 2 → m.logAbs w ≤ lo + d) ∧ ∀ w, c + d / 2 ≤ ψ.logAbs w → hi - d ≤ m.logAbs w := by
  obtain ⟨al, a1, a2⟩ := exists_rat_btwn (lt_min (show lo < lo + d by linarith) hlh)
  obtain ⟨a2, a3⟩ := lt_min_iff.1 a2
  obtain ⟨be, b1, b2⟩ := exists_rat_btwn (max_lt (show hi - d < hi by linarith) a3)
  obtain ⟨b0, b1⟩ := max_lt_iff.1 b1
  obtain ⟨A, hA⟩ := exists_rat_gt ((be - al) / d)
  have hA0 : (0:ℝ) < A := (div_pos (by linarith) hd).trans hA
  rw [div_lt_iff₀ hd] at hA
  obtain ⟨v, v1, v2⟩ := exists_rat_btwn (show be - A * (c + d / 2) < al - A * (c - d / 2) by linarith)
  refine ⟨((ψ.ratPow A).mul (QFunction.invUniformizerPow G 0 v)).median al be,
    fun S hS h => ((h.ratPow hS A).mul hS (QFunction.NumDenMem.invUniformizerPow hS v)).median hS al be, fun w => ?_, fun w h => ?_,
    fun w h => ?_⟩ <;> rw [QFunction.logAbs_median, QFunction.logAbs_mul, QFunction.logAbs_ratPow, QFunction.logAbs_invUniformizerPow]
  · exact ⟨le_max_of_le_left a1.le, max_le a3.le (min_le_of_right_le b2.le)⟩
  · have := mul_le_mul_of_nonneg_left h hA0.le
    exact max_le a2.le (min_le_of_left_le (by linarith))
  · have := mul_le_mul_of_nonneg_left h hA0.le
    exact le_max_of_le_right (le_min (by linarith) b0.le)

theorem mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul {i} {s : G.Str i} {J : G.LogFunctionIndex 0} {ψ : G.QFunction 0} {w}
    (h : w ∈ G.See s (pullbackToLevel i (G.mul J (G.mul ψ.num ψ.den)))) : w ∈ seeingLocusOfQFunction s (ψ.pullbackToLevel i) :=
  mem_seeingLocus_pullbackToLevel_mul_iff.1 (mem_seeingLocus_pullbackToLevel_mul_iff.1 h).2
end CubeFilling
open Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.CubeFilling

theorem joiningFollowsFromCubeExtension (G : ValuationSpaceTower) : G.JoiningFollowsFromCubeExtension := by
  intro hG hS i k hC K hK hW B ψ x y J s t hxy hs ht hst
  obtain ⟨c, hxc, hcy, hW'⟩ := hW.exists_slice_succ_of_lt ψ hxy
  set I := G.mul J (G.mul ψ.num ψ.den) with hI
  obtain ⟨Ξ, f0, f1, f2, f3⟩ := exists_model_filling_cube hG hC (hK.sep_logAbs_eq ψ c) hW' B I s t
    (fun u hu => hs (mem_cube_mono hu fun w hw => ⟨hw.1, hw.2.le.trans hcy.le⟩))
    (fun u hu => ht (mem_cube_mono hu fun w hw => ⟨hw.1, hxc.le.trans hw.2.ge⟩))
    (fun u hu => hst (mem_cubeBoundary_mono hu fun w hw => ⟨⟨hw.1, hw.2.le.trans hcy.le⟩, hxc.le.trans hw.2.ge⟩))
  obtain ⟨d', hd', e'⟩ := exists_collar_of_cube_levelSet hK B ψ c _ Ξ _ _ f0 f1 f2 f3
  obtain ⟨d, hd, hdd, hx, hy⟩ : ∃ d > 0, d ≤ d' ∧ x < c - d ∧ c + d < y := by
    refine ⟨min d' (min ((c - x) / 2) ((y - c) / 2)), lt_min hd' (lt_min (by linarith) (by linarith)),
      min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right d' _).trans (min_le_left ((c - x) / 2) ((y - c) / 2)); linarith
    · have := (min_le_right d' _).trans (min_le_right ((c - x) / 2) ((y - c) / 2)); linarith
  obtain ⟨m, mS, mb, ml, mh⟩ := exists_qFunction_bounded_interpolating ψ (c := c) (B.h i).2.1 hd
  set Kd := sublevelSet (superlevelSet K ψ (c - d)) ψ (c + d) with hKd
  have sKd : IsSaturatedCompact Kd := (hK.superlevelSet ψ _).sublevelSet ψ _
  have Ks : ∀ w ∈ cube Kd B i, w ∈ G.See s (pullbackToLevel i I) := fun w hw =>
    hs (mem_cube_mono hw (fun v hv => ⟨hv.1.1, hv.2.trans hy.le⟩))
  have Kt : ∀ w ∈ cube Kd B i, w ∈ G.See t (pullbackToLevel i I) := fun w hw =>
    ht (mem_cube_mono hw (fun v hv => ⟨hv.1.1, hx.le.trans hv.1.2⟩))
  have e : ∀ u, G.pr i u ∈ cube Kd B i → G.lg (G.mu i) u = (m.pullbackToLevel i).logAbs (G.pr i u) → _ := fun u hu h =>
    e' u ⟨cube_mono (fun v (hv : v ∈ Kd) ↦ hv.1.1) hu, by rw [h, QFunction.logAbs_pullbackToLevel]; exact mb _⟩
      (abs_le.2 ⟨by have := (cube.projToBase_mem hu).1.2; simp only [projToBase]; linarith,
        by have := (cube.projToBase_mem hu).2; simp only [projToBase]; linarith⟩)
  have c1 : cube (sublevelSet Kd ψ (c - d / 2)) B i ∪ cubeBoundary Kd B i ⊆ cube Kd B i :=
    union_subset (cube_mono fun v (hv : v ∈ sublevelSet Kd ψ (c - d / 2)) ↦ hv.1)
      cubeBoundary_subset_cube
  have c2 : cube (superlevelSet Kd ψ (c + d / 2)) B i ⊆ cube Kd B i :=
    cube_mono fun v (hv : v ∈ superlevelSet Kd ψ (c + d / 2)) ↦ hv.1
  obtain ⟨r0, g0, g1, g2⟩ := hS i (cube Kd B i) _ _ (m.pullbackToLevel i) (pullbackToLevel i I) Ξ s t (sKd.cube B i).1
    (((sKd.sublevelSet ψ _).cube B i).1.union (sKd.cubeBoundary B i).1) ((sKd.superlevelSet ψ _).cube B i).1 c1 c2
    (fun w _ => by
      rw [QFunction.logAbs_pullbackToLevel]; exact ⟨(B.h i).1.trans_le (mb _).1, (mb _).2.trans_lt (B.h i).2.2⟩)
    (fun u hu h => by
      have h0 := (e u hu h).1
      have := mS _ (isClosedUnderIdealOperations_pullbackToLevel (G.see_sub _ _ h0)) (mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul h0)
      exact ⟨this.1, this.2, h0⟩)
    (fun w hw => mS _ (isClosedUnderIdealOperations_pullbackToLevel (G.see_sub _ _ (Ks w (c1 hw)))) (mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (Ks w (c1 hw))))
    (fun w hw => mS _ (isClosedUnderIdealOperations_pullbackToLevel (G.see_sub _ _ (Kt w (c2 hw)))) (mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (Kt w (c2 hw))))
    (fun u hu h => hu.elim
      (fun hu' => (e u (c1 hu) h).2.1 (by
        have := ml _ (cube.projToBase_mem hu').2
        rw [h, QFunction.logAbs_pullbackToLevel]; linarith))
      fun hu' => (e u (c1 hu) h).2.2.2 (cubeBoundary_mono (fun v (hv : v ∈ Kd) ↦ hv.1.1) hu'))
    (fun u hu h => (e u (c2 hu) h).2.2.1 (by
        have := mh _ (cube.projToBase_mem hu).2
        rw [h, QFunction.logAbs_pullbackToLevel]; linarith))
  have tt : ∀ {a}, x ≤ a → ∀ w ∈ cube (superlevelSet K ψ a) B i, w ∈ G.See t (pullbackToLevel i I) := fun ha w hw =>
    ht (mem_cube_mono hw (fun v hv => ⟨hv.1, ha.trans hv.2⟩))
  obtain ⟨r1, k1, k2⟩ := hG i (cube (superlevelSet K ψ (c - d)) B i) (ψ.pullbackToLevel i) (c + d / 2) (c + d) r0 t
    ((hK.superlevelSet ψ _).cube B i).1 (by linarith)
    (by rw [sublevelSet_cube]; exact fun w hw => mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (g0 hw))
    (fun w hw => mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (tt hx.le w hw.1))
    (by rw [sublevelSet_cube, superlevelSet_cube]; exact g2)
  rw [sublevelSet_cube] at k1
  rw [superlevelSet_cube] at k2
  have r1I : ∀ w ∈ cube (superlevelSet K ψ (c - d)) B i, w ∈ G.See r1 (pullbackToLevel i I) := fun w hw => by
    rcases le_total (ψ.logAbs (projToBase i w)) (c + d) with h | h
    · have hw' : w ∈ cube Kd B i := cube.of_projToBase_mem hw ⟨cube.projToBase_mem hw, h⟩
      exact equivalenceLocus.mem_seeingLocus_of_mem (k1 hw') (g0 hw')
    · exact equivalenceLocus.mem_seeingLocus_of_mem (k2 (cube.of_projToBase_mem hw ⟨cube.projToBase_mem hw, by linarith⟩)) (tt hx.le w hw)
  have ss : ∀ w ∈ cube (sublevelSet (superlevelSet K ψ x) ψ (c - d / 2)) B i, w ∈ G.See s (pullbackToLevel i I) := fun w hw =>
    hs (mem_cube_mono hw (fun v hv => ⟨hv.1.1, by have := hv.2; linarith⟩))
  obtain ⟨r, l1, l2⟩ := hG i (cube (superlevelSet K ψ x) B i) (ψ.pullbackToLevel i) (c - d) (c - d / 2) s r1
    ((hK.superlevelSet ψ _).cube B i).1 (by linarith)
    (by rw [sublevelSet_cube]; exact fun w hw => mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (ss w hw))
    (by rw [superlevelSet_cube]; exact fun w hw => mem_seeingLocusOfQFunction_of_mem_seeingLocus_mul (r1I w (mem_cube_mono hw (fun v hv => ⟨hv.1.1, hv.2⟩))))
    (by
      rw [sublevelSet_cube, superlevelSet_cube]
      intro w hw
      have hb := cube.projToBase_mem hw
      have hw' : w ∈ cube (sublevelSet Kd ψ (c - d / 2)) B i :=
        cube.of_projToBase_mem hw ⟨⟨⟨hb.1.1.1, hb.2⟩, by have := hb.1.2; linarith⟩, hb.1.2⟩
      exact equivalenceLocus.symm (equivalenceLocus.trans (k1 (c1 (Or.inl hw'))) (g1 (Or.inl hw'))))
  rw [sublevelSet_cube] at l1
  rw [superlevelSet_cube] at l2
  have far : ∀ w ∈ cube (superlevelSet K ψ (c + d / 2)) B i, w ∈ equivalenceLocus r t := fun w hw => by
    have hb := cube.projToBase_mem hw
    have h2 := hb.2
    exact equivalenceLocus.trans (l2 (cube.of_projToBase_mem hw ⟨⟨hb.1, by linarith⟩, by linarith⟩))
      (k2 (cube.of_projToBase_mem hw ⟨⟨hb.1, by linarith⟩, h2⟩))
  refine ⟨c - d / 2, c + d / 2, r, by linarith, by linarith, by linarith, fun w hw => ?_, fun w hw => ?_,
    far, fun w hw => ?_⟩
  · have hb := cube.projToBase_mem hw
    rcases le_total (ψ.logAbs (projToBase i w)) (c - d / 2) with h | h
    · have hw' : w ∈ cube (sublevelSet (superlevelSet K ψ x) ψ (c - d / 2)) B i := cube.of_projToBase_mem hw ⟨hb, h⟩
      exact equivalenceLocus.mem_seeingLocus_of_mem (l1 hw') (ss w hw')
    · exact equivalenceLocus.mem_seeingLocus_of_mem (l2 (cube.of_projToBase_mem hw ⟨hb, by linarith⟩)) (r1I w (cube.of_projToBase_mem hw ⟨hb.1, by linarith⟩))
  · have hb := cube.projToBase_mem hw
    exact l1 (cube.of_projToBase_mem hw ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩)
  · have hb := cubeBoundary.projToBase_mem hw
    have hc := cubeBoundary_subset_cube hw
    rcases le_total (ψ.logAbs (projToBase i w)) (c + d / 2) with h | h
    · have hst' : w ∈ equivalenceLocus s t := hst (cubeBoundary.of_projToBase_mem hw ⟨⟨hb.1, by linarith⟩, hb.2⟩)
      refine equivalenceLocus.trans ?_ hst'
      rcases le_total (ψ.logAbs (projToBase i w)) (c - d / 2) with h' | h'
      · exact l1 (cube.of_projToBase_mem hc ⟨hb, h'⟩)
      · have hk : projToBase i w ∈ Kd := ⟨⟨hb.1, by linarith⟩, by linarith⟩
        exact equivalenceLocus.trans (l2 (cube.of_projToBase_mem hc ⟨hb, by linarith⟩))
          (equivalenceLocus.trans (k1 (cube.of_projToBase_mem hc hk)) (g1 (Or.inr (cubeBoundary.of_projToBase_mem hw hk))))
    · exact far w (cube.of_projToBase_mem hc ⟨hb.1, h⟩)
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
