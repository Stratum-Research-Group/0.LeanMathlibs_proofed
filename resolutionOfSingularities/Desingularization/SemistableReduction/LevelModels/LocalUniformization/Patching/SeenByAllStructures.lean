import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.GermGluing
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
open Set
variable {G : ValuationSpaceTower}

theorem continuous_logAbs {i} (φ : G.QFunction i) : Continuous φ.logAbs :=
  (G.lg_cont φ.num).sub (G.lg_cont φ.den)

def IsSeenByAllStructures {i} (J : G.LogFunctionIndex i) : Prop := ∀ s : G.Str i, G.See s (G.one i) ⊆ G.See s J
def IsQuotientSeenByAllStructures {i} (φ : G.QFunction i) : Prop := IsSeenByAllStructures φ.num ∧ IsSeenByAllStructures φ.den

theorem IsQuotientSeenByAllStructures.seeingLocus_one_subset {i} {φ : G.QFunction i} (h : IsQuotientSeenByAllStructures φ) (s : G.Str i) : G.See s (G.one i) ⊆ seeingLocusOfQFunction s φ :=
  fun _ hw => ⟨h.1 s hw, h.2 s hw⟩
theorem IsSeenByAllStructures.one (i) : IsSeenByAllStructures (G.one i) := fun _ _ h => h
theorem IsSeenByAllStructures.uniformizer (i) : IsSeenByAllStructures (G.pi i) := fun s => G.see_pi s
theorem IsSeenByAllStructures.coord (i l) : IsSeenByAllStructures (G.crd i l) := fun s => G.see_crd s l
theorem IsSeenByAllStructures.mul {i} {a b : G.LogFunctionIndex i} (ha : IsSeenByAllStructures a) (hb : IsSeenByAllStructures b) : IsSeenByAllStructures (G.mul a b) :=
  fun s w h => by rw [G.see_mul]; exact ⟨ha s h, hb s h⟩
theorem IsSeenByAllStructures.sup {i} {a b : G.LogFunctionIndex i} (ha : IsSeenByAllStructures a) (hb : IsSeenByAllStructures b) : IsSeenByAllStructures (G.sup a b) :=
  fun s _ h => G.see_sup s a b ⟨ha s h, hb s h⟩
theorem IsSeenByAllStructures.pow {i} {a : G.LogFunctionIndex i} (ha : IsSeenByAllStructures a) (q) : IsSeenByAllStructures (G.pow a q) :=
  fun s w h => by rw [G.see_pow]; exact ha s h

theorem exists_logAbs_eq_const (i) (q : ℚ) : ∃ φ : G.QFunction i, IsQuotientSeenByAllStructures φ ∧ ∀ w, φ.logAbs w = q := by
  rcases lt_trichotomy q 0 with h | h | h
  · refine ⟨⟨G.pow (G.pi i) ⟨-q, by linarith⟩, G.one i⟩, ⟨(IsSeenByAllStructures.uniformizer i).pow _, IsSeenByAllStructures.one i⟩, fun w => ?_⟩
    simp [QFunction.logAbs, G.lg_pow, G.lg_pi, G.lg_one]
  · refine ⟨⟨G.one i, G.one i⟩, ⟨IsSeenByAllStructures.one i, IsSeenByAllStructures.one i⟩, fun w => ?_⟩
    simp [QFunction.logAbs, h]
  · refine ⟨⟨G.one i, G.pow (G.pi i) ⟨q, h⟩⟩, ⟨IsSeenByAllStructures.one i, (IsSeenByAllStructures.uniformizer i).pow _⟩, fun w => ?_⟩
    simp [QFunction.logAbs, G.lg_pow, G.lg_pi, G.lg_one]

def quotientDiv {i} (a b : G.QFunction i) : G.QFunction i := ⟨G.mul a.num b.den, G.mul a.den b.num⟩
theorem logAbs_quotientDiv {i} (a b : G.QFunction i) (w) : (quotientDiv a b).logAbs w = a.logAbs w - b.logAbs w := by
  simp only [quotientDiv, QFunction.logAbs, G.lg_mul]; ring
theorem IsQuotientSeenByAllStructures.quotientDiv {i} {a b : G.QFunction i} (ha : IsQuotientSeenByAllStructures a) (hb : IsQuotientSeenByAllStructures b) : IsQuotientSeenByAllStructures (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes.quotientDiv a b) :=
  ⟨ha.1.mul hb.2, ha.2.mul hb.1⟩
def quotientOfIdeal {i} (J : G.LogFunctionIndex i) : G.QFunction i := ⟨J, G.one i⟩
theorem logAbs_quotientOfIdeal {i} (J : G.LogFunctionIndex i) (w) : (quotientOfIdeal J).logAbs w = G.lg J w := by
  simp [quotientOfIdeal, QFunction.logAbs, G.lg_one]
def quotientPowPos {i} (a : G.QFunction i) (q : {q : ℚ // 0 < q}) : G.QFunction i := ⟨G.pow a.num q, G.pow a.den q⟩
theorem logAbs_quotientPowPos {i} (a : G.QFunction i) (q w) : (quotientPowPos a q).logAbs w = (q.1 : ℝ) * a.logAbs w := by
  simp only [quotientPowPos, QFunction.logAbs, G.lg_pow]; ring
def quotientMin {i} (a b : G.QFunction i) : G.QFunction i :=
  ⟨G.mul a.num b.num, G.sup (G.mul a.den b.num) (G.mul b.den a.num)⟩
theorem logAbs_quotientMin {i} (a b : G.QFunction i) (w) : (quotientMin a b).logAbs w = min (a.logAbs w) (b.logAbs w) := by
  simp only [quotientMin, QFunction.logAbs, G.lg_mul, G.lg_sup, max_def, min_def]
  split_ifs <;> linarith
theorem IsQuotientSeenByAllStructures.quotientMin {i} {a b : G.QFunction i} (ha : IsQuotientSeenByAllStructures a) (hb : IsQuotientSeenByAllStructures b) : IsQuotientSeenByAllStructures (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes.quotientMin a b) :=
  ⟨ha.1.mul hb.1, (ha.2.mul hb.1).sup (hb.2.mul ha.1)⟩

theorem exists_logAbs_eq_finset_min {i} {ι : Type*} (φ : ι → G.QFunction i) (S : Finset ι) (hS : S.Nonempty) :
    ∃ ψ : G.QFunction i, ((∀ l ∈ S, IsQuotientSeenByAllStructures (φ l)) → IsQuotientSeenByAllStructures ψ) ∧
      ∀ w, (∀ l ∈ S, ψ.logAbs w ≤ (φ l).logAbs w) ∧ ∃ l ∈ S, ψ.logAbs w = (φ l).logAbs w := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨φ a, fun h => h a (by simp), fun w => by simp⟩
  | cons a S ha hS ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    refine ⟨quotientMin (φ a) ψ, fun h => (h a (by simp)).quotientMin (h1 fun l hl => h l (by simp [hl])), fun w => ?_⟩
    rw [logAbs_quotientMin]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Finset.mem_cons.1 hl with rfl | hl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((h2 w).1 l hl)
    · obtain ⟨l, hl, e⟩ := (h2 w).2
      rcases min_choice ((φ a).logAbs w) (ψ.logAbs w) with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨l, by simp [hl], h.trans e⟩

theorem seeingLocus_subset_of_logAbs_eq {i} (s : G.Str i) {J J' : G.LogFunctionIndex i} (h : ∀ w, G.lg J w = G.lg J' w) :
    G.See s J ⊆ G.See s J' := fun w hw =>
  G.see_loc s (G.one i) (G.one i) J J' (-1) 1 w (G.see_sub s J hw) (G.see_sub s J hw)
    (by simp) (by simp) (fun w' _ _ => h w') hw

theorem isOpen_equivalenceLocus {i} (s t : G.Str i) : IsOpen (equivalenceLocus s t) := (G.see_open _ _).inter (G.see_open _ _)
theorem mem_equivalenceLocus_symm {i} {s t : G.Str i} {w} (h : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus t s := ⟨h.2, h.1⟩
theorem mem_seeingLocus_of_mem_equivalenceLocus {i} {s t : G.Str i} {w J} (h : w ∈ equivalenceLocus s t) (h' : w ∈ G.See t J) : w ∈ G.See s J :=
  G.see_trans s t J ⟨h.1, h'⟩
theorem mem_equivalenceLocus_trans {i} {s t r : G.Str i} {w} (h : w ∈ equivalenceLocus s t) (h' : w ∈ equivalenceLocus t r) : w ∈ equivalenceLocus s r :=
  ⟨mem_seeingLocus_of_mem_equivalenceLocus h h'.1, mem_seeingLocus_of_mem_equivalenceLocus (mem_equivalenceLocus_symm h') h.2⟩

def projToBase : (i : ℕ) → G.L i → G.L 0
  | 0, w => w
  | i+1, w => projToBase i (G.pr i w)
theorem continuous_projToBase : ∀ i, Continuous (projToBase (G := G) i)
  | 0 => continuous_id
  | i+1 => (continuous_projToBase i).comp (G.pr_cont i)
theorem logAbs_pullbackToLevel (J : G.LogFunctionIndex 0) : ∀ i w, G.lg (pullbackToLevel i J) w = G.lg J (projToBase i w)
  | 0, _ => rfl
  | i+1, w => by rw [pullbackToLevel, G.lg_pull, logAbs_pullbackToLevel J i]; rfl
theorem seeingLocus_pullbackToLevel_mul {i} (s : G.Str i) (a b : G.LogFunctionIndex 0) :
    G.See s (pullbackToLevel i (G.mul a b)) = G.See s (pullbackToLevel i a) ∩ G.See s (pullbackToLevel i b) := by
  rw [← G.see_mul]
  exact Subset.antisymm (seeingLocus_subset_of_logAbs_eq s fun w => by simp only [logAbs_pullbackToLevel, G.lg_mul])
    (seeingLocus_subset_of_logAbs_eq s fun w => by simp only [logAbs_pullbackToLevel, G.lg_mul])
def quotientPullbackToLevel (i) (φ : G.QFunction 0) : G.QFunction i := ⟨pullbackToLevel i φ.num, pullbackToLevel i φ.den⟩
theorem logAbs_quotientPullbackToLevel (i) (φ : G.QFunction 0) (w) : (quotientPullbackToLevel i φ).logAbs w = φ.logAbs (projToBase i w) := by
  simp only [quotientPullbackToLevel, QFunction.logAbs, logAbs_pullbackToLevel]

theorem mem_cube_iff (K : Set (G.L 0)) (B : LogBox) : ∀ i (u : G.L i), u ∈ cube K B i ↔
    projToBase i u ∈ K ∧ ∀ l : Fin i, B.lo l ≤ G.lg (G.crd i l) u ∧ G.lg (G.crd i l) u ≤ B.hi l
  | 0, u => by simp [cube, projToBase]
  | i+1, u => by
    rw [Fin.forall_fin_succ']
    simp only [cube, mem_setOf_eq, mem_cube_iff K B i, projToBase, G.crd_last, G.crd_cast, G.lg_pull,
      Fin.val_castSucc, Fin.val_last, and_assoc]
theorem mem_cubeBoundary_iff (K : Set (G.L 0)) (B : LogBox) : ∀ i (u : G.L i), u ∈ cubeBoundary K B i ↔
    u ∈ cube K B i ∧ ∃ l : Fin i, G.lg (G.crd i l) u = B.lo l ∨ G.lg (G.crd i l) u = B.hi l
  | 0, u => by simp [cubeBoundary]
  | i+1, u => by
    rw [Fin.exists_fin_succ']
    simp only [cubeBoundary, mem_setOf_eq, mem_cubeBoundary_iff K B i, G.crd_last, G.crd_cast, G.lg_pull,
      Fin.val_castSucc, Fin.val_last]
    refine and_congr_right fun h => or_congr_left ?_
    exact and_iff_right h.1

theorem isCompact_cube {K : Set (G.L 0)} (hK : IsCompact K) (B : LogBox) (i) : IsCompact (cube K B i) := by
  have : cube K B i = projToBase i ⁻¹' K ∩ ⋂ l : Fin i, G.lg (G.crd i l) ⁻¹' Icc (B.lo l) (B.hi l) := by
    ext u; simp [mem_cube_iff]
  rw [this]
  exact ((hK.isClosed.preimage (continuous_projToBase i)).inter
    (isClosed_iInter fun l => isClosed_Icc.preimage (G.lg_cont _))).isCompact
theorem isCompact_cubeBoundary {K : Set (G.L 0)} (hK : IsCompact K) (B : LogBox) (i) : IsCompact (cubeBoundary K B i) := by
  have : cubeBoundary K B i = cube K B i ∩ ⋃ l : Fin i, G.lg (G.crd i l) ⁻¹' {B.lo l, B.hi l} := by
    ext u; simp [mem_cubeBoundary_iff]
  rw [this]
  exact (isCompact_cube hK B i).inter_right
    (isClosed_iUnion_of_finite fun l => (toFinite _).isClosed.preimage (G.lg_cont _))
theorem mem_cube_of_projToBase_mem {K K' : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cube K B i) (h' : projToBase i u ∈ K') :
    u ∈ cube K' B i := (mem_cube_iff _ _ _ _).2 ⟨h', ((mem_cube_iff _ _ _ _).1 h).2⟩
theorem projToBase_mem_of_mem_cube {K : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cube K B i) : projToBase i u ∈ K :=
  ((mem_cube_iff _ _ _ _).1 h).1
theorem mem_cube_of_mem_cubeBoundary {K : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cubeBoundary K B i) : u ∈ cube K B i :=
  ((mem_cubeBoundary_iff _ _ _ _).1 h).1
theorem mem_cubeBoundary_of_projToBase_mem {K K' : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cubeBoundary K B i) (h' : projToBase i u ∈ K') :
    u ∈ cubeBoundary K' B i := (mem_cubeBoundary_iff _ _ _ _).2 ⟨mem_cube_of_projToBase_mem (mem_cube_of_mem_cubeBoundary h) h', ((mem_cubeBoundary_iff _ _ _ _).1 h).2⟩

theorem logAbs_eq_of_mem_levelClass {i} (φ : G.QFunction i) {w w'} (h : w' ∈ levelClass w) : φ.logAbs w' = φ.logAbs w := by
  simp only [QFunction.logAbs, h φ.num, h φ.den]
theorem isCompact_sublevelSet {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (sublevelSet K φ a) :=
  h.inter_right (isClosed_le (continuous_logAbs φ) continuous_const)
theorem isCompact_superlevelSet {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (superlevelSet K φ a) :=
  h.inter_right (isClosed_le continuous_const (continuous_logAbs φ))
theorem isSaturatedCompact_sublevelSet {i} {K : Set (G.L i)} (h : IsSaturatedCompact K) (φ a) : IsSaturatedCompact (sublevelSet K φ a) :=
  ⟨isCompact_sublevelSet h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', (logAbs_eq_of_mem_levelClass φ h').le.trans hw.2⟩⟩
theorem isSaturatedCompact_superlevelSet {i} {K : Set (G.L i)} (h : IsSaturatedCompact K) (φ a) : IsSaturatedCompact (superlevelSet K φ a) :=
  ⟨isCompact_superlevelSet h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', hw.2.trans (logAbs_eq_of_mem_levelClass φ h').ge⟩⟩
theorem isSaturatedCompact_levelClass {i} (w : G.L i) : IsSaturatedCompact (levelClass w) := by
  refine ⟨?_, fun w' h w'' h' J => (h' J).trans (h J)⟩
  have : levelClass w = ⋂ J, G.lg J ⁻¹' {G.lg J w} := by ext; simp [levelClass]
  rw [this]
  exact (isClosed_iInter fun J => isClosed_singleton.preimage (G.lg_cont J)).isCompact
theorem isSaturatedCompact_cube {K : Set (G.L 0)} (h : IsSaturatedCompact K) (B : LogBox) (i) : IsSaturatedCompact (cube K B i) := by
  refine ⟨isCompact_cube h.1 B i, fun u hu u' h' => (mem_cube_iff _ _ _ _).2 ⟨?_, fun l => ?_⟩⟩
  · exact h.2 _ (projToBase_mem_of_mem_cube hu) fun J => by rw [← logAbs_pullbackToLevel, ← logAbs_pullbackToLevel]; exact h' _
  · rw [h']; exact ((mem_cube_iff _ _ _ _).1 hu).2 l
theorem hasWalls_mono {K K' : Set (G.L 0)} {k} (h : HasWalls K k) (h' : K' ⊆ K) : HasWalls K' k := by
  obtain ⟨φ, c, h1, h2⟩ := h
  exact ⟨φ, c, fun l w hw => h1 l w (h' hw), h2⟩
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.LevelSetCubes
