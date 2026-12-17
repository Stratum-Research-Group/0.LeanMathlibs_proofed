import Desingularization.CubePatching.UniformizationGerms
namespace Desingularization.Patching.UniformizationData.SeenByAllFunctions
open Set
variable {G : UniformizationData}

theorem continuous_logAbs {i} (φ : G.QFunction i) : Continuous φ.logAbs :=
  (G.lg_cont φ.num).sub (G.lg_cont φ.den)

def IsSeenByAll {i} (J : G.LogFunctionIndex i) : Prop := ∀ s : G.Str i, G.See s (G.one i) ⊆ G.See s J
def IsSeenByAllFunction {i} (φ : G.QFunction i) : Prop := IsSeenByAll φ.num ∧ IsSeenByAll φ.den

theorem IsSeenByAllFunction.seenLocus_one_subset_seenLocusFun {i} {φ : G.QFunction i} (h : IsSeenByAllFunction φ) (s : G.Str i) : G.See s (G.one i) ⊆ principalLocusQFunction s φ :=
  fun _ hw => ⟨h.1 s hw, h.2 s hw⟩
theorem IsSeenByAll.one (i) : IsSeenByAll (G.one i) := fun _ _ h => h
theorem IsSeenByAll.uniformizer (i) : IsSeenByAll (G.pi i) := fun s => G.see_pi s
theorem IsSeenByAll.coord (i l) : IsSeenByAll (G.crd i l) := fun s => G.see_crd s l
theorem IsSeenByAll.mul {i} {a b : G.LogFunctionIndex i} (ha : IsSeenByAll a) (hb : IsSeenByAll b) : IsSeenByAll (G.mul a b) :=
  fun s w h => by rw [G.see_mul]; exact ⟨ha s h, hb s h⟩
theorem IsSeenByAll.sup {i} {a b : G.LogFunctionIndex i} (ha : IsSeenByAll a) (hb : IsSeenByAll b) : IsSeenByAll (G.sup a b) :=
  fun s _ h => G.see_sup s a b ⟨ha s h, hb s h⟩
theorem IsSeenByAll.pow {i} {a : G.LogFunctionIndex i} (ha : IsSeenByAll a) (q) : IsSeenByAll (G.pow a q) :=
  fun s w h => by rw [G.see_pow]; exact ha s h

theorem exists_const_isSeenByAllFunction (i) (q : ℚ) : ∃ φ : G.QFunction i, IsSeenByAllFunction φ ∧ ∀ w, φ.logAbs w = q := by
  rcases lt_trichotomy q 0 with h | h | h
  · refine ⟨⟨G.pow (G.pi i) ⟨-q, by linarith⟩, G.one i⟩, ⟨(IsSeenByAll.uniformizer i).pow _, IsSeenByAll.one i⟩, fun w => ?_⟩
    simp [QFunction.logAbs, G.lg_pow, G.lg_pi, G.lg_one]
  · refine ⟨⟨G.one i, G.one i⟩, ⟨IsSeenByAll.one i, IsSeenByAll.one i⟩, fun w => ?_⟩
    simp [QFunction.logAbs, h]
  · refine ⟨⟨G.one i, G.pow (G.pi i) ⟨q, h⟩⟩, ⟨IsSeenByAll.one i, (IsSeenByAll.uniformizer i).pow _⟩, fun w => ?_⟩
    simp [QFunction.logAbs, G.lg_pow, G.lg_pi, G.lg_one]

def divQFun {i} (a b : G.QFunction i) : G.QFunction i := ⟨G.mul a.num b.den, G.mul a.den b.num⟩
theorem logAbs_divQFun {i} (a b : G.QFunction i) (w) : (divQFun a b).logAbs w = a.logAbs w - b.logAbs w := by
  simp only [divQFun, QFunction.logAbs, G.lg_mul]; ring
theorem IsSeenByAllFunction.divQFun {i} {a b : G.QFunction i} (ha : IsSeenByAllFunction a) (hb : IsSeenByAllFunction b) : IsSeenByAllFunction (Desingularization.Patching.UniformizationData.SeenByAllFunctions.divQFun a b) :=
  ⟨ha.1.mul hb.2, ha.2.mul hb.1⟩
def qFunOfIdeal {i} (J : G.LogFunctionIndex i) : G.QFunction i := ⟨J, G.one i⟩
theorem logAbs_qFunOfIdeal {i} (J : G.LogFunctionIndex i) (w) : (qFunOfIdeal J).logAbs w = G.lg J w := by
  simp [qFunOfIdeal, QFunction.logAbs, G.lg_one]
def powQFun {i} (a : G.QFunction i) (q : {q : ℚ // 0 < q}) : G.QFunction i := ⟨G.pow a.num q, G.pow a.den q⟩
theorem logAbs_powQFun {i} (a : G.QFunction i) (q w) : (powQFun a q).logAbs w = (q.1 : ℝ) * a.logAbs w := by
  simp only [powQFun, QFunction.logAbs, G.lg_pow]; ring
def minQFun {i} (a b : G.QFunction i) : G.QFunction i :=
  ⟨G.mul a.num b.num, G.sup (G.mul a.den b.num) (G.mul b.den a.num)⟩
theorem logAbs_minQFun {i} (a b : G.QFunction i) (w) : (minQFun a b).logAbs w = min (a.logAbs w) (b.logAbs w) := by
  simp only [minQFun, QFunction.logAbs, G.lg_mul, G.lg_sup, max_def, min_def]
  split_ifs <;> linarith
theorem IsSeenByAllFunction.minQFun {i} {a b : G.QFunction i} (ha : IsSeenByAllFunction a) (hb : IsSeenByAllFunction b) : IsSeenByAllFunction (Desingularization.Patching.UniformizationData.SeenByAllFunctions.minQFun a b) :=
  ⟨ha.1.mul hb.1, (ha.2.mul hb.1).sup (hb.2.mul ha.1)⟩

theorem exists_min_isSeenByAllFunction {i} {ι : Type*} (φ : ι → G.QFunction i) (S : Finset ι) (hS : S.Nonempty) :
    ∃ ψ : G.QFunction i, ((∀ l ∈ S, IsSeenByAllFunction (φ l)) → IsSeenByAllFunction ψ) ∧
      ∀ w, (∀ l ∈ S, ψ.logAbs w ≤ (φ l).logAbs w) ∧ ∃ l ∈ S, ψ.logAbs w = (φ l).logAbs w := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨φ a, fun h => h a (by simp), fun w => by simp⟩
  | cons a S ha hS ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    refine ⟨minQFun (φ a) ψ, fun h => (h a (by simp)).minQFun (h1 fun l hl => h l (by simp [hl])), fun w => ?_⟩
    rw [logAbs_minQFun]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Finset.mem_cons.1 hl with rfl | hl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((h2 w).1 l hl)
    · obtain ⟨l, hl, e⟩ := (h2 w).2
      rcases min_choice ((φ a).logAbs w) (ψ.logAbs w) with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨l, by simp [hl], h.trans e⟩

theorem seenLocus_subset_of_logAbs_eq {i} (s : G.Str i) {J J' : G.LogFunctionIndex i} (h : ∀ w, G.lg J w = G.lg J' w) :
    G.See s J ⊆ G.See s J' := fun w hw =>
  G.see_loc s (G.one i) (G.one i) J J' (-1) 1 w (G.see_sub s J hw) (G.see_sub s J hw)
    (by simp) (by simp) (fun w' _ _ => h w') hw

theorem isOpen_equivLocus {i} (s t : G.Str i) : IsOpen (equivLocus s t) := (G.see_open _ _).inter (G.see_open _ _)
theorem mem_equivLocus_symm {i} {s t : G.Str i} {w} (h : w ∈ equivLocus s t) : w ∈ equivLocus t s := ⟨h.2, h.1⟩
theorem mem_seenLocus_of_mem_equivLocus {i} {s t : G.Str i} {w J} (h : w ∈ equivLocus s t) (h' : w ∈ G.See t J) : w ∈ G.See s J :=
  G.see_trans s t J ⟨h.1, h'⟩
theorem mem_equivLocus_trans {i} {s t r : G.Str i} {w} (h : w ∈ equivLocus s t) (h' : w ∈ equivLocus t r) : w ∈ equivLocus s r :=
  ⟨mem_seenLocus_of_mem_equivLocus h h'.1, mem_seenLocus_of_mem_equivLocus (mem_equivLocus_symm h') h.2⟩

def projToBase : (i : ℕ) → G.L i → G.L 0
  | 0, w => w
  | i+1, w => projToBase i (G.pr i w)
theorem continuous_projToBase : ∀ i, Continuous (projToBase (G := G) i)
  | 0 => continuous_id
  | i+1 => (continuous_projToBase i).comp (G.pr_cont i)
theorem logAbs_pullbackFromZero (J : G.LogFunctionIndex 0) : ∀ i w, G.lg (pullbackFromZero i J) w = G.lg J (projToBase i w)
  | 0, _ => rfl
  | i+1, w => by rw [pullbackFromZero, G.lg_pull, logAbs_pullbackFromZero J i]; rfl
theorem seenLocus_pullbackFromZero_mul {i} (s : G.Str i) (a b : G.LogFunctionIndex 0) :
    G.See s (pullbackFromZero i (G.mul a b)) = G.See s (pullbackFromZero i a) ∩ G.See s (pullbackFromZero i b) := by
  rw [← G.see_mul]
  exact Subset.antisymm (seenLocus_subset_of_logAbs_eq s fun w => by simp only [logAbs_pullbackFromZero, G.lg_mul])
    (seenLocus_subset_of_logAbs_eq s fun w => by simp only [logAbs_pullbackFromZero, G.lg_mul])
def pullQFun (i) (φ : G.QFunction 0) : G.QFunction i := ⟨pullbackFromZero i φ.num, pullbackFromZero i φ.den⟩
theorem logAbs_pullQFun (i) (φ : G.QFunction 0) (w) : (pullQFun i φ).logAbs w = φ.logAbs (projToBase i w) := by
  simp only [pullQFun, QFunction.logAbs, logAbs_pullbackFromZero]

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
theorem isCompact_sublevel {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (sublevel K φ a) :=
  h.inter_right (isClosed_le (continuous_logAbs φ) continuous_const)
theorem isCompact_superlevel {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (superlevel K φ a) :=
  h.inter_right (isClosed_le continuous_const (continuous_logAbs φ))
theorem isSaturated_sublevel {i} {K : Set (G.L i)} (h : IsSaturated K) (φ a) : IsSaturated (sublevel K φ a) :=
  ⟨isCompact_sublevel h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', (logAbs_eq_of_mem_levelClass φ h').le.trans hw.2⟩⟩
theorem isSaturated_superlevel {i} {K : Set (G.L i)} (h : IsSaturated K) (φ a) : IsSaturated (superlevel K φ a) :=
  ⟨isCompact_superlevel h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', hw.2.trans (logAbs_eq_of_mem_levelClass φ h').ge⟩⟩
theorem isSaturated_levelClass {i} (w : G.L i) : IsSaturated (levelClass w) := by
  refine ⟨?_, fun w' h w'' h' J => (h' J).trans (h J)⟩
  have : levelClass w = ⋂ J, G.lg J ⁻¹' {G.lg J w} := by ext; simp [levelClass]
  rw [this]
  exact (isClosed_iInter fun J => isClosed_singleton.preimage (G.lg_cont J)).isCompact
theorem isSaturated_cube {K : Set (G.L 0)} (h : IsSaturated K) (B : LogBox) (i) : IsSaturated (cube K B i) := by
  refine ⟨isCompact_cube h.1 B i, fun u hu u' h' => (mem_cube_iff _ _ _ _).2 ⟨?_, fun l => ?_⟩⟩
  · exact h.2 _ (projToBase_mem_of_mem_cube hu) fun J => by rw [← logAbs_pullbackFromZero, ← logAbs_pullbackFromZero]; exact h' _
  · rw [h']; exact ((mem_cube_iff _ _ _ _).1 hu).2 l
theorem hasWalls_of_subset {K K' : Set (G.L 0)} {k} (h : HasWalls K k) (h' : K' ⊆ K) : HasWalls K' k := by
  obtain ⟨φ, c, h1, h2⟩ := h
  exact ⟨φ, c, fun l w hw => h1 l w (h' hw), h2⟩
end Desingularization.Patching.UniformizationData.SeenByAllFunctions
