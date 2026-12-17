import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ValuationSpaceTower
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci
open Set
variable {G : ValuationSpaceTower}

theorem continuous_log {i} (φ : G.QFunction i) : Continuous φ.log :=
  (G.lg_cont φ.num).sub (G.lg_cont φ.den)

def IsUniversallySeen {i} (J : G.LogFunctionIndex i) : Prop := ∀ s : G.Str i, G.See s (G.one i) ⊆ G.See s J
def IsUniversallySeenFraction {i} (φ : G.QFunction i) : Prop := IsUniversallySeen φ.num ∧ IsUniversallySeen φ.den

theorem IsUniversallySeenFraction.seenLocus_one_subset_qFunctionSeenLocus {i} {φ : G.QFunction i} (h : IsUniversallySeenFraction φ) (s : G.Str i) : G.See s (G.one i) ⊆ qFunctionSeenLocus s φ :=
  fun _ hw => ⟨h.1 s hw, h.2 s hw⟩
theorem IsUniversallySeen.one (i) : IsUniversallySeen (G.one i) := fun _ _ h => h
theorem IsUniversallySeen.uniformizer (i) : IsUniversallySeen (G.pi i) := fun s => G.see_pi s
theorem IsUniversallySeen.coordinate (i l) : IsUniversallySeen (G.crd i l) := fun s => G.see_crd s l
theorem IsUniversallySeen.mul {i} {a b : G.LogFunctionIndex i} (ha : IsUniversallySeen a) (hb : IsUniversallySeen b) : IsUniversallySeen (G.mul a b) :=
  fun s w h => by rw [G.see_mul]; exact ⟨ha s h, hb s h⟩
theorem IsUniversallySeen.sup {i} {a b : G.LogFunctionIndex i} (ha : IsUniversallySeen a) (hb : IsUniversallySeen b) : IsUniversallySeen (G.sup a b) :=
  fun s _ h => G.see_sup s a b ⟨ha s h, hb s h⟩
theorem IsUniversallySeen.ratPow {i} {a : G.LogFunctionIndex i} (ha : IsUniversallySeen a) (q) : IsUniversallySeen (G.pow a q) :=
  fun s w h => by rw [G.see_pow]; exact ha s h

theorem exists_const_isUniversallySeenFraction (i) (q : ℚ) : ∃ φ : G.QFunction i, IsUniversallySeenFraction φ ∧ ∀ w, φ.log w = q := by
  rcases lt_trichotomy q 0 with h | h | h
  · refine ⟨⟨G.pow (G.pi i) ⟨-q, by linarith⟩, G.one i⟩, ⟨(IsUniversallySeen.uniformizer i).ratPow _, IsUniversallySeen.one i⟩, fun w => ?_⟩
    simp [QFunction.log, G.lg_pow, G.lg_pi, G.lg_one]
  · refine ⟨⟨G.one i, G.one i⟩, ⟨IsUniversallySeen.one i, IsUniversallySeen.one i⟩, fun w => ?_⟩
    simp [QFunction.log, h]
  · refine ⟨⟨G.one i, G.pow (G.pi i) ⟨q, h⟩⟩, ⟨IsUniversallySeen.one i, (IsUniversallySeen.uniformizer i).ratPow _⟩, fun w => ?_⟩
    simp [QFunction.log, G.lg_pow, G.lg_pi, G.lg_one]

def divFraction {i} (a b : G.QFunction i) : G.QFunction i := ⟨G.mul a.num b.den, G.mul a.den b.num⟩
theorem log_divFraction {i} (a b : G.QFunction i) (w) : (divFraction a b).log w = a.log w - b.log w := by
  simp only [divFraction, QFunction.log, G.lg_mul]; ring
theorem IsUniversallySeenFraction.divFraction {i} {a b : G.QFunction i} (ha : IsUniversallySeenFraction a) (hb : IsUniversallySeenFraction b) : IsUniversallySeenFraction (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci.divFraction a b) :=
  ⟨ha.1.mul hb.2, ha.2.mul hb.1⟩
def ofIdeal {i} (J : G.LogFunctionIndex i) : G.QFunction i := ⟨J, G.one i⟩
theorem log_ofIdeal {i} (J : G.LogFunctionIndex i) (w) : (ofIdeal J).log w = G.lg J w := by
  simp [ofIdeal, QFunction.log, G.lg_one]
def powPosRat {i} (a : G.QFunction i) (q : {q : ℚ // 0 < q}) : G.QFunction i := ⟨G.pow a.num q, G.pow a.den q⟩
theorem log_powPosRat {i} (a : G.QFunction i) (q w) : (powPosRat a q).log w = (q.1 : ℝ) * a.log w := by
  simp only [powPosRat, QFunction.log, G.lg_pow]; ring
def minFraction {i} (a b : G.QFunction i) : G.QFunction i :=
  ⟨G.mul a.num b.num, G.sup (G.mul a.den b.num) (G.mul b.den a.num)⟩
theorem log_minFraction {i} (a b : G.QFunction i) (w) : (minFraction a b).log w = min (a.log w) (b.log w) := by
  simp only [minFraction, QFunction.log, G.lg_mul, G.lg_sup, max_def, min_def]
  split_ifs <;> linarith
theorem IsUniversallySeenFraction.minFraction {i} {a b : G.QFunction i} (ha : IsUniversallySeenFraction a) (hb : IsUniversallySeenFraction b) : IsUniversallySeenFraction (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci.minFraction a b) :=
  ⟨ha.1.mul hb.1, (ha.2.mul hb.1).sup (hb.2.mul ha.1)⟩

theorem exists_finset_min {i} {ι : Type*} (φ : ι → G.QFunction i) (S : Finset ι) (hS : S.Nonempty) :
    ∃ ψ : G.QFunction i, ((∀ l ∈ S, IsUniversallySeenFraction (φ l)) → IsUniversallySeenFraction ψ) ∧
      ∀ w, (∀ l ∈ S, ψ.log w ≤ (φ l).log w) ∧ ∃ l ∈ S, ψ.log w = (φ l).log w := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨φ a, fun h => h a (by simp), fun w => by simp⟩
  | cons a S ha hS ih =>
    obtain ⟨ψ, h1, h2⟩ := ih
    refine ⟨minFraction (φ a) ψ, fun h => (h a (by simp)).minFraction (h1 fun l hl => h l (by simp [hl])), fun w => ?_⟩
    rw [log_minFraction]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases Finset.mem_cons.1 hl with rfl | hl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans ((h2 w).1 l hl)
    · obtain ⟨l, hl, e⟩ := (h2 w).2
      rcases min_choice ((φ a).log w) (ψ.log w) with h | h
      · exact ⟨a, by simp, h⟩
      · exact ⟨l, by simp [hl], h.trans e⟩

theorem seenLocus_subset_of_log_eq {i} (s : G.Str i) {J J' : G.LogFunctionIndex i} (h : ∀ w, G.lg J w = G.lg J' w) :
    G.See s J ⊆ G.See s J' := fun w hw =>
  G.see_loc s (G.one i) (G.one i) J J' (-1) 1 w (G.see_sub s J hw) (G.see_sub s J hw)
    (by simp) (by simp) (fun w' _ _ => h w') hw

theorem isOpen_equivalenceLocus {i} (s t : G.Str i) : IsOpen (equivalenceLocus s t) := (G.see_open _ _).inter (G.see_open _ _)
theorem mem_equivalenceLocus_symm {i} {s t : G.Str i} {w} (h : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus t s := ⟨h.2, h.1⟩
theorem mem_seenLocus_of_mem_equivalenceLocus {i} {s t : G.Str i} {w J} (h : w ∈ equivalenceLocus s t) (h' : w ∈ G.See t J) : w ∈ G.See s J :=
  G.see_trans s t J ⟨h.1, h'⟩
theorem mem_equivalenceLocus_trans {i} {s t r : G.Str i} {w} (h : w ∈ equivalenceLocus s t) (h' : w ∈ equivalenceLocus t r) : w ∈ equivalenceLocus s r :=
  ⟨mem_seenLocus_of_mem_equivalenceLocus h h'.1, mem_seenLocus_of_mem_equivalenceLocus (mem_equivalenceLocus_symm h') h.2⟩

def baseProjection : (i : ℕ) → G.L i → G.L 0
  | 0, w => w
  | i+1, w => baseProjection i (G.pr i w)
theorem continuous_baseProjection : ∀ i, Continuous (baseProjection (G := G) i)
  | 0 => continuous_id
  | i+1 => (continuous_baseProjection i).comp (G.pr_cont i)
theorem log_pullbackFromBase (J : G.LogFunctionIndex 0) : ∀ i w, G.lg (pullbackFromBase i J) w = G.lg J (baseProjection i w)
  | 0, _ => rfl
  | i+1, w => by rw [pullbackFromBase, G.lg_pull, log_pullbackFromBase J i]; rfl
theorem seenLocus_pullbackFromBase_mul {i} (s : G.Str i) (a b : G.LogFunctionIndex 0) :
    G.See s (pullbackFromBase i (G.mul a b)) = G.See s (pullbackFromBase i a) ∩ G.See s (pullbackFromBase i b) := by
  rw [← G.see_mul]
  exact Subset.antisymm (seenLocus_subset_of_log_eq s fun w => by simp only [log_pullbackFromBase, G.lg_mul])
    (seenLocus_subset_of_log_eq s fun w => by simp only [log_pullbackFromBase, G.lg_mul])
def pullbackToLevel (i) (φ : G.QFunction 0) : G.QFunction i := ⟨pullbackFromBase i φ.num, pullbackFromBase i φ.den⟩
theorem log_pullbackToLevel (i) (φ : G.QFunction 0) (w) : (pullbackToLevel i φ).log w = φ.log (baseProjection i w) := by
  simp only [pullbackToLevel, QFunction.log, log_pullbackFromBase]

theorem mem_cube_iff (K : Set (G.L 0)) (B : LogBox) : ∀ i (u : G.L i), u ∈ cube K B i ↔
    baseProjection i u ∈ K ∧ ∀ l : Fin i, B.lo l ≤ G.lg (G.crd i l) u ∧ G.lg (G.crd i l) u ≤ B.hi l
  | 0, u => by simp [cube, baseProjection]
  | i+1, u => by
    rw [Fin.forall_fin_succ']
    simp only [cube, mem_setOf_eq, mem_cube_iff K B i, baseProjection, G.crd_last, G.crd_cast, G.lg_pull,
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
  have : cube K B i = baseProjection i ⁻¹' K ∩ ⋂ l : Fin i, G.lg (G.crd i l) ⁻¹' Icc (B.lo l) (B.hi l) := by
    ext u; simp [mem_cube_iff]
  rw [this]
  exact ((hK.isClosed.preimage (continuous_baseProjection i)).inter
    (isClosed_iInter fun l => isClosed_Icc.preimage (G.lg_cont _))).isCompact
theorem isCompact_cubeBoundary {K : Set (G.L 0)} (hK : IsCompact K) (B : LogBox) (i) : IsCompact (cubeBoundary K B i) := by
  have : cubeBoundary K B i = cube K B i ∩ ⋃ l : Fin i, G.lg (G.crd i l) ⁻¹' {B.lo l, B.hi l} := by
    ext u; simp [mem_cubeBoundary_iff]
  rw [this]
  exact (isCompact_cube hK B i).inter_right
    (isClosed_iUnion_of_finite fun l => (toFinite _).isClosed.preimage (G.lg_cont _))
theorem mem_cube_of_baseProjection_mem {K K' : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cube K B i) (h' : baseProjection i u ∈ K') :
    u ∈ cube K' B i := (mem_cube_iff _ _ _ _).2 ⟨h', ((mem_cube_iff _ _ _ _).1 h).2⟩
theorem baseProjection_mem_of_mem_cube {K : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cube K B i) : baseProjection i u ∈ K :=
  ((mem_cube_iff _ _ _ _).1 h).1
theorem mem_cube_of_mem_cubeBoundary {K : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cubeBoundary K B i) : u ∈ cube K B i :=
  ((mem_cubeBoundary_iff _ _ _ _).1 h).1
theorem mem_cubeBoundary_of_baseProjection_mem {K K' : Set (G.L 0)} {B : LogBox} {i u} (h : u ∈ cubeBoundary K B i) (h' : baseProjection i u ∈ K') :
    u ∈ cubeBoundary K' B i := (mem_cubeBoundary_iff _ _ _ _).2 ⟨mem_cube_of_baseProjection_mem (mem_cube_of_mem_cubeBoundary h) h', ((mem_cubeBoundary_iff _ _ _ _).1 h).2⟩

theorem log_eq_of_mem_levelClass {i} (φ : G.QFunction i) {w w'} (h : w' ∈ levelClass w) : φ.log w' = φ.log w := by
  simp only [QFunction.log, h φ.num, h φ.den]
theorem isCompact_sublevelSet {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (sublevelSet K φ a) :=
  h.inter_right (isClosed_le (continuous_log φ) continuous_const)
theorem isCompact_superlevelSet {i} {K : Set (G.L i)} (h : IsCompact K) (φ a) : IsCompact (superlevelSet K φ a) :=
  h.inter_right (isClosed_le continuous_const (continuous_log φ))
theorem isSaturated_sublevelSet {i} {K : Set (G.L i)} (h : IsSaturated K) (φ a) : IsSaturated (sublevelSet K φ a) :=
  ⟨isCompact_sublevelSet h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', (log_eq_of_mem_levelClass φ h').le.trans hw.2⟩⟩
theorem isSaturated_superlevelSet {i} {K : Set (G.L i)} (h : IsSaturated K) (φ a) : IsSaturated (superlevelSet K φ a) :=
  ⟨isCompact_superlevelSet h.1 φ a, fun w hw _ h' => ⟨h.2 w hw.1 h', hw.2.trans (log_eq_of_mem_levelClass φ h').ge⟩⟩
theorem isSaturated_levelClass {i} (w : G.L i) : IsSaturated (levelClass w) := by
  refine ⟨?_, fun w' h w'' h' J => (h' J).trans (h J)⟩
  have : levelClass w = ⋂ J, G.lg J ⁻¹' {G.lg J w} := by ext; simp [levelClass]
  rw [this]
  exact (isClosed_iInter fun J => isClosed_singleton.preimage (G.lg_cont J)).isCompact
theorem isSaturated_cube {K : Set (G.L 0)} (h : IsSaturated K) (B : LogBox) (i) : IsSaturated (cube K B i) := by
  refine ⟨isCompact_cube h.1 B i, fun u hu u' h' => (mem_cube_iff _ _ _ _).2 ⟨?_, fun l => ?_⟩⟩
  · exact h.2 _ (baseProjection_mem_of_mem_cube hu) fun J => by rw [← log_pullbackFromBase, ← log_pullbackFromBase]; exact h' _
  · rw [h']; exact ((mem_cube_iff _ _ _ _).1 hu).2 l
theorem hasWalls_of_subset {K K' : Set (G.L 0)} {k} (h : HasWalls K k) (h' : K' ⊆ K) : HasWalls K' k := by
  obtain ⟨φ, c, h1, h2⟩ := h
  exact ⟨φ, c, fun l w hw => h1 l w (h' hw), h2⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci
