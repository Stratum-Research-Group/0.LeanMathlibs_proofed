import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.GermGluing
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}

theorem mem_seeingLocus_of_logAbs_eq {i} {s : G.Str i} {J J' : G.LogFunctionIndex i} (h : ∀ w, G.lg J w = G.lg J' w) {w}
    (hw : w ∈ G.See s J) : w ∈ G.See s J' :=
  G.see_loc s (G.one i) (G.one i) J J' (-1) 1 w (G.see_sub s J hw) (G.see_sub s J hw)
    (by simp) (by simp) (fun w' _ _ => h w') hw

theorem mem_seeingLocus_mul_iff {i} {s : G.Str i} {a b : G.LogFunctionIndex i} {w} :
    w ∈ G.See s (G.mul a b) ↔ w ∈ G.See s a ∧ w ∈ G.See s b := by rw [G.see_mul]; rfl

structure IsClosedUnderIdealOperations {i} (S : G.LogFunctionIndex i → Prop) : Prop where
  one : S (G.one i)
  pi : S (G.pi i)
  mul : ∀ {a b}, S a → S b → S (G.mul a b)
  sup : ∀ {a b}, S a → S b → S (G.sup a b)
  pow : ∀ {a} q, S a → S (G.pow a q)

namespace QFunction
variable {i : ℕ}
def ofIdeal (J : G.LogFunctionIndex i) : G.QFunction i := ⟨J, G.one i⟩
def one (G : ValuationSpaceTower) (i : ℕ) : G.QFunction i := ⟨G.one i, G.one i⟩
def mul (φ ψ : G.QFunction i) : G.QFunction i := ⟨G.mul φ.num ψ.num, G.mul φ.den ψ.den⟩
def inv (φ : G.QFunction i) : G.QFunction i := ⟨φ.den, φ.num⟩
noncomputable def ratPow (φ : G.QFunction i) (q : ℚ) : G.QFunction i :=
  if h : 0 < q then ⟨G.pow φ.num ⟨q, h⟩, G.pow φ.den ⟨q, h⟩⟩
  else if h' : q < 0 then ⟨G.pow φ.den ⟨-q, neg_pos.2 h'⟩, G.pow φ.num ⟨-q, neg_pos.2 h'⟩⟩ else one G i
noncomputable def invUniformizerPow (G : ValuationSpaceTower) (i : ℕ) (q : ℚ) : G.QFunction i := ratPow ⟨G.one i, G.pi i⟩ q
def max (φ ψ : G.QFunction i) : G.QFunction i :=
  ⟨G.sup (G.mul φ.num ψ.den) (G.mul ψ.num φ.den), G.mul φ.den ψ.den⟩
def min (φ ψ : G.QFunction i) : G.QFunction i := (max φ.inv ψ.inv).inv
noncomputable def median (a b : ℚ) (φ : G.QFunction i) : G.QFunction i := max (invUniformizerPow G i a) (min φ (invUniformizerPow G i b))
def pullback (φ : G.QFunction i) : G.QFunction (i+1) := ⟨G.pull φ.num, G.pull φ.den⟩
def pullbackToLevel (i : ℕ) (φ : G.QFunction 0) : G.QFunction i := ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.pullbackToLevel i φ.num, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.pullbackToLevel i φ.den⟩

theorem continuous_logAbs (φ : G.QFunction i) : Continuous φ.logAbs := (G.lg_cont φ.num).sub (G.lg_cont φ.den)
@[simp] theorem logAbs_ofIdeal (J : G.LogFunctionIndex i) (w) : (ofIdeal J).logAbs w = G.lg J w := by simp [logAbs, ofIdeal, G.lg_one]
@[simp] theorem logAbs_one (w) : (one G i).logAbs w = 0 := by simp [logAbs, one]
@[simp] theorem logAbs_mul (φ ψ : G.QFunction i) (w) : (φ.mul ψ).logAbs w = φ.logAbs w + ψ.logAbs w := by
  simp only [logAbs, mul, G.lg_mul]; ring
@[simp] theorem logAbs_inv (φ : G.QFunction i) (w) : φ.inv.logAbs w = -φ.logAbs w := by simp [logAbs, inv]
@[simp] theorem logAbs_ratPow (φ : G.QFunction i) (q : ℚ) (w) : (φ.ratPow q).logAbs w = q * φ.logAbs w := by
  unfold ratPow
  split_ifs with h h'
  · simp only [logAbs, G.lg_pow]; ring
  · simp only [logAbs, G.lg_pow]; push_cast; ring
  · have : q = 0 := le_antisymm (not_lt.1 h) (not_lt.1 h')
    simp [this]
@[simp] theorem logAbs_invUniformizerPow (q : ℚ) (w) : (invUniformizerPow G i q).logAbs w = q := by
  rw [invUniformizerPow, logAbs_ratPow]; simp [logAbs, G.lg_one, G.lg_pi]
@[simp] theorem logAbs_max (φ ψ : G.QFunction i) (w) : (φ.max ψ).logAbs w = Max.max (φ.logAbs w) (ψ.logAbs w) := by
  simp only [logAbs, max, G.lg_mul, G.lg_sup, ← max_sub_sub_right]; congr 1 <;> ring
@[simp] theorem logAbs_min (φ ψ : G.QFunction i) (w) : (φ.min ψ).logAbs w = Min.min (φ.logAbs w) (ψ.logAbs w) := by
  simp [min, max_neg_neg]
@[simp] theorem logAbs_median (a b : ℚ) (φ : G.QFunction i) (w) :
    (φ.median a b).logAbs w = Max.max (a:ℝ) (Min.min (φ.logAbs w) b) := by simp [median]
@[simp] theorem logAbs_pullback (φ : G.QFunction i) (w) : φ.pullback.logAbs w = φ.logAbs (G.pr i w) := by simp [logAbs, pullback, G.lg_pull]

def NumDenMem (S : G.LogFunctionIndex i → Prop) (φ : G.QFunction i) : Prop := S φ.num ∧ S φ.den
variable {S : G.LogFunctionIndex i → Prop} {φ ψ : G.QFunction i}
theorem NumDenMem.one (hS : IsClosedUnderIdealOperations S) : NumDenMem S (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.QFunction.one G i) := ⟨hS.one, hS.one⟩
theorem NumDenMem.mul (hS : IsClosedUnderIdealOperations S) (h : NumDenMem S φ) (h' : NumDenMem S ψ) : NumDenMem S (φ.mul ψ) := ⟨hS.mul h.1 h'.1, hS.mul h.2 h'.2⟩
theorem NumDenMem.inv (h : NumDenMem S φ) : NumDenMem S φ.inv := ⟨h.2, h.1⟩
theorem NumDenMem.ratPow (hS : IsClosedUnderIdealOperations S) (h : NumDenMem S φ) (q) : NumDenMem S (φ.ratPow q) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.QFunction.ratPow
  split_ifs
  exacts [⟨hS.pow _ h.1, hS.pow _ h.2⟩, ⟨hS.pow _ h.2, hS.pow _ h.1⟩, NumDenMem.one hS]
theorem NumDenMem.invUniformizerPow (hS : IsClosedUnderIdealOperations S) (q) : NumDenMem S (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.QFunction.invUniformizerPow G i q) := NumDenMem.ratPow hS ⟨hS.one, hS.pi⟩ q
theorem NumDenMem.max (hS : IsClosedUnderIdealOperations S) (h : NumDenMem S φ) (h' : NumDenMem S ψ) : NumDenMem S (φ.max ψ) :=
  ⟨hS.sup (hS.mul h.1 h'.2) (hS.mul h'.1 h.2), hS.mul h.2 h'.2⟩
theorem NumDenMem.min (hS : IsClosedUnderIdealOperations S) (h : NumDenMem S φ) (h' : NumDenMem S ψ) : NumDenMem S (φ.min ψ) := (NumDenMem.max hS h.inv h'.inv).inv
theorem NumDenMem.median (hS : IsClosedUnderIdealOperations S) (h : NumDenMem S φ) (a b) : NumDenMem S (φ.median a b) :=
  NumDenMem.max hS (NumDenMem.invUniformizerPow hS a) (NumDenMem.min hS h (NumDenMem.invUniformizerPow hS b))
end QFunction

section
variable {i : ℕ} {s : G.Str i} {φ ψ : G.QFunction i} {w : G.L i}
theorem mem_seeingLocusOfQFunction_ofIdeal {J} (h : w ∈ G.See s J) : w ∈ seeingLocusOfQFunction s (QFunction.ofIdeal J) := ⟨h, G.see_sub s _ h⟩
theorem mem_seeingLocusOfQFunction_one (h : w ∈ G.See s (G.one i)) : w ∈ seeingLocusOfQFunction s (QFunction.one G i) := ⟨h, h⟩
end

section
variable {i : ℕ} {r s t : G.Str i} {w : G.L i}
theorem equivalenceLocus.symm (h : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus t s := ⟨h.2, h.1⟩
theorem equivalenceLocus.mem_seeingLocus_of_mem {J} (h : w ∈ equivalenceLocus s t) (h' : w ∈ G.See t J) : w ∈ G.See s J := G.see_trans s t J ⟨h.1, h'⟩
theorem equivalenceLocus.trans (h : w ∈ equivalenceLocus r s) (h' : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus r t :=
  ⟨equivalenceLocus.mem_seeingLocus_of_mem h h'.1, equivalenceLocus.mem_seeingLocus_of_mem (equivalenceLocus.symm h') h.2⟩
theorem isOpen_equivalenceLocus (s t : G.Str i) : IsOpen (equivalenceLocus s t) := (G.see_open _ _).inter (G.see_open _ _)
theorem equivalenceLocus.lift {u} (h : G.pr i u ∈ equivalenceLocus s t) : u ∈ equivalenceLocus (G.up s) (G.up t) := by
  constructor <;> rw [G.idl_up]
  exacts [G.see_up _ _ h.1, G.see_up _ _ h.2]
end

theorem exists_pos_forall_le_mem_of_le_zero {X : Type*} [TopologicalSpace X] {A U : Set X} (hA : IsCompact A) (hU : IsOpen U)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ w ∈ A, f w ≤ 0 → w ∈ U) :
    ∃ d > 0, ∀ w ∈ A, f w ≤ d → w ∈ U := by
  rcases (A \ U).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun w hw _ => by_contra fun hn => (he ▸ (⟨hw, hn⟩ : w ∈ A \ U) : w ∈ (∅ : Set X))⟩
  · obtain ⟨w₀, hw₀, hmin⟩ := (hA.diff hU).exists_isMinOn hne hf.continuousOn
    have hp : 0 < f w₀ := not_le.1 fun hle => hw₀.2 (h _ hw₀.1 hle)
    refine ⟨f w₀ / 2, by linarith, fun w hw hle => by_contra fun hn => ?_⟩
    have : f w₀ ≤ f w := hmin (⟨hw, hn⟩ : w ∈ A \ U)
    linarith

section
variable {i : ℕ} {K K' : Set (G.L i)} {w w' : G.L i}
theorem mem_levelClass_self (w : G.L i) : w ∈ levelClass w := fun _ => rfl
theorem logAbs_eq_of_mem_levelClass (h : w' ∈ levelClass w) (φ : G.QFunction i) : φ.logAbs w' = φ.logAbs w := by simp only [QFunction.logAbs, h φ.num, h φ.den]
theorem proj_mem_levelClass {u u' : G.L (i+1)} (h : u' ∈ levelClass u) : G.pr i u' ∈ levelClass (G.pr i u) := fun J => by
  rw [← G.lg_pull, ← G.lg_pull]; exact h _
theorem isSaturatedCompact_empty : IsSaturatedCompact (∅ : Set (G.L i)) := ⟨isCompact_empty, fun _ h => h.elim⟩
theorem isSaturatedCompact_univ : IsSaturatedCompact (univ : Set (G.L i)) := ⟨isCompact_univ, fun _ _ => subset_univ _⟩
theorem IsSaturatedCompact.union (h : IsSaturatedCompact K) (h' : IsSaturatedCompact K') : IsSaturatedCompact (K ∪ K') :=
  ⟨h.1.union h'.1, fun w hw => hw.elim (fun a => (h.2 w a).trans subset_union_left)
    fun a => (h'.2 w a).trans subset_union_right⟩
theorem IsSaturatedCompact.inter (h : IsSaturatedCompact K) (h' : IsSaturatedCompact K') : IsSaturatedCompact (K ∩ K') :=
  ⟨h.1.inter h'.1, fun w hw => subset_inter (h.2 w hw.1) (h'.2 w hw.2)⟩
theorem isCompact_sep_logAbs_mem (h : IsCompact K) (φ : G.QFunction i) {Z : Set ℝ} (hZ : IsClosed Z) :
    IsCompact {w ∈ K | φ.logAbs w ∈ Z} := h.inter_right (hZ.preimage φ.continuous_logAbs)
theorem IsSaturatedCompact.sep_logAbs_mem (h : IsSaturatedCompact K) (φ : G.QFunction i) {Z : Set ℝ} (hZ : IsClosed Z) : IsSaturatedCompact {w ∈ K | φ.logAbs w ∈ Z} :=
  ⟨isCompact_sep_logAbs_mem h.1 φ hZ, fun w hw w' hw' => ⟨h.2 w hw.1 hw', by rw [logAbs_eq_of_mem_levelClass hw']; exact hw.2⟩⟩
theorem IsSaturatedCompact.sublevelSet (h : IsSaturatedCompact K) (φ : G.QFunction i) (a) : IsSaturatedCompact (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.sublevelSet K φ a) := h.sep_logAbs_mem φ (isClosed_Iic (a := a))
theorem IsSaturatedCompact.superlevelSet (h : IsSaturatedCompact K) (φ : G.QFunction i) (a) : IsSaturatedCompact (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.superlevelSet K φ a) := h.sep_logAbs_mem φ (isClosed_Ici (a := a))
theorem IsSaturatedCompact.sep_logAbs_eq (h : IsSaturatedCompact K) (φ : G.QFunction i) (a : ℝ) : IsSaturatedCompact {w ∈ K | φ.logAbs w = a} :=
  h.sep_logAbs_mem φ (isClosed_singleton (x := a))
theorem IsSaturatedCompact.preimage_proj (h : IsSaturatedCompact K) : IsSaturatedCompact (G.pr i ⁻¹' K) :=
  ⟨(h.1.isClosed.preimage (G.pr_cont i)).isCompact, fun _ hu _ hu' => h.2 _ hu (proj_mem_levelClass hu')⟩
end

theorem HasWalls.mono {K K' : Set (G.L 0)} {k} (h : HasWalls K k) (hK : K' ⊆ K) : HasWalls K' k := by
  obtain ⟨φ, c, h1, h2⟩ := h
  exact ⟨φ, c, fun l w hw => h1 l w (hK hw), h2⟩

theorem exists_linearIndependent_snoc_of_lt {n} {v : Fin n → ℝ} (hv : LinearIndependent ℚ v) {x y : ℝ} (hxy : x < y) :
    ∃ c, x < c ∧ c < y ∧ LinearIndependent ℚ (Fin.snoc v c : Fin (n+1) → ℝ) := by
  have hc : (Submodule.span ℚ (range v) : Set ℝ).Countable := by
    refine (countable_range fun a : Fin n → ℚ => ∑ l, a l • v l).mono fun z hz => ?_
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  obtain ⟨c, hc1, hc2⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hxy)
  exact ⟨c, hc2.1, hc2.2, linearIndependent_finSnoc.2 ⟨hv, hc1⟩⟩

theorem HasWalls.exists_slice_succ_of_lt {K : Set (G.L 0)} {k} (h : HasWalls K k) (ψ : G.QFunction 0) {x y : ℝ} (hxy : x < y) :
    ∃ c, x < c ∧ c < y ∧ HasWalls {w ∈ K | ψ.logAbs w = c} (k+1) := by
  obtain ⟨φ, c, h1, h2⟩ := h
  obtain ⟨e, he1, he2, he⟩ := exists_linearIndependent_snoc_of_lt h2 hxy
  refine ⟨e, he1, he2, Fin.snoc φ ψ, Fin.snoc c e, fun l w hw => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa using hw.2
    · simpa using h1 l w hw.1
  · rw [Fin.cons_snoc_eq_snoc_cons]; exact he

def projToBase : (i : ℕ) → G.L i → G.L 0
  | 0, w => w
  | i+1, w => projToBase i (G.pr i w)
theorem continuous_projToBase : ∀ i, Continuous (projToBase (G := G) i)
  | 0 => continuous_id
  | i+1 => (continuous_projToBase i).comp (G.pr_cont i)
theorem logAbs_pullbackToLevel : ∀ i (J : G.LogFunctionIndex 0) w, G.lg (pullbackToLevel i J) w = G.lg J (projToBase i w)
  | 0, _, _ => rfl
  | i+1, J, w => by rw [pullbackToLevel, G.lg_pull, logAbs_pullbackToLevel i]; rfl
@[simp] theorem QFunction.logAbs_pullbackToLevel (i) (φ : G.QFunction 0) (w) : (φ.pullbackToLevel i).logAbs w = φ.logAbs (projToBase i w) := by
  simp [QFunction.logAbs, QFunction.pullbackToLevel, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.logAbs_pullbackToLevel]

theorem mem_seeingLocus_pullbackToLevel_mul_iff {i} {s : G.Str i} {a b : G.LogFunctionIndex 0} {w} :
    w ∈ G.See s (pullbackToLevel i (G.mul a b)) ↔ w ∈ G.See s (pullbackToLevel i a) ∧ w ∈ G.See s (pullbackToLevel i b) := by
  rw [← mem_seeingLocus_mul_iff]
  constructor <;> exact mem_seeingLocus_of_logAbs_eq fun w => by simp [logAbs_pullbackToLevel, G.lg_mul]
theorem isClosedUnderIdealOperations_pullbackToLevel {i} {s : G.Str i} {w} (hw : w ∈ G.See s (G.one i)) :
    IsClosedUnderIdealOperations (fun J => w ∈ G.See s (pullbackToLevel i J)) where
  one := mem_seeingLocus_of_logAbs_eq (fun w => by simp [logAbs_pullbackToLevel, G.lg_one]) hw
  pi := mem_seeingLocus_of_logAbs_eq (fun w => by simp [logAbs_pullbackToLevel, G.lg_pi]) (G.see_pi s hw)
  mul ha hb := mem_seeingLocus_pullbackToLevel_mul_iff.2 ⟨ha, hb⟩
  sup ha hb := mem_seeingLocus_of_logAbs_eq (fun w => by simp [logAbs_pullbackToLevel, G.lg_sup]) (G.see_sup s _ _ ⟨ha, hb⟩)
  pow q ha := mem_seeingLocus_of_logAbs_eq (fun w => by simp [logAbs_pullbackToLevel, G.lg_pow]) ((G.see_pow s _ q).symm ▸ ha)

section
variable {K K' : Set (G.L 0)} {B : LogBox}
theorem mem_cube : ∀ {i} {w : G.L i}, w ∈ cube K B i ↔ projToBase i w ∈ K ∧ w ∈ cube univ B i
  | 0, w => by simp [cube, projToBase]
  | i+1, w => by
    simp only [cube, projToBase, mem_ofPred_eq]; rw [mem_cube (i := i)]; tauto
theorem cubeBoundary_subset_cube : ∀ {i}, cubeBoundary K B i ⊆ cube K B i
  | 0 => empty_subset _
  | _+1 => fun _ h => h.1
theorem mem_cubeBoundary : ∀ {i} {w : G.L i}, w ∈ cubeBoundary K B i ↔ projToBase i w ∈ K ∧ w ∈ cubeBoundary univ B i
  | 0, w => by simp [cubeBoundary]
  | i+1, w => by
    simp only [cubeBoundary, mem_ofPred_eq]; rw [mem_cubeBoundary (i := i), mem_cube]; simp only [projToBase]; tauto
theorem cube.projToBase_mem {i} {w : G.L i} (h : w ∈ cube K B i) : projToBase i w ∈ K := (mem_cube.1 h).1
theorem cubeBoundary.projToBase_mem {i} {w : G.L i} (h : w ∈ cubeBoundary K B i) : projToBase i w ∈ K := (mem_cubeBoundary.1 h).1
theorem cube.of_projToBase_mem {i} {w : G.L i} (h : w ∈ cube K B i) (h' : ValuationSpaceTower.projToBase i w ∈ K') : w ∈ cube K' B i :=
  mem_cube.2 ⟨h', (mem_cube.1 h).2⟩
theorem cubeBoundary.of_projToBase_mem {i} {w : G.L i} (h : w ∈ cubeBoundary K B i) (h' : ValuationSpaceTower.projToBase i w ∈ K') : w ∈ cubeBoundary K' B i :=
  mem_cubeBoundary.2 ⟨h', (mem_cubeBoundary.1 h).2⟩
theorem cube_mono (h : K ⊆ K') {i} : cube K B i ⊆ cube K' B i := fun _ hw => cube.of_projToBase_mem hw (h (cube.projToBase_mem hw))
theorem cubeBoundary_mono (h : K ⊆ K') {i} : cubeBoundary K B i ⊆ cubeBoundary K' B i := fun _ hw => cubeBoundary.of_projToBase_mem hw (h (cubeBoundary.projToBase_mem hw))
theorem cube_empty {i} : cube (∅ : Set (G.L 0)) B i = ∅ := eq_empty_of_forall_notMem fun _ h => cube.projToBase_mem h
theorem cubeBoundary_empty {i} : cubeBoundary (∅ : Set (G.L 0)) B i = ∅ := eq_empty_of_forall_notMem fun _ h => cubeBoundary.projToBase_mem h
theorem IsSaturatedCompact.cube (h : IsSaturatedCompact K) (B : LogBox) : ∀ i, IsSaturatedCompact (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.cube K B i)
  | 0 => h
  | i+1 => by
    have := (IsSaturatedCompact.cube h B i).preimage_proj.sep_logAbs_mem (QFunction.ofIdeal (G.mu i)) (isClosed_Icc (a := B.lo i) (b := B.hi i))
    convert this using 1
    ext w; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.cube]
theorem IsSaturatedCompact.cubeBoundary (h : IsSaturatedCompact K) (B : LogBox) : ∀ i, IsSaturatedCompact (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.cubeBoundary K B i)
  | 0 => isSaturatedCompact_empty
  | i+1 => by
    have := (h.cube B (i+1)).inter ((IsSaturatedCompact.cubeBoundary h B i).preimage_proj.union
      ((isSaturatedCompact_univ.sep_logAbs_eq (QFunction.ofIdeal (G.mu i)) (B.lo i)).union (isSaturatedCompact_univ.sep_logAbs_eq (QFunction.ofIdeal (G.mu i)) (B.hi i))))
    convert this using 1
    ext w; simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower.cubeBoundary, and_or_left]
theorem sublevelSet_cube (ψ : G.QFunction 0) (a i) : sublevelSet (cube K B i) (ψ.pullbackToLevel i) a = cube (sublevelSet K ψ a) B i := by
  ext w; rw [mem_cube (K := sublevelSet K ψ a)]; simp only [sublevelSet, mem_ofPred_eq, QFunction.logAbs_pullbackToLevel]; rw [mem_cube]; tauto
theorem superlevelSet_cube (ψ : G.QFunction 0) (a i) : superlevelSet (cube K B i) (ψ.pullbackToLevel i) a = cube (superlevelSet K ψ a) B i := by
  ext w; rw [mem_cube (K := superlevelSet K ψ a)]; simp only [superlevelSet, mem_ofPred_eq, QFunction.logAbs_pullbackToLevel]; rw [mem_cube]; tauto
end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.ValuationSpaceTower
