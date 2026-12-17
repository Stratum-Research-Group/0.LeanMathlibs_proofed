import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ValuationSpaceTower
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}

theorem mem_seenLocus_of_log_eq {i} {s : G.Str i} {J J' : G.LogFunctionIndex i} (h : ∀ w, G.lg J w = G.lg J' w) {w}
    (hw : w ∈ G.See s J) : w ∈ G.See s J' :=
  G.see_loc s (G.one i) (G.one i) J J' (-1) 1 w (G.see_sub s J hw) (G.see_sub s J hw)
    (by simp) (by simp) (fun w' _ _ => h w') hw

theorem mem_seenLocus_mul_iff {i} {s : G.Str i} {a b : G.LogFunctionIndex i} {w} :
    w ∈ G.See s (G.mul a b) ↔ w ∈ G.See s a ∧ w ∈ G.See s b := by rw [G.see_mul]; rfl

structure ClosedIdealClass {i} (S : G.LogFunctionIndex i → Prop) : Prop where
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
noncomputable def const (G : ValuationSpaceTower) (i : ℕ) (q : ℚ) : G.QFunction i := ratPow ⟨G.one i, G.pi i⟩ q
def max (φ ψ : G.QFunction i) : G.QFunction i :=
  ⟨G.sup (G.mul φ.num ψ.den) (G.mul ψ.num φ.den), G.mul φ.den ψ.den⟩
def min (φ ψ : G.QFunction i) : G.QFunction i := (max φ.inv ψ.inv).inv
noncomputable def median (a b : ℚ) (φ : G.QFunction i) : G.QFunction i := max (const G i a) (min φ (const G i b))
def pullback (φ : G.QFunction i) : G.QFunction (i+1) := ⟨G.pull φ.num, G.pull φ.den⟩
def pullbackFromBase (i : ℕ) (φ : G.QFunction 0) : G.QFunction i := ⟨Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.pullbackFromBase i φ.num, Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.pullbackFromBase i φ.den⟩

theorem continuous_log (φ : G.QFunction i) : Continuous φ.log := (G.lg_cont φ.num).sub (G.lg_cont φ.den)
@[simp] theorem log_ofIdeal (J : G.LogFunctionIndex i) (w) : (ofIdeal J).log w = G.lg J w := by simp [log, ofIdeal, G.lg_one]
@[simp] theorem log_one (w) : (one G i).log w = 0 := by simp [log, one]
@[simp] theorem log_mul (φ ψ : G.QFunction i) (w) : (φ.mul ψ).log w = φ.log w + ψ.log w := by
  simp only [log, mul, G.lg_mul]; ring
@[simp] theorem log_inv (φ : G.QFunction i) (w) : φ.inv.log w = -φ.log w := by simp [log, inv]
@[simp] theorem log_ratPow (φ : G.QFunction i) (q : ℚ) (w) : (φ.ratPow q).log w = q * φ.log w := by
  unfold ratPow
  split_ifs with h h'
  · simp only [log, G.lg_pow]; ring
  · simp only [log, G.lg_pow]; push_cast; ring
  · have : q = 0 := le_antisymm (not_lt.1 h) (not_lt.1 h')
    simp [this]
@[simp] theorem log_const (q : ℚ) (w) : (const G i q).log w = q := by
  rw [const, log_ratPow]; simp [log, G.lg_one, G.lg_pi]
@[simp] theorem log_max (φ ψ : G.QFunction i) (w) : (φ.max ψ).log w = Max.max (φ.log w) (ψ.log w) := by
  simp only [log, max, G.lg_mul, G.lg_sup, ← max_sub_sub_right]; congr 1 <;> ring
@[simp] theorem log_min (φ ψ : G.QFunction i) (w) : (φ.min ψ).log w = Min.min (φ.log w) (ψ.log w) := by
  simp [min, max_neg_neg]
@[simp] theorem log_median (a b : ℚ) (φ : G.QFunction i) (w) :
    (φ.median a b).log w = Max.max (a:ℝ) (Min.min (φ.log w) b) := by simp [median]
@[simp] theorem log_pullback (φ : G.QFunction i) (w) : φ.pullback.log w = φ.log (G.pr i w) := by simp [log, pullback, G.lg_pull]

def IsInClass (S : G.LogFunctionIndex i → Prop) (φ : G.QFunction i) : Prop := S φ.num ∧ S φ.den
variable {S : G.LogFunctionIndex i → Prop} {φ ψ : G.QFunction i}
theorem IsInClass.one (hS : ClosedIdealClass S) : IsInClass S (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.QFunction.one G i) := ⟨hS.one, hS.one⟩
theorem IsInClass.mul (hS : ClosedIdealClass S) (h : IsInClass S φ) (h' : IsInClass S ψ) : IsInClass S (φ.mul ψ) := ⟨hS.mul h.1 h'.1, hS.mul h.2 h'.2⟩
theorem IsInClass.inv (h : IsInClass S φ) : IsInClass S φ.inv := ⟨h.2, h.1⟩
theorem IsInClass.ratPow (hS : ClosedIdealClass S) (h : IsInClass S φ) (q) : IsInClass S (φ.ratPow q) := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.QFunction.ratPow
  split_ifs
  exacts [⟨hS.pow _ h.1, hS.pow _ h.2⟩, ⟨hS.pow _ h.2, hS.pow _ h.1⟩, IsInClass.one hS]
theorem IsInClass.const (hS : ClosedIdealClass S) (q) : IsInClass S (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.QFunction.const G i q) := IsInClass.ratPow hS ⟨hS.one, hS.pi⟩ q
theorem IsInClass.max (hS : ClosedIdealClass S) (h : IsInClass S φ) (h' : IsInClass S ψ) : IsInClass S (φ.max ψ) :=
  ⟨hS.sup (hS.mul h.1 h'.2) (hS.mul h'.1 h.2), hS.mul h.2 h'.2⟩
theorem IsInClass.min (hS : ClosedIdealClass S) (h : IsInClass S φ) (h' : IsInClass S ψ) : IsInClass S (φ.min ψ) := (IsInClass.max hS h.inv h'.inv).inv
theorem IsInClass.median (hS : ClosedIdealClass S) (h : IsInClass S φ) (a b) : IsInClass S (φ.median a b) :=
  IsInClass.max hS (IsInClass.const hS a) (IsInClass.min hS h (IsInClass.const hS b))
end QFunction

section
variable {i : ℕ} {s : G.Str i} {w : G.L i}
theorem mem_qFunctionSeenLocus_ofIdeal {J} (h : w ∈ G.See s J) : w ∈ qFunctionSeenLocus s (QFunction.ofIdeal J) := ⟨h, G.see_sub s _ h⟩
theorem mem_qFunctionSeenLocus_one (h : w ∈ G.See s (G.one i)) : w ∈ qFunctionSeenLocus s (QFunction.one G i) := ⟨h, h⟩
end

section
variable {i : ℕ} {r s t : G.Str i} {w : G.L i}
theorem equivalenceLocus.symm (h : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus t s := ⟨h.2, h.1⟩
theorem equivalenceLocus.mem_seenLocus {J} (h : w ∈ equivalenceLocus s t) (h' : w ∈ G.See t J) : w ∈ G.See s J := G.see_trans s t J ⟨h.1, h'⟩
theorem equivalenceLocus.trans (h : w ∈ equivalenceLocus r s) (h' : w ∈ equivalenceLocus s t) : w ∈ equivalenceLocus r t :=
  ⟨equivalenceLocus.mem_seenLocus h h'.1, equivalenceLocus.mem_seenLocus (equivalenceLocus.symm h') h.2⟩
theorem isOpen_equivalenceLocus (s t : G.Str i) : IsOpen (equivalenceLocus s t) := (G.see_open _ _).inter (G.see_open _ _)
theorem equivalenceLocus.lift {u} (h : G.pr i u ∈ equivalenceLocus s t) : u ∈ equivalenceLocus (G.up s) (G.up t) := by
  constructor <;> rw [G.idl_up]
  exacts [G.see_up _ _ h.1, G.see_up _ _ h.2]
end

theorem exists_pos_le_imp_mem_of_isCompact {X : Type*} [TopologicalSpace X] {A U : Set X} (hA : IsCompact A) (hU : IsOpen U)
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
theorem log_eq_of_mem_levelClass (h : w' ∈ levelClass w) (φ : G.QFunction i) : φ.log w' = φ.log w := by simp only [QFunction.log, h φ.num, h φ.den]
theorem proj_mem_levelClass {u u' : G.L (i+1)} (h : u' ∈ levelClass u) : G.pr i u' ∈ levelClass (G.pr i u) := fun J => by
  rw [← G.lg_pull, ← G.lg_pull]; exact h _
theorem isSaturated_empty : IsSaturated (∅ : Set (G.L i)) := ⟨isCompact_empty, fun _ h => h.elim⟩
theorem isSaturated_univ : IsSaturated (univ : Set (G.L i)) := ⟨isCompact_univ, fun _ _ => subset_univ _⟩
theorem IsSaturated.union (h : IsSaturated K) (h' : IsSaturated K') : IsSaturated (K ∪ K') :=
  ⟨h.1.union h'.1, fun w hw => hw.elim (fun a => (h.2 w a).trans subset_union_left)
    fun a => (h'.2 w a).trans subset_union_right⟩
theorem IsSaturated.inter (h : IsSaturated K) (h' : IsSaturated K') : IsSaturated (K ∩ K') :=
  ⟨h.1.inter h'.1, fun w hw => subset_inter (h.2 w hw.1) (h'.2 w hw.2)⟩
theorem isCompact_sep_log_mem_of_isClosed (h : IsCompact K) (φ : G.QFunction i) {Z : Set ℝ} (hZ : IsClosed Z) :
    IsCompact {w ∈ K | φ.log w ∈ Z} := h.inter_right (hZ.preimage φ.continuous_log)
theorem IsSaturated.sep_log_mem_of_isClosed (h : IsSaturated K) (φ : G.QFunction i) {Z : Set ℝ} (hZ : IsClosed Z) : IsSaturated {w ∈ K | φ.log w ∈ Z} :=
  ⟨isCompact_sep_log_mem_of_isClosed h.1 φ hZ, fun w hw w' hw' => ⟨h.2 w hw.1 hw', by rw [log_eq_of_mem_levelClass hw']; exact hw.2⟩⟩
theorem IsSaturated.sublevelSet (h : IsSaturated K) (φ : G.QFunction i) (a) : IsSaturated (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.sublevelSet K φ a) := h.sep_log_mem_of_isClosed φ (isClosed_Iic (a := a))
theorem IsSaturated.superlevelSet (h : IsSaturated K) (φ : G.QFunction i) (a) : IsSaturated (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.superlevelSet K φ a) := h.sep_log_mem_of_isClosed φ (isClosed_Ici (a := a))
theorem IsSaturated.sep_log_eq (h : IsSaturated K) (φ : G.QFunction i) (a : ℝ) : IsSaturated {w ∈ K | φ.log w = a} :=
  h.sep_log_mem_of_isClosed φ (isClosed_singleton (x := a))
theorem IsSaturated.preimage_proj (h : IsSaturated K) : IsSaturated (G.pr i ⁻¹' K) :=
  ⟨(h.1.isClosed.preimage (G.pr_cont i)).isCompact, fun _ hu _ hu' => h.2 _ hu (proj_mem_levelClass hu')⟩
end

theorem HasWalls.mono {K K' : Set (G.L 0)} {k} (h : HasWalls K k) (hK : K' ⊆ K) : HasWalls K' k := by
  obtain ⟨φ, c, h1, h2⟩ := h
  exact ⟨φ, c, fun l w hw => h1 l w (hK hw), h2⟩

theorem exists_mem_Ioo_linearIndependent_snoc {n} {v : Fin n → ℝ} (hv : LinearIndependent ℚ v) {x y : ℝ} (hxy : x < y) :
    ∃ c, x < c ∧ c < y ∧ LinearIndependent ℚ (Fin.snoc v c : Fin (n+1) → ℝ) := by
  have hc : (Submodule.span ℚ (range v) : Set ℝ).Countable := by
    refine (countable_range fun a : Fin n → ℚ => ∑ l, a l • v l).mono fun z hz => ?_
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).1 hz
  obtain ⟨c, hc1, hc2⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hxy)
  exact ⟨c, hc2.1, hc2.2, linearIndependent_finSnoc.2 ⟨hv, hc1⟩⟩

theorem HasWalls.exists_mem_Ioo_levelSet_succ {K : Set (G.L 0)} {k} (h : HasWalls K k) (ψ : G.QFunction 0) {x y : ℝ} (hxy : x < y) :
    ∃ c, x < c ∧ c < y ∧ HasWalls {w ∈ K | ψ.log w = c} (k+1) := by
  obtain ⟨φ, c, h1, h2⟩ := h
  obtain ⟨e, he1, he2, he⟩ := exists_mem_Ioo_linearIndependent_snoc h2 hxy
  refine ⟨e, he1, he2, Fin.snoc φ ψ, Fin.snoc c e, fun l w hw => ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun l => ?_) l
    · simpa using hw.2
    · simpa using h1 l w hw.1
  · rw [Fin.cons_snoc_eq_snoc_cons]; exact he

def baseProjection : (i : ℕ) → G.L i → G.L 0
  | 0, w => w
  | i+1, w => baseProjection i (G.pr i w)
theorem continuous_baseProjection : ∀ i, Continuous (baseProjection (G := G) i)
  | 0 => continuous_id
  | i+1 => (continuous_baseProjection i).comp (G.pr_cont i)
theorem log_pullbackFromBase : ∀ i (J : G.LogFunctionIndex 0) w, G.lg (pullbackFromBase i J) w = G.lg J (baseProjection i w)
  | 0, _, _ => rfl
  | i+1, J, w => by rw [pullbackFromBase, G.lg_pull, log_pullbackFromBase i]; rfl
@[simp] theorem QFunction.log_pullbackFromBase (i) (φ : G.QFunction 0) (w) : (φ.pullbackFromBase i).log w = φ.log (baseProjection i w) := by
  simp [QFunction.log, QFunction.pullbackFromBase, Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.log_pullbackFromBase]

theorem mem_seenLocus_pullbackFromBase_mul_iff {i} {s : G.Str i} {a b : G.LogFunctionIndex 0} {w} :
    w ∈ G.See s (pullbackFromBase i (G.mul a b)) ↔ w ∈ G.See s (pullbackFromBase i a) ∧ w ∈ G.See s (pullbackFromBase i b) := by
  rw [← mem_seenLocus_mul_iff]
  constructor <;> exact mem_seenLocus_of_log_eq fun w => by simp [log_pullbackFromBase, G.lg_mul]
theorem closedIdealClass_mem_seenLocus_pullbackFromBase {i} {s : G.Str i} {w} (hw : w ∈ G.See s (G.one i)) :
    ClosedIdealClass (fun J => w ∈ G.See s (pullbackFromBase i J)) where
  one := mem_seenLocus_of_log_eq (fun w => by simp [log_pullbackFromBase, G.lg_one]) hw
  pi := mem_seenLocus_of_log_eq (fun w => by simp [log_pullbackFromBase, G.lg_pi]) (G.see_pi s hw)
  mul ha hb := mem_seenLocus_pullbackFromBase_mul_iff.2 ⟨ha, hb⟩
  sup ha hb := mem_seenLocus_of_log_eq (fun w => by simp [log_pullbackFromBase, G.lg_sup]) (G.see_sup s _ _ ⟨ha, hb⟩)
  pow q ha := mem_seenLocus_of_log_eq (fun w => by simp [log_pullbackFromBase, G.lg_pow]) ((G.see_pow s _ q).symm ▸ ha)

section
variable {K K' : Set (G.L 0)} {B : LogBox}
theorem mem_cube : ∀ {i} {w : G.L i}, w ∈ cube K B i ↔ baseProjection i w ∈ K ∧ w ∈ cube univ B i
  | 0, w => by simp [cube, baseProjection]
  | i+1, w => by
    simp only [cube, baseProjection, mem_ofPred_eq]; rw [mem_cube (i := i)]; tauto
theorem cubeBoundary_subset_cube : ∀ {i}, cubeBoundary K B i ⊆ cube K B i
  | 0 => empty_subset _
  | _+1 => fun _ h => h.1
theorem mem_cubeBoundary : ∀ {i} {w : G.L i}, w ∈ cubeBoundary K B i ↔ baseProjection i w ∈ K ∧ w ∈ cubeBoundary univ B i
  | 0, w => by simp [cubeBoundary]
  | i+1, w => by
    simp only [cubeBoundary, mem_ofPred_eq]; rw [mem_cubeBoundary (i := i), mem_cube]; simp only [baseProjection]; tauto
theorem cube.baseProjection_mem {i} {w : G.L i} (h : w ∈ cube K B i) : baseProjection i w ∈ K := (mem_cube.1 h).1
theorem cubeBoundary.baseProjection_mem {i} {w : G.L i} (h : w ∈ cubeBoundary K B i) : baseProjection i w ∈ K := (mem_cubeBoundary.1 h).1
theorem cube.of_baseProjection_mem {i} {w : G.L i} (h : w ∈ cube K B i) (h' : ValuationSpaceTower.baseProjection i w ∈ K') : w ∈ cube K' B i :=
  mem_cube.2 ⟨h', (mem_cube.1 h).2⟩
theorem cubeBoundary.of_baseProjection_mem {i} {w : G.L i} (h : w ∈ cubeBoundary K B i) (h' : ValuationSpaceTower.baseProjection i w ∈ K') : w ∈ cubeBoundary K' B i :=
  mem_cubeBoundary.2 ⟨h', (mem_cubeBoundary.1 h).2⟩
theorem cube_mono (h : K ⊆ K') {i} : cube K B i ⊆ cube K' B i := fun _ hw => cube.of_baseProjection_mem hw (h (cube.baseProjection_mem hw))
theorem cubeBoundary_mono (h : K ⊆ K') {i} : cubeBoundary K B i ⊆ cubeBoundary K' B i := fun _ hw => cubeBoundary.of_baseProjection_mem hw (h (cubeBoundary.baseProjection_mem hw))
theorem cube_empty {i} : cube (∅ : Set (G.L 0)) B i = ∅ := eq_empty_of_forall_notMem fun _ h => cube.baseProjection_mem h
theorem cubeBoundary_empty {i} : cubeBoundary (∅ : Set (G.L 0)) B i = ∅ := eq_empty_of_forall_notMem fun _ h => cubeBoundary.baseProjection_mem h
theorem IsSaturated.cube (h : IsSaturated K) (B : LogBox) : ∀ i, IsSaturated (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.cube K B i)
  | 0 => h
  | i+1 => by
    have := (IsSaturated.cube h B i).preimage_proj.sep_log_mem_of_isClosed (QFunction.ofIdeal (G.mu i)) (isClosed_Icc (a := B.lo i) (b := B.hi i))
    convert this using 1
    ext w; simp [Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.cube]
theorem IsSaturated.cubeBoundary (h : IsSaturated K) (B : LogBox) : ∀ i, IsSaturated (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.cubeBoundary K B i)
  | 0 => isSaturated_empty
  | i+1 => by
    have := (h.cube B (i+1)).inter ((IsSaturated.cubeBoundary h B i).preimage_proj.union
      ((isSaturated_univ.sep_log_eq (QFunction.ofIdeal (G.mu i)) (B.lo i)).union (isSaturated_univ.sep_log_eq (QFunction.ofIdeal (G.mu i)) (B.hi i))))
    convert this using 1
    ext w; simp [Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.cubeBoundary, and_or_left]
theorem sublevelSet_cube (ψ : G.QFunction 0) (a i) : sublevelSet (cube K B i) (ψ.pullbackFromBase i) a = cube (sublevelSet K ψ a) B i := by
  ext w; rw [mem_cube (K := sublevelSet K ψ a)]; simp only [sublevelSet, mem_ofPred_eq, QFunction.log_pullbackFromBase]; rw [mem_cube]; tauto
theorem superlevelSet_cube (ψ : G.QFunction 0) (a i) : superlevelSet (cube K B i) (ψ.pullbackFromBase i) a = cube (superlevelSet K ψ a) B i := by
  ext w; rw [mem_cube (K := superlevelSet K ψ a)]; simp only [superlevelSet, mem_ofPred_eq, QFunction.log_pullbackFromBase]; rw [mem_cube]; tauto
end
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
