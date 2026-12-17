import Desingularization.CubePatching.PointwiseModelSystem
import Desingularization.CubePatching.ClosedUnderOperations
namespace Desingularization.Patching.PointwiseModelSystem.BoxBoundary
open Set
variable {G : Desingularization.Patching.PointwiseModelSystem} {R S T : Finset Desingularization.Patching.Variable}

theorem mem_principalLocus_of_logAbs_eq {s : G.Mod S} {J J' : G.LogFunctionIndex S} (h : ∀ w, G.lg J w = G.lg J' w) {w} (hw : w ∈ G.PS s J) :
    w ∈ G.PS s J' :=
  G.ps_loc s (G.one S) (G.one S) J J' w (G.ps_sub s J hw) (G.ps_sub s J hw) (fun w' _ => h w') hw
theorem mem_principalLocus_mul_iff {s : G.Mod S} {a b : G.LogFunctionIndex S} {w} : w ∈ G.PS s (G.mul a b) ↔ w ∈ G.PS s a ∧ w ∈ G.PS s b := by
  rw [G.ps_mul]; rfl

section
variable {r s t : G.Mod S} {w : G.L S}
theorem equivLocus_symm (h : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus s t) : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus t s := ⟨h.2, h.1⟩
theorem mem_principalLocus_of_mem_equivLocus {J} (h : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus s t) (h' : w ∈ G.PS t J) : w ∈ G.PS s J := G.ps_trans s t J ⟨h.1, h'⟩
theorem equivLocus_trans (h : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus r s) (h' : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus s t) : w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus r t :=
  ⟨Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_mem_equivLocus h h'.1, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_mem_equivLocus (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_symm h') h.2⟩
end

theorem mem_principalLocus_pullback_of_mem_one (h : S ⊆ T) {s : G.Mod S} {u : G.L T} (hu : G.pr h u ∈ G.PS s (G.one S)) :
    u ∈ G.PS (G.up h s) (G.pull h (G.idl s)) := G.ps_up h s _ (G.ps_idl s hu)
theorem mem_equivLocus_up_trans (h : R ⊆ S) (h' : S ⊆ T) {s : G.Mod R} {u : G.L T} (hu : G.pr (h.trans h') u ∈ G.PS s (G.one R)) :
    u ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus (G.up (h.trans h') s) (G.up h' (G.up h s)) := by
  constructor
  · refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => ?_) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_pullback_of_mem_one _ hu)
    simp only [G.idl_up, G.lg_pull, G.pr_pr]
  · have h1 : G.pr h' u ∈ G.PS (G.up h s) (G.pull h (G.idl s)) := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_pullback_of_mem_one h (by rwa [G.pr_pr])
    refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => ?_) (G.ps_up h' _ _ h1)
    simp only [G.idl_up, G.lg_pull, G.pr_pr]
theorem mem_equivLocus_up_refl (h : S ⊆ S) {s : G.Mod S} {u : G.L S} (hu : u ∈ G.PS s (G.one S)) : u ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus (G.up h s) s := by
  constructor
  · refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => ?_) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_pullback_of_mem_one h (by rwa [G.pr_refl]))
    simp only [G.lg_pull, G.pr_refl]
  · refine Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => ?_) (G.ps_idl s hu)
    simp only [G.idl_up, G.lg_pull, G.pr_refl]

def QIdealDominates (J a : G.LogFunctionIndex S) : Prop :=
  ∀ (T : Finset Desingularization.Patching.Variable) (h : S ⊆ T) (s : G.Mod T), G.PS s (G.pull h J) ⊆ G.PS s (G.pull h a)
section
variable {J a b : G.LogFunctionIndex S}
theorem QIdealDominates.mem_principalLocus (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) {s : G.Mod S} {w} (hw : w ∈ G.PS s J) : w ∈ G.PS s a :=
  Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by rw [G.lg_pull, G.pr_refl])
    (h S Finset.Subset.rfl s (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by rw [G.lg_pull, G.pr_refl]) hw))
theorem QIdealDominates.trans (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates a b) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J b := fun T hT s => (h T hT s).trans (h' T hT s)
theorem qIdealDominates_of_logAbs_eq (h : ∀ w, G.lg J w = G.lg a w) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a :=
  fun _ _ _ _ hw => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, h]) hw
theorem qIdealDominates_one : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.one S) :=
  fun _ _ s _ hw => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.lg_one]) (G.ps_sub s _ hw)
theorem qIdealDominates_uniformizer : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.pi S) :=
  fun _ _ s _ hw => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.lg_pi]) (G.ps_pi s (G.ps_sub s _ hw))
theorem qIdealDominates_coordinate {v} (hv : v ∈ S) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.mu v hv) :=
  fun _ h s _ hw => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by rw [G.lg_pull, G.lg_mu h]) (G.ps_mu s v (h hv) (G.ps_sub s _ hw))
theorem QIdealDominates.mul (ha : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) (hb : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J b) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.mul a b) := fun T h s _ hw =>
  Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.lg_mul]) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_mul_iff.2 ⟨ha T h s hw, hb T h s hw⟩)
theorem QIdealDominates.sup (ha : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) (hb : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J b) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.sup a b) := fun T h s _ hw =>
  Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.lg_sup]) (G.ps_sup s _ _ ⟨ha T h s hw, hb T h s hw⟩)
theorem QIdealDominates.pow (ha : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) (q) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J (G.pow a q) := fun T h s _ hw =>
  Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (J := G.pow (G.pull h a) q) (fun w => by simp only [G.lg_pull, G.lg_pow])
    (by rw [G.ps_pow]; exact ha T h s hw)
theorem qIdealDominates_mul_left : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates (G.mul a b) a := fun _ h _ _ hw =>
  (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_mul_iff.1 (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (J' := G.mul (G.pull h a) (G.pull h b))
    (fun w => by simp only [G.lg_pull, G.lg_mul]) hw)).1
theorem qIdealDominates_mul_right : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates (G.mul a b) b := fun _ h _ _ hw =>
  (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_mul_iff.1 (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (J' := G.mul (G.pull h a) (G.pull h b))
    (fun w => by simp only [G.lg_pull, G.lg_mul]) hw)).2
theorem QIdealDominates.pullback (ha : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) (h : S ⊆ T) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates (G.pull h J) (G.pull h a) := fun T' h' s _ hw =>
  Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr])
    (ha T' (h.trans h') s (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) hw))
end

theorem exists_qIdealDominates_finset {ι : Type*} (ψ : ι → G.LogFunctionIndex S) (I : Finset ι) : ∃ Ψ : G.LogFunctionIndex S, ∀ l ∈ I, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates Ψ (ψ l) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨G.one S, by simp⟩
  | insert x I _ ih =>
    obtain ⟨Ψ, h⟩ := ih
    refine ⟨G.mul (ψ x) Ψ, fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    exacts [Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_mul_left, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_mul_right.trans (h l hl)]

def IsLogQFunction (J : G.LogFunctionIndex S) (f : G.L S → ℝ) : Prop :=
  ∃ a b : G.LogFunctionIndex S, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a ∧ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J b ∧ ∀ w, G.lg a w - G.lg b w = f w
namespace IsLogQFunction
variable {J J' : G.LogFunctionIndex S} {f g : G.L S → ℝ}
theorem continuous (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) : Continuous f := by
  obtain ⟨a, b, -, -, h⟩ := h
  rw [← funext h]; exact (G.lg_cont a).sub (G.lg_cont b)
theorem mono (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J' J) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J' f := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨a, b, h'.trans ha, h'.trans hb, h⟩
theorem congr (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : ∀ w, f w = g w) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J g := funext h' ▸ h
theorem logAbs {a} (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.QIdealDominates J a) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J (G.lg a) := ⟨a, G.one S, h, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_one, fun w => by simp [G.lg_one]⟩
theorem comp_proj (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (hT : S ⊆ T) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.pull hT J) fun z => f (G.pr hT z) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨_, _, ha.pullback hT, hb.pullback hT, fun w => by simp only [G.lg_pull, h]⟩
theorem add (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J g) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => f w + g w := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨a', b', ha', hb', h'⟩ := h'
  exact ⟨_, _, ha.mul ha', hb.mul hb', fun w => by simp only [G.lg_mul, ← h, ← h']; ring⟩
theorem neg (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => -f w := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  exact ⟨_, _, hb, ha, fun w => by simp only [← h]; ring⟩
theorem sub (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J g) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => f w - g w :=
  (h.add h'.neg).congr fun w => by ring
theorem const_mul (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (q : ℚ) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => q * f w := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  rcases lt_trichotomy q 0 with hq | hq | hq
  · exact ⟨_, _, hb.pow ⟨-q, neg_pos.2 hq⟩, ha.pow ⟨-q, neg_pos.2 hq⟩,
      fun w => by simp only [G.lg_pow, ← h]; push_cast; ring⟩
  · exact ⟨_, _, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_one, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_one, fun w => by simp [hq]⟩
  · exact ⟨_, _, ha.pow ⟨q, hq⟩, hb.pow ⟨q, hq⟩, fun w => by simp only [G.lg_pow, ← h]; ring⟩
theorem const (q : ℚ) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun _ => q :=
  ((Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.logAbs Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_uniformizer).const_mul (-q)).congr fun w => by simp [G.lg_pi]
theorem max (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J g) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => Max.max (f w) (g w) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨a', b', ha', hb', h'⟩ := h'
  refine ⟨_, _, (ha.mul hb').sup (ha'.mul hb), hb.mul hb', fun w => ?_⟩
  simp only [G.lg_mul, G.lg_sup, ← h, ← h', ← max_sub_sub_right]; congr 1 <;> ring
theorem min (h : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J f) (h' : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J g) : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => Min.min (f w) (g w) :=
  (h.neg.max h'.neg).neg.congr fun w => by simp [max_neg_neg]
theorem finset_inf {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {F : ι → G.L S → ℝ} (h : ∀ l, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J (F l)) :
    Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => I.inf' hI fun l => F l w := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a
  | cons a I ha hI ih => exact ((h a).min ih).congr fun w => by rw [Finset.inf'_cons hI]
theorem sum {ι : Type*} (I : Finset ι) {F : ι → G.L S → ℝ} (h : ∀ l, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J (F l)) :
    Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J fun w => ∑ l ∈ I, F l w := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction.const (J := J) 0
  | insert a I ha ih => exact ((h a).add ih).congr fun w => by rw [Finset.sum_insert ha]
end IsLogQFunction

theorem exists_model_principalLocus_of_single_variable (hS : G.SliceGluingProperty) (h : S ⊆ T) {v} (hv : v ∈ T) (hvS : v ∉ S) (hT : ∀ x ∈ T, x ∈ S ∨ x = v)
    {J : G.LogFunctionIndex S} {m} (hm : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one S) m ∨ Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J m) (Ξ : G.Mod T) (s₁ s₂ : G.Mod S) :
    ∃ r : G.Mod S, ∀ w, -Desingularization.Patching.logRadiusBound v < m w → m w < 0 →
      (∀ u, G.pr h u = w → G.lg (G.mu v hv) u = m w → u ∈ G.PS Ξ (G.pull h J)) →
      w ∈ G.PS r J ∧ ∀ s, (s = s₁ ∨ s = s₂) → w ∈ G.PS s (G.one S) →
        (∀ u, G.pr h u = w → G.lg (G.mu v hv) u = m w → u ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Ξ (G.up h s)) →
        (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one S) m ∨ w ∈ G.PS s J) → w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus r s := by
  by_cases h1 : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction (G.one S) m
  · obtain ⟨a, b, ha, hb, e⟩ := h1
    obtain ⟨r, hr⟩ := hS S T h v hv hvS hT a b J Ξ s₁ s₂
    refine ⟨r, fun w h1 h2 h3 => ?_⟩
    have := hr w (by rwa [e]) (by rwa [e]) fun u hu hl =>
      have := h3 u hu (by rwa [← e])
      ⟨(Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_one.trans ha) T h Ξ this, (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.qIdealDominates_one.trans hb) T h Ξ this, this⟩
    exact ⟨this.1, fun s hs hw hq _ => this.2 s hs (ha.mem_principalLocus hw) (hb.mem_principalLocus hw) fun u hu hl => hq u hu (by rwa [← e])⟩
  · obtain ⟨a, b, ha, hb, e⟩ := hm.resolve_left h1
    obtain ⟨r, hr⟩ := hS S T h v hv hvS hT a b J Ξ s₁ s₂
    refine ⟨r, fun w h1' h2 h3 => ?_⟩
    have := hr w (by rwa [e]) (by rwa [e]) fun u hu hl =>
      have := h3 u hu (by rwa [← e])
      ⟨ha T h Ξ this, hb T h Ξ this, this⟩
    exact ⟨this.1, fun s hs _ hq hw => this.2 s hs (ha.mem_principalLocus (hw.resolve_left h1)) (hb.mem_principalLocus (hw.resolve_left h1))
      fun u hu hl => hq u hu (by rwa [← e])⟩

def IsLiftWithRadii (h : S ⊆ T) (U : Finset Desingularization.Patching.Variable) (m : Desingularization.Patching.Variable → G.L S → ℝ) (w : G.L S) (z : G.L T) : Prop :=
  G.pr h z = w ∧ ∀ u ∈ U, ∀ hu : u ∈ T, G.lg (G.mu u hu) z = m u w

theorem exists_model_principalLocus_of_lifts (hS : G.SliceGluingProperty) {J : G.LogFunctionIndex S} (s : G.Mod S) (m : Desingularization.Patching.Variable → G.L S → ℝ) (U : Finset Desingularization.Patching.Variable) :
    ∀ (T : Finset Desingularization.Patching.Variable) (h : S ⊆ T), (∀ u ∈ U, u ∉ S) → U ⊆ T → (∀ x ∈ T, x ∈ S ∨ x ∈ U) →
    (∀ u ∈ U, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLogQFunction J (m u)) → ∀ Z₀ : G.Mod T, ∃ Z : G.Mod S, ∀ w, (∀ u ∈ U, -Desingularization.Patching.logRadiusBound u < m u w ∧ m u w < 0) →
      (∀ z, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h U m w z → z ∈ G.PS Z₀ (G.pull h J)) →
      w ∈ G.PS Z J ∧ (w ∈ G.PS s J → (∀ z, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h U m w z → z ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Z₀ (G.up h s)) → w ∈ Desingularization.Patching.PointwiseModelSystem.equivLocus Z s) := by
  induction U using Finset.induction_on with
  | empty =>
    intro T h _ _ hT _ Z₀
    obtain rfl : S = T := h.antisymm fun x hx => (hT x hx).resolve_right (by simp)
    refine ⟨Z₀, fun w _ h1 => ?_⟩
    have hl : Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h ∅ m w w := ⟨G.pr_refl h w, by simp⟩
    exact ⟨Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by rw [G.lg_pull, G.pr_refl]) (h1 w hl),
      fun hw h2 => Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_trans (h2 w hl) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_equivLocus_up_refl h (G.ps_sub _ _ hw))⟩
  | insert v U hvU ih =>
    intro T h hUS hUT hT hm Z₀
    have hv : v ∈ T := hUT (Finset.mem_insert_self _ _)
    have hvS : v ∉ S := hUS v (Finset.mem_insert_self _ _)
    have h1 : S ⊆ T.erase v := fun x hx => Finset.mem_erase.2 ⟨fun e => hvS (e ▸ hx), h hx⟩
    have h2 : T.erase v ⊆ T := Finset.erase_subset _ _
    obtain ⟨Z₁, hZ₁⟩ := Desingularization.Patching.PointwiseModelSystem.BoxBoundary.exists_model_principalLocus_of_single_variable hS h2 hv (Finset.notMem_erase _ _)
      (fun x hx => by by_cases e : x = v <;> simp [e, hx])
      (Or.inr ((hm v (Finset.mem_insert_self _ _)).comp_proj h1)) Z₀ (G.up h1 s) (G.up h1 s)
    obtain ⟨Z, hZ⟩ := ih (T.erase v) h1 (fun u hu => hUS u (Finset.mem_insert_of_mem hu))
      (fun u hu => Finset.mem_erase.2 ⟨fun e => hvU (e ▸ hu), hUT (Finset.mem_insert_of_mem hu)⟩)
      (fun x hx => by
        have := Finset.mem_erase.1 hx
        have h3 := hT x this.2
        rw [Finset.mem_insert] at h3; tauto)
      (fun u hu => hm u (Finset.mem_insert_of_mem hu)) Z₁
    refine ⟨Z, fun w hb hsee => ?_⟩
    have key : ∀ z', Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h1 U m w z' → ∀ u, G.pr h2 u = z' → G.lg (G.mu v hv) u = m v (G.pr h1 z') →
        Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h (insert v U) m w u := fun z' hz u hu hl => by
      refine ⟨by rw [← hz.1, ← hu, G.pr_pr], fun x hx hxT => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [hl, hz.1]
      · have hx' : x ∈ T.erase v := Finset.mem_erase.2 ⟨fun e => hvU (e ▸ hx), hxT⟩
        rw [← hz.2 x hx hx', ← hu, ← G.lg_mu h2]
    have hbv := hb v (Finset.mem_insert_self _ _)
    have one : ∀ z', Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h1 U m w z' → _ := fun z' hz =>
      hZ₁ z' (by rw [hz.1]; exact hbv.1) (by rw [hz.1]; exact hbv.2) fun u hu hl =>
        Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_principalLocus_of_logAbs_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) (hsee u (key z' hz u hu hl))
    have := hZ w (fun u hu => hb u (Finset.mem_insert_of_mem hu)) fun z' hz => (one z' hz).1
    refine ⟨this.1, fun hw heq => this.2 hw fun z' hz => ?_⟩
    have hz' : z' ∈ G.PS (G.up h1 s) (G.pull h1 J) := G.ps_up h1 s J (by rw [mem_preimage, hz.1]; exact hw)
    refine (one z' hz).2 _ (Or.inl rfl) (G.ps_sub _ _ hz') (fun u hu hl => ?_) (Or.inr hz')
    have hk := key z' hz u hu hl
    exact Desingularization.Patching.PointwiseModelSystem.BoxBoundary.equivLocus_trans (heq u hk) (Desingularization.Patching.PointwiseModelSystem.BoxBoundary.mem_equivLocus_up_trans h1 h2 (by rw [hk.1]; exact G.ps_sub _ _ hw))

theorem isOpen_setOf_forall_isLiftWithRadii_mem (h : S ⊆ T) (U : Finset Desingularization.Patching.Variable) (q : Desingularization.Patching.Variable → ℝ) {N : Set (G.L T)} (hN : IsOpen N) :
    IsOpen {w | ∀ z, Desingularization.Patching.PointwiseModelSystem.BoxBoundary.IsLiftWithRadii h U (fun u _ => q u) w z → z ∈ N} := by
  have hc : IsClosed ({z : G.L T | ∀ u ∈ U, ∀ hu : u ∈ T, G.lg (G.mu u hu) z = q u} ∩ Nᶜ) := by
    refine IsClosed.inter ?_ hN.isClosed_compl
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun hu =>
      isClosed_eq (G.lg_cont _) continuous_const
  have hp : Continuous (G.pr h) := G.pr_cont h
  have := (hc.isCompact.image hp).isClosed.isOpen_compl
  convert this using 1
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro H ⟨z, ⟨h1, h2⟩, h3⟩; exact h2 (H z ⟨h3, h1⟩)
  · intro H z hz; by_contra hn; exact H ⟨z, ⟨hz.2, hn⟩, hz.1⟩
end Desingularization.Patching.PointwiseModelSystem.BoxBoundary
