import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RelativeLowerCentralSeries
open Set
open scoped commutatorElement

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
universe u
variable {G : Type u} [Group G] {N W : Subgroup G} {z : G} {m : ℕ}

def upperCentralSeriesIn (W : Subgroup G) (r : ℕ) : Subgroup G := (Subgroup.upperCentralSeries W r).map W.subtype

lemma mem_upperCentralSeriesIn_iff (hz : z ∈ W) {r : ℕ} : z ∈ upperCentralSeriesIn W r ↔ (⟨z, hz⟩ : W) ∈ Subgroup.upperCentralSeries W r :=
  ⟨fun ⟨_, h, e⟩ => by obtain rfl := e; exact h, fun h => ⟨_, h, rfl⟩⟩

lemma commutator_mem {y : G} (hz : z ∈ W) (hy : y ∈ W) : ⁅z, y⁆ ∈ W :=
  mul_mem (mul_mem (mul_mem hz hy) (inv_mem hz)) (inv_mem hy)

lemma iteratedCommutator_eq_one_of_mem_upperCentralSeriesIn {r : ℕ} (h : z ∈ upperCentralSeriesIn W r) {l : List G} (hl : l.length = r) (hW : ∀ y ∈ l, y ∈ W) :
    iteratedCommutator z l = 1 := by
  induction l generalizing z r with
  | nil =>
    subst hl
    obtain ⟨z, h, rfl⟩ := h
    have : z = 1 := by simpa using h
    simp [iteratedCommutator, this]
  | cons y l ih =>
    subst hl
    obtain ⟨z, h, rfl⟩ := h
    have := Subgroup.mem_upperCentralSeries_succ_iff.1 h ⟨y, hW y (by simp)⟩
    exact ih (z := ⁅(z : G), y⁆) ⟨_, this, rfl⟩ rfl fun y hy => hW y (by simp [hy])

lemma mem_upperCentralSeriesIn_succ {Y : Set G} (hW : W = Subgroup.closure Y) (hz : z ∈ W) {r : ℕ}
    (h : ∀ y ∈ Y, ⁅z, y⁆ ∈ upperCentralSeriesIn W r) : z ∈ upperCentralSeriesIn W (r + 1) := by
  rw [mem_upperCentralSeriesIn_iff hz, Subgroup.mem_upperCentralSeries_succ_iff]
  rintro ⟨y, hy⟩
  have key : ∀ (y : G) (hy : y ∈ W), (⟨z, hz⟩ * ⟨y, hy⟩ * ⟨z, hz⟩⁻¹ * ⟨y, hy⟩⁻¹ : W) ∈
      Subgroup.upperCentralSeries W r ↔
      Commute (QuotientGroup.mk' (Subgroup.upperCentralSeries W r) ⟨z, hz⟩)
        (QuotientGroup.mk' _ ⟨y, hy⟩) := fun y hy => by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, commutatorElement_def]
  refine (key y hy).2 ?_
  subst hW
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    exact (key _ _).1 ((mem_upperCentralSeriesIn_iff (commutator_mem hz (Subgroup.subset_closure hy))).1 (h y hy))
  | one => exact Commute.one_right _
  | mul a b _ _ ha hb => exact ha.mul_right hb
  | inv a _ ha => exact ha.inv_right

def IteratedCommutatorCentralHom (N W : Subgroup G) (m : ℕ) : Prop :=
  ∀ l : List G, l.length = m → (∀ y ∈ l, y ∈ W) →
    (∀ x ∈ N, iteratedCommutator x l ∈ W ∧ ∀ w ∈ W, Commute (iteratedCommutator x l) w) ∧
    ∀ x ∈ N, ∀ x' ∈ N, iteratedCommutator (x * x') l = iteratedCommutator x l * iteratedCommutator x' l

lemma exists_iteratedCommutatorCentralHom {X Y : Set G} (hN : N = Subgroup.closure X) (hW : W = Subgroup.closure Y)
    (h1 : N ≤ W) (h2 : ∀ w ∈ W, ∀ x ∈ N, w * x * w⁻¹ ∈ N) (h3 : Group.IsNilpotent W)
    (h4 : N ≠ ⊥) : ∃ m, IteratedCommutatorCentralHom N W m ∧ ¬ N ≤ upperCentralSeriesIn W m := by
  obtain ⟨m, -, m2, m3, ⟨x, hx, l, l1, l2, l3⟩, m5⟩ := existsMultilinearCommutator G X Y N W hN hW h1 h2 h3 h4
  refine ⟨m, fun l hl hw => ⟨fun x hx => ⟨m3 ((m5 l hl hw).1 x hx), fun w hw' => ?_⟩,
    (m5 l hl hw).2⟩, fun h => l3 (iteratedCommutator_eq_one_of_mem_upperCentralSeriesIn (h (hN ▸ Subgroup.subset_closure hx)) l1
      fun y hy => hW ▸ Subgroup.subset_closure (l2 y hy))⟩
  rw [← commutatorElement_eq_one_iff_commute, ← Subgroup.mem_bot, ← m2]
  exact Subgroup.commutator_mem_commutator ((m5 l hl hw).1 x hx) hw'

lemma map_iteratedCommutator (e : G ≃* G) (x : G) (l : List G) : e (iteratedCommutator x l) = iteratedCommutator (e x) (l.map e) := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    have := ih ⁅x, y⁆
    rw [map_commutatorElement] at this
    exact this

lemma iteratedCommutator_concat (x : G) (l : List G) (y : G) : iteratedCommutator x (l ++ [y]) = ⁅iteratedCommutator x l, y⁆ := by
  simp [iteratedCommutator]

lemma IteratedCommutatorCentralHom.of_mulEquiv {N' W' : Subgroup G} (h : IteratedCommutatorCentralHom N W m) (e : G ≃* G) (h1 : ∀ x ∈ N', e x ∈ N)
    (h2 : ∀ x, x ∈ W' ↔ e x ∈ W) : IteratedCommutatorCentralHom N' W' m := by
  intro l hl hw
  obtain ⟨a, b⟩ := h (l.map e) (by simpa using hl) (by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact (h2 y').1 (hw y' hy'))
  refine ⟨fun x hx => ⟨(h2 _).2 (map_iteratedCommutator e x l ▸ (a _ (h1 x hx)).1), fun w hw' => ?_⟩,
    fun x hx x' hx' => e.injective ?_⟩
  · have := (a _ (h1 x hx)).2 _ ((h2 w).1 hw')
    rw [← map_iteratedCommutator] at this
    exact e.injective (by rw [map_mul, map_mul]; exact this)
  · rw [map_mul, map_iteratedCommutator, map_iteratedCommutator, map_iteratedCommutator, map_mul, b _ (h1 x hx) _ (h1 x' hx')]

lemma conj_mem_of_mem_closure {s : Set G} {H : Subgroup G} {P : G} (h : ∀ x ∈ s, P⁻¹ * x * P ∈ H)
    (hz : z ∈ Subgroup.closure s) : P⁻¹ * z * P ∈ H := by
  have : Subgroup.closure s ≤ H.comap (MulAut.conj P⁻¹).toMonoidHom :=
    (Subgroup.closure_le _).2 fun x hx => by simpa using h x hx
  simpa using this hz

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.WordGroup
