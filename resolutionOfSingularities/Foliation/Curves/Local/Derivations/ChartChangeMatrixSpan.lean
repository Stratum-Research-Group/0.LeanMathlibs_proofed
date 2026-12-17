import Foliation.Curves.Local.Derivations.BasisFieldExpansion

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K} {T : BlockTower Ω}

def MemChartRing (c : TowerChart F T) (s : T.stageField F T.numBlocks) : Prop := (s : Ω) ∈ c.stageRing T.numBlocks

section RL
variable {c : TowerChart F T}

theorem memChartRing_add {a b : T.stageField F T.numBlocks} (ha : MemChartRing c a) (hb : MemChartRing c b) : MemChartRing c (a + b) := by
  unfold MemChartRing at *; push_cast; exact add_mem ha hb

theorem memChartRing_mul {a b : T.stageField F T.numBlocks} (ha : MemChartRing c a) (hb : MemChartRing c b) : MemChartRing c (a * b) := by
  unfold MemChartRing at *; push_cast; exact mul_mem ha hb

theorem memChartRing_neg {a : T.stageField F T.numBlocks} (ha : MemChartRing c a) : MemChartRing c (-a) := by
  unfold MemChartRing at *; push_cast; exact neg_mem ha

theorem memChartRing_sub {a b : T.stageField F T.numBlocks} (ha : MemChartRing c a) (hb : MemChartRing c b) : MemChartRing c (a - b) := by
  unfold MemChartRing at *; push_cast; exact sub_mem ha hb

theorem memChartRing_zero : MemChartRing c 0 := by unfold MemChartRing; push_cast; exact zero_mem _

theorem memChartRing_one : MemChartRing c 1 := by unfold MemChartRing; push_cast; exact one_mem _

theorem memChartRing_algebraMap (q : k) : MemChartRing c (algebraMap k (T.stageField F T.numBlocks) q) := by
  unfold MemChartRing
  exact (c.stageRing T.numBlocks).algebraMap_mem q

theorem memChartRing_prod {ι : Type*} (s : Finset ι) (f : ι → T.stageField F T.numBlocks) (hf : ∀ i ∈ s, MemChartRing c (f i)) :
    MemChartRing c (∏ i ∈ s, f i) := by
  unfold MemChartRing at *
  rw [show ((∏ i ∈ s, f i : T.stageField F T.numBlocks) : Ω) = ∏ i ∈ s, (f i : Ω) from _root_.map_prod (T.stageField F T.numBlocks).val f s]
  exact prod_mem hf

theorem memChartRing_sum {ι : Type*} (s : Finset ι) (f : ι → T.stageField F T.numBlocks) (hf : ∀ i ∈ s, MemChartRing c (f i)) :
    MemChartRing c (∑ i ∈ s, f i) := by
  unfold MemChartRing at *
  rw [show ((∑ i ∈ s, f i : T.stageField F T.numBlocks) : Ω) = ∑ i ∈ s, (f i : Ω) from _root_.map_sum (T.stageField F T.numBlocks).val f s]
  exact sum_mem hf

theorem memChartRing_apply_of_mem_Lam {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) {s : T.stageField F T.numBlocks}
    (hs : MemChartRing c s) : MemChartRing c (θ s) := hθ.1 s hs

theorem smul_mem_Lam_of_memChartRing {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) {g : T.stageField F T.numBlocks}
    (hg : MemChartRing c g) : g • θ ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · rw [Derivation.smul_apply, smul_eq_mul]
    exact memChartRing_mul hg (hθ.1 s hs)
  · obtain ⟨r, hr, e⟩ := hθ.2 i s hs
    refine ⟨g * r, mul_mem hg hr, ?_⟩
    rw [Derivation.smul_apply, smul_eq_mul]
    push_cast
    rw [e]; ring

theorem add_mem_Lam {θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) (hθ' : θ' ∈ c.logDerivations) :
    θ + θ' ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · rw [Derivation.add_apply]; exact memChartRing_add (hθ.1 s hs) (hθ'.1 s hs)
  · obtain ⟨r, hr, e⟩ := hθ.2 i s hs
    obtain ⟨r', hr', e'⟩ := hθ'.2 i s hs
    refine ⟨r + r', add_mem hr hr', ?_⟩
    rw [Derivation.add_apply]; push_cast; rw [e, e']; ring

theorem zero_mem_Lam : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ c.logDerivations := by
  refine ⟨fun s _ => ?_, fun i s _ => ⟨0, zero_mem _, by simp⟩⟩
  simpa using (memChartRing_zero (c := c))

theorem neg_mem_Lam {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) : -θ ∈ c.logDerivations := by
  have := smul_mem_Lam_of_memChartRing hθ (memChartRing_neg (memChartRing_one (c := c)))
  simpa using this

theorem sub_mem_Lam {θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hθ : θ ∈ c.logDerivations) (hθ' : θ' ∈ c.logDerivations) :
    θ - θ' ∈ c.logDerivations := by
  rw [sub_eq_add_neg]; exact add_mem_Lam hθ (neg_mem_Lam hθ')

theorem sum_mem_Lam {ι : Type*} (s : Finset ι) (f : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hf : ∀ i ∈ s, f i ∈ c.logDerivations) : ∑ i ∈ s, f i ∈ c.logDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_Lam (c := c))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Lam (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RL

def laterBlockFieldSpan (c : TowerChart F T) (j : ℕ) : Set (Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :=
  {V | ∃ g : T.Index → T.stageField F T.numBlocks, (∀ p', MemChartRing c (g p')) ∧ (∀ p' : T.Index, p'.1.val < j → g p' = 0) ∧
    V = ∑ p', g p' • c.basisDerivation (.inr (.inr p'))}

section Sp
variable {c : TowerChart F T}

theorem add_mem_laterBlockFieldSpan {j : ℕ} {V W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ laterBlockFieldSpan c j)
    (hW : W ∈ laterBlockFieldSpan c j) : V + W ∈ laterBlockFieldSpan c j := by
  obtain ⟨g, hg, hg0, rfl⟩ := hV
  obtain ⟨g', hg', hg0', rfl⟩ := hW
  refine ⟨g + g', fun p => memChartRing_add (hg p) (hg' p), fun p hp => by simp [hg0 p hp, hg0' p hp], ?_⟩
  rw [← Finset.sum_add_distrib]
  simp [add_smul]

theorem smul_mem_laterBlockFieldSpan {j : ℕ} {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ laterBlockFieldSpan c j)
    {r : T.stageField F T.numBlocks} (hr : MemChartRing c r) : r • V ∈ laterBlockFieldSpan c j := by
  obtain ⟨g, hg, hg0, rfl⟩ := hV
  refine ⟨fun p => r * g p, fun p => memChartRing_mul hr (hg p), fun p hp => by simp [hg0 p hp], ?_⟩
  rw [Finset.smul_sum]
  simp [mul_smul]

theorem zero_mem_laterBlockFieldSpan {j : ℕ} : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ laterBlockFieldSpan c j :=
  ⟨0, fun _ => memChartRing_zero, fun _ _ => rfl, by simp⟩

theorem neg_mem_laterBlockFieldSpan {j : ℕ} {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ laterBlockFieldSpan c j) :
    -V ∈ laterBlockFieldSpan c j := by
  have := smul_mem_laterBlockFieldSpan hV (memChartRing_neg (memChartRing_one (c := c)))
  simpa using this

theorem sub_mem_laterBlockFieldSpan {j : ℕ} {V W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ laterBlockFieldSpan c j)
    (hW : W ∈ laterBlockFieldSpan c j) : V - W ∈ laterBlockFieldSpan c j := by
  rw [sub_eq_add_neg]; exact add_mem_laterBlockFieldSpan hV (neg_mem_laterBlockFieldSpan hW)

theorem sum_mem_laterBlockFieldSpan {j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hf : ∀ i ∈ s, f i ∈ laterBlockFieldSpan c j) : ∑ i ∈ s, f i ∈ laterBlockFieldSpan c j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_laterBlockFieldSpan (c := c) (j := j))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_laterBlockFieldSpan (hf i (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem mem_laterBlockFieldSpan_of_le {j j' : ℕ} (hjj : j ≤ j') {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    (hV : V ∈ laterBlockFieldSpan c j') : V ∈ laterBlockFieldSpan c j := by
  obtain ⟨g, hg, hg0, rfl⟩ := hV
  exact ⟨g, hg, fun p hp => hg0 p (by omega), rfl⟩

theorem basisDerivation_u_mem_laterBlockFieldSpan {j : ℕ} (p : T.Index) (hp : j ≤ p.1.val) : c.basisDerivation (.inr (.inr p)) ∈ laterBlockFieldSpan c j := by
  classical
  refine ⟨fun p' => if p' = p then 1 else 0, fun p' => ?_, fun p' hp' => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [memChartRing_one, memChartRing_zero]
  · dsimp only; rw [if_neg]; rintro rfl; omega
  · simp [ite_smul]

theorem mem_Lam_of_mem_laterBlockFieldSpan (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) {j : ℕ}
    {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ laterBlockFieldSpan c j) : V ∈ c.logDerivations := by
  obtain ⟨g, hg, -, rfl⟩ := hV
  exact sum_mem_Lam _ _ fun p _ => smul_mem_Lam_of_memChartRing ((h10 T hT c hc).2.1 _) (hg p)

end Sp

end Foliation.Curves.Local.Derivations
