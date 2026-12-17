import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.FirstChartGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.InitialGenerators
import Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.ParentIndices
import Desingularization.FunctorialResolution.LaurentCharts.ChainSettings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.ChainAssembly
universe u

section

section

variable {A : Type u} [CommRing A]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.chainCount_congr {α : Type*} {g g' : ℕ → ℕ → List α} : ∀ t, (∀ t' < t, g t' = g' t') → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount g t = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount g' t
  | 0, _ => rfl
  | t + 1, h => by
    show (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount g t) fun i => (g t i).length).length =
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.indexPairs (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount g' t) fun i => (g' t i).length).length
    rw [chainCount_congr t (fun t' ht' => h t' (Nat.lt_succ_of_lt ht')), h t (Nat.lt_succ_self t)]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.parent_congr {α : Type*} {g g' : ℕ → ℕ → List α} (t : ℕ) (h : ∀ t' ≤ t, g t' = g' t') :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent g t = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent g' t := by
  funext i
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.chainCount_congr t (fun t' ht' => h t' ht'.le), h t le_rfl]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ (gens : ℕ → ℕ → List (FractionRing A)) (par : ℕ → ℕ → ℕ × ℕ) (t i : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par (t + 1) i =
      _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens par t (par t i).1 : Set (FractionRing A)) {g | g ∈ gens t (par t i).1}
        ((gens t (par t i).1).getD (par t i).2 1) := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart (g0 : List (FractionRing A)) (g1 : ℕ → List (FractionRing A)) (i₁ l₁ : ℕ) :
    Subalgebra A (FractionRing A) :=
  _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra ((⊥ : Subalgebra A (FractionRing A)) : Set (FractionRing A)) {g | g ∈ g0} (g0.getD i₁ 1) :
    Set (FractionRing A)) {g | g ∈ g1 i₁} ((g1 i₁).getD l₁ 1)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_two_eq (gens : ℕ → ℕ → List (FractionRing A)) {i : ℕ} (hi : i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 2) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 2 i = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart (gens 0 0) (gens 1) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 1 i).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 1 i).2 := by
  have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens (t := 1) hi
  have hm1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 1 = (gens 0 0).length := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount_one gens
  have h0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 0 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 1 i).1 = (0, (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 1 i).1) := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_zero gens (hm1 ▸ h1.1)
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ, h0]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.exists_chain_generators_of_levels {β δ : Type*} [Nonempty β] [Nonempty δ] (g0 : List (FractionRing A)) (g1 : ℕ → List (FractionRing A))
    (loc2 loc3 loc4 : Subalgebra A (FractionRing A) → List (FractionRing A) → Prop)
    (Yp : Subalgebra A (FractionRing A) → β → Prop) (Cons : Subalgebra A (FractionRing A) → δ → Prop)
    (h2 : ∀ i₁ < g0.length, ∀ l₁ < (g1 i₁).length, ∃ L, loc2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 i₁ l₁) L ∧
      ∀ idx < L.length, ∃ y, Yp (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 i₁ l₁ : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1)) y)
    (h3 : ∀ C3 y, Yp C3 y → ∃ L, loc3 C3 L ∧
      ∀ idx < L.length, ∃ H, loc4 (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1)) H ∧
        ∀ q < H.length, ∃ d, Cons (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1) :
          Set (FractionRing A)) {g | g ∈ H} (H.getD q 1)) d) :
    ∃ (gens : ℕ → ℕ → List (FractionRing A)) (dat : ℕ → δ), gens 0 0 = g0 ∧ (∀ i, gens 1 i = g1 i) ∧
      (∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 2, loc2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 2 i) (gens 2 i)) ∧
      (∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 3, loc3 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 3 i) (gens 3 i)) ∧
      (∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 4, loc4 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i) (gens 4 i)) ∧
      ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 5, Cons (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 5 i) (dat i) := by
  classical
  have h2' : ∀ i₁ l₁, ∃ L, i₁ < g0.length → l₁ < (g1 i₁).length → (loc2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 i₁ l₁) L ∧
      ∀ idx < L.length, ∃ y, Yp (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 i₁ l₁ : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1)) y) := by
    intro i₁ l₁
    by_cases h : i₁ < g0.length ∧ l₁ < (g1 i₁).length
    · obtain ⟨L, hL⟩ := h2 i₁ h.1 l₁ h.2
      exact ⟨L, fun _ _ => hL⟩
    · exact ⟨[], fun a b => absurd ⟨a, b⟩ h⟩
  choose L2 hL2 using h2'
  have hy' : ∀ i₁ l₁ idx, ∃ y, i₁ < g0.length → l₁ < (g1 i₁).length → idx < (L2 i₁ l₁).length →
      Yp (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 i₁ l₁ : Set (FractionRing A)) {g | g ∈ L2 i₁ l₁} ((L2 i₁ l₁).getD idx 1)) y := by
    intro i₁ l₁ idx
    by_cases h : i₁ < g0.length ∧ l₁ < (g1 i₁).length ∧ idx < (L2 i₁ l₁).length
    · obtain ⟨y, hy⟩ := (hL2 i₁ l₁ h.1 h.2.1).2 idx h.2.2
      exact ⟨y, fun _ _ _ => hy⟩
    · exact ⟨Classical.arbitrary β, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose Y hY using hy'
  have h3' : ∀ C3 y, ∃ L, Yp C3 y → (loc3 C3 L ∧
      ∀ idx < L.length, ∃ H, loc4 (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1)) H ∧
        ∀ q < H.length, ∃ d, Cons (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L} (L.getD idx 1) :
          Set (FractionRing A)) {g | g ∈ H} (H.getD q 1)) d) := by
    intro C3 y
    by_cases h : Yp C3 y
    · obtain ⟨L, hL⟩ := h3 C3 y h
      exact ⟨L, fun _ => hL⟩
    · exact ⟨[], fun a => absurd a h⟩
  choose L3 hL3 using h3'
  have hH' : ∀ C3 y idx, ∃ H, Yp C3 y → idx < (L3 C3 y).length →
      (loc4 (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L3 C3 y} ((L3 C3 y).getD idx 1)) H ∧
        ∀ q < H.length, ∃ d, Cons (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L3 C3 y}
          ((L3 C3 y).getD idx 1) : Set (FractionRing A)) {g | g ∈ H} (H.getD q 1)) d) := by
    intro C3 y idx
    by_cases h : Yp C3 y ∧ idx < (L3 C3 y).length
    · obtain ⟨H, hH⟩ := (hL3 C3 y h.1).2 idx h.2
      exact ⟨H, fun _ _ => hH⟩
    · exact ⟨[], fun a b => absurd ⟨a, b⟩ h⟩
  choose Hf hHf using hH'
  have hd' : ∀ C3 y idx q, ∃ d, Yp C3 y → idx < (L3 C3 y).length → q < (Hf C3 y idx).length →
      Cons (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing A)) {g | g ∈ L3 C3 y} ((L3 C3 y).getD idx 1) :
        Set (FractionRing A)) {g | g ∈ Hf C3 y idx} ((Hf C3 y idx).getD q 1)) d := by
    intro C3 y idx q
    by_cases h : Yp C3 y ∧ idx < (L3 C3 y).length ∧ q < (Hf C3 y idx).length
    · obtain ⟨d, hd⟩ := (hHf C3 y idx h.1 h.2.1).2 q h.2.2
      exact ⟨d, fun _ _ _ => hd⟩
    · exact ⟨Classical.arbitrary δ, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose Df hDf using hd'
  let G1 : ℕ → ℕ → List (FractionRing A) := fun t i => if t = 0 then g0 else g1 i
  let p1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G1 1
  let G2 : ℕ → ℕ → List (FractionRing A) := fun t i =>
    if t = 0 then g0 else if t = 1 then g1 i else L2 (p1 i).1 (p1 i).2
  let C3of : ℕ → Subalgebra A (FractionRing A) × β := fun i =>
    ((_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).2 : Set (FractionRing A))
      {g | g ∈ L2 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).2}
      ((L2 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).2).getD (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).2 1)),
      Y (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).2)
  let G3 : ℕ → ℕ → List (FractionRing A) := fun t i =>
    if t = 0 then g0 else if t = 1 then g1 i else if t = 2 then L2 (p1 i).1 (p1 i).2 else L3 (C3of i).1 (C3of i).2
  let gens : ℕ → ℕ → List (FractionRing A) := fun t i =>
    if t = 0 then g0 else if t = 1 then g1 i else if t = 2 then L2 (p1 i).1 (p1 i).2
    else if t = 3 then L3 (C3of i).1 (C3of i).2
    else Hf (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).2
  let dat : ℕ → δ := fun i => Df (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 4 i).1).1).1 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 4 i).1).1).2
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 4 i).1).2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 4 i).2
  have hg0 : gens 0 0 = g0 := rfl
  have hG1 : ∀ t ≤ 1, gens t = G1 t := by
    intro t ht
    interval_cases t <;> rfl
  have hG2 : ∀ t ≤ 2, gens t = G2 t := by
    intro t ht
    interval_cases t <;> rfl
  have hG3 : ∀ t ≤ 3, gens t = G3 t := by
    intro t ht
    interval_cases t <;> rfl
  have hp1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 1 = p1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.parent_congr 1 hG1
  have hp2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 2 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.parent_congr 2 hG2
  have hp3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens 3 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.parent_congr 3 hG3
  have hgens2 : ∀ i, gens 2 i = L2 (p1 i).1 (p1 i).2 := fun i => rfl
  have hc2 : ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 2 i = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart g0 g1 (p1 i).1 (p1 i).2 ∧
      (p1 i).1 < g0.length ∧ (p1 i).2 < (g1 (p1 i).1).length := by
    intro i hi
    have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens (t := 1) hi
    have hm1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 1 = (gens 0 0).length := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount_one gens
    rw [hp1, hm1, hg0] at h1
    refine ⟨?_, h1.1, h1.2⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_two_eq gens hi, hp1]
    rfl
  have hc3 : ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 3, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 3 i = (C3of i).1 ∧ Yp (C3of i).1 (C3of i).2 := by
    intro i hi
    have h2l := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens (t := 2) hi
    rw [hp2] at h2l
    have hc := hc2 _ h2l.1
    have hlen : (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).2 < (L2 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).1 (p1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G2 2 i).1).2).length := h2l.2
    refine ⟨?_, hY _ _ _ hc.2.1 hc.2.2 hlen⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ, hp2, hc.1]
    rfl
  have hc4 : ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 4, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain A gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i =
      _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra ((C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1 : Set (FractionRing A)) {g | g ∈ L3 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1
        (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).2} ((L3 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).2).getD (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).2 1) ∧
      Yp (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).2 ∧
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).2 < (L3 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).1 (C3of (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent G3 3 i).1).2).length := by
    intro i hi
    have h3l := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens (t := 3) hi
    rw [hp3] at h3l
    have hc := hc3 _ h3l.1
    refine ⟨?_, hc.2, h3l.2⟩
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ, hp3, hc.1]
    rfl
  refine ⟨gens, dat, hg0, fun i => rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hc := hc2 i hi
    rw [hc.1, hgens2]
    exact (hL2 _ _ hc.2.1 hc.2.2).1
  · intro i hi
    have hc := hc3 i hi
    rw [hc.1]
    exact (hL3 _ _ hc.2).1
  · intro i hi
    have hc := hc4 i hi
    rw [hc.1]
    exact (hHf _ _ _ hc.2.1 hc.2.2).1
  · intro i hi
    have h4l := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens (t := 4) hi
    have hc := hc4 _ h4l.1
    rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.iteratedChart_succ, hc.1]
    exact hDf _ _ _ _ hc.2.1 hc.2.2 h4l.2

end

open AlgebraicGeometry AddMonoidAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.exists_uniform_exponent {A : Type u} [CommRing A] {K : Type u} [CommRing K] [Algebra A K] (Sj : Ideal A) (m : ℕ)
    (P : ℕ → ℕ → Prop) (hP : ∀ i < m, ∃ e, P i e) (hmono : ∀ i e e', e ≤ e' → P i e → P i e') :
    ∃ E, ∀ i < m, P i E := by
  classical
  have h' : ∀ i, ∃ e, i < m → P i e := by
    intro i
    by_cases h : i < m
    · obtain ⟨e, he⟩ := hP i h
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ef hef using h'
  refine ⟨∑ i ∈ Finset.range m, ef i, fun i hi => hmono i _ _ ?_ (hef i hi)⟩
  exact Finset.single_le_sum (f := ef) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.span_eq_span_one_of_one_mem {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] (B : Subalgebra R K) (S : Set K)
    (hS : ∀ s ∈ S, s ∈ B) (h1 : (1 : K) ∈ Submodule.span B S) : Submodule.span B S = Submodule.span B {(1 : K)} := by
  refine le_antisymm (Submodule.span_le.2 fun s hs => ?_) (Submodule.span_le.2 fun x hx => ?_)
  · have h := Submodule.smul_mem (Submodule.span B {(1 : K)}) (⟨s, hS s hs⟩ : B) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
  · rw [Set.mem_singleton_iff.1 hx]
    exact h1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.one_mem_span_image_of_one_mem_span {R R' : Type*} [CommRing R] [CommRing R'] {K K' : Type*} [Field K] [Field K'] [Algebra R K]
    [Algebra R' K'] (X : Subalgebra R K) (B' : Subalgebra R' K') (φ : K →+* K') (hXB : ∀ x ∈ X, φ x ∈ B') (S : Set K)
    (h1 : (1 : K) ∈ Submodule.span X S) : (1 : K') ∈ Submodule.span B' (φ '' S) := by
  have key : ∀ x ∈ Submodule.span X S, φ x ∈ Submodule.span B' (φ '' S) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have h := Submodule.smul_mem _ (⟨φ c, hXB c c.2⟩ : B') hx
      rw [Subalgebra.smul_def, smul_eq_mul] at h ⊢
      rwa [map_mul]
  have h := key 1 h1
  rwa [map_one] at h

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.chainConstruction_of_steps (hCov : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondChartsCoveredByAdmissible.{u}) (hGlue : _root_.Desingularization.FunctorialResolution.LaurentCharts.GluedSecondGeneratorsExist.{u}) (hS2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SecondStepChartsExist.{u}) (hS3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ThirdStepChartsExist.{u})
    (hOv : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedListsSpanOverlap.{u}) (hCa : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartsAreCanonical.{u}) (hPP : _root_.Desingularization.FunctorialResolution.LaurentCharts.PinnedChartDataArePaired.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChainConstructionExists.{u} := by
  intro k _ _ p _ _ s j R W w G
  letI := G.isDomain
  intro C La Ls Lb Le N e hS
  have hCtx : _root_.Desingularization.FunctorialResolution.LaurentCharts.HasChainSetting R W G C := ⟨La, Ls, Lb, Le, N, e, hS⟩
  let Sj : Ideal Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W
  let loc2 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) → List (FractionRing Γ(W.variety.X, ⊤)) → Prop :=
    fun X L => L ≠ [] ∧ (∀ g ∈ L, g ∈ X ∧ g ≠ 0) ∧
      (∃ e' : ℕ, ∀ a ∈ Sj ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈ Submodule.span X {g | g ∈ L}) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedSecondChartList R W G C X L
  let loc3 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) → List (FractionRing Γ(W.variety.X, ⊤)) → Prop :=
    fun X L => L ≠ [] ∧ (∀ g ∈ L, g ∈ X ∧ g ≠ 0) ∧
      (∃ e' : ℕ, ∀ a ∈ Sj ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈ Submodule.span X {g | g ∈ L}) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedThirdChartList R W G C X L
  let β := Subalgebra k (FractionRing Γ(W.variety.X, ⊤)) × (Fin G.rank → FractionRing Γ(W.variety.X, ⊤)) ×
    Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) G.rank) × FractionRing Γ(W.variety.X, ⊤) × (Fin G.rank → ℤ)
  let Yp : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) → β → Prop :=
    fun C3 y => _root_.Desingularization.FunctorialResolution.LaurentCharts.IsThirdChartDatum R W G C C3 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2
  let Cons : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank → Prop :=
    fun Cn d => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsConstructedChart R W G C Cn d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsPinnedChartDatum R W G C d
  haveI : Nonempty β := ⟨(⊥, 0, ∅, 0, 0)⟩
  haveI : Nonempty (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartDatum (FractionRing Γ(W.variety.X, ⊤)) k G.rank) := ⟨⟨⊥, 0, ∅, 0, 0, ∅, 0, 0, 0, 0, 0, 0, 0⟩⟩
  let loc4 : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) → List (FractionRing Γ(W.variety.X, ⊤)) → Prop :=
    fun X H => H ≠ [] ∧ (∀ h ∈ H, h ∈ X ∧ h ≠ 0) ∧ (1 : FractionRing Γ(W.variety.X, ⊤)) ∈ Submodule.span X {h | h ∈ H}
  have h2 : ∀ i₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length, ∀ l₁ < (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i₁).length, ∃ L,
      loc2 (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N) i₁ l₁) L ∧ ∀ idx < L.length, ∃ y : β,
        Yp (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.twoStepChart (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N) i₁ l₁ : Set (FractionRing Γ(W.variety.X, ⊤)))
          {g | g ∈ L} (L.getD idx 1)) y := by
    intro i₁ hi₁ l₁ hl₁
    have hc := hCov k p s j R W w G C La Ls Lb Le N e hS i₁ hi₁ l₁ hl₁
    refine hc.elim fun n hc => hc.elim fun f hc => hc.elim fun b hc => hc.elim fun O hc => hc.elim fun l hc => ?_
    have hG : ∀ q, ∃ Gn, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsGluedSecondGeneratorSet R W G C (O q) (l q) Gn := fun q => hGlue k p s j R W w G C hCtx (O q) (l q) (hc.2.2.2 q)
    choose Gn hGn using hG
    have h := hS2 k p s j R W w G C La Ls Lb Le N e hS i₁ hi₁ l₁ hl₁ n f b O l Gn hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hGn
    refine h.elim fun L hL => ⟨L, ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1⟩, fun idx hidx => ?_⟩
    have hy := hL.2.2.2.2 idx hidx
    exact hy.elim fun O' hy => hy.elim fun l' hy => hy.elim fun Gn' hy => hy.elim fun cn hy => hy.elim fun nn hy =>
      ⟨(O', l', Gn', cn, nn), hy⟩
  have h3 : ∀ C3 (y : β), Yp C3 y → ∃ L, loc3 C3 L ∧ ∀ idx < L.length, ∃ H,
      loc4 (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1)) H ∧ ∀ q < H.length, ∃ d,
        Cons (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C3 : Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ L} (L.getD idx 1) :
          Set (FractionRing Γ(W.variety.X, ⊤))) {g | g ∈ H} (H.getD q 1)) d := by
    intro C3 y hy
    have h := hS3 k p s j R W w G C hCtx C3 y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 hy
    refine h.elim fun L hL => ⟨L, ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1⟩, fun idx hidx => ?_⟩
    have hH := hL.2.2.2.2 idx hidx
    exact hH.elim fun H hH => ⟨H, ⟨hH.1, hH.2.1, hH.2.2.1⟩, hH.2.2.2⟩
  have HA := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.exists_chain_generators_of_levels (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N) loc2 loc3 loc4 Yp Cons h2 h3
  refine HA.elim fun gens HA => HA.elim fun dat HA => ?_
  have hg0 : gens 0 0 = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls := HA.1
  have hg1 : ∀ i, gens 1 i = _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.secondGenerators La Ls Lb Le N i := HA.2.1
  have hL2 := HA.2.2.1
  have hL3 := HA.2.2.2.1
  have hL4 := HA.2.2.2.2.1
  have hD := HA.2.2.2.2.2
  have hm1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 1 = (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.firstGenerators La Ls).length := by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount_one, hg0]
  refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens, gens, _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens, dat, ?_⟩
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainConstruction
  refine ⟨hg0, rfl, hm1, fun i hi => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_zero gens (by rw [hg0]; rwa [hm1] at hi),
    hg1 i⟩, ?_, fun i hi => (hD i hi).1, fun i hi i' hi' => hPP k p s j R W w G C hCtx _ _ (hD i hi).2 (hD i' hi').2,
    ?_⟩
  · have hloc : ∀ t, 2 ≤ t → t < 5 → ∀ i < _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens t, gens t i ≠ [] ∧ (∀ g ∈ gens t i,
        g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) t i ∧ g ≠ 0) ∧
        (∃ e' : ℕ, ∀ a ∈ Sj ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
          Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) t i) {g | g ∈ gens t i}) := by
      intro t ht2 ht4 i hi
      interval_cases t
      · exact ⟨(hL2 i hi).1, (hL2 i hi).2.1, (hL2 i hi).2.2.1⟩
      · exact ⟨(hL3 i hi).1, (hL3 i hi).2.1, (hL3 i hi).2.2.1⟩
      · refine ⟨(hL4 i hi).1, (hL4 i hi).2.1, 0, fun a _ => ?_⟩
        have h := Submodule.smul_mem _ (⟨algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a,
          Subalgebra.algebraMap_mem _ a⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i) (hL4 i hi).2.2
        rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.IsChainOfCharts
    dsimp only
    refine ⟨fun t _ i hi => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent_lt gens hi, fun t _ i hi l hl => _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.exists_parent_eq gens hi hl, ?_, ?_, ?_, ?_⟩
    · intro t ht2 ht4 i hi
      have h := hloc t ht2 ht4 i hi
      exact ⟨h.1, fun g hg => ⟨(h.2.1 g hg).1, mem_nonZeroDivisors_of_ne_zero (h.2.1 g hg).2⟩⟩
    · have E2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.exists_uniform_exponent (K := FractionRing Γ(W.variety.X, ⊤)) Sj (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 2)
        (fun i e' => ∀ a ∈ Sj ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
          Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 2 i) {g | g ∈ gens 2 i})
        (fun i hi => (hloc 2 le_rfl (by norm_num) i hi).2.2)
        (fun i e₁ e₂ hle h a ha => h a (Ideal.pow_le_pow_right hle ha))
      have E3 := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.exists_uniform_exponent (K := FractionRing Γ(W.variety.X, ⊤)) Sj (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.chainCount gens 3)
        (fun i e' => ∀ a ∈ Sj ^ e', algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a ∈
          Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 3 i) {g | g ∈ gens 3 i})
        (fun i hi => (hloc 3 (by norm_num) (by norm_num) i hi).2.2)
        (fun i e₁ e₂ hle h a ha => h a (Ideal.pow_le_pow_right hle ha))
      refine E2.elim fun e2 he2 => E3.elim fun e3 he3 => ⟨e2 + e3, fun t ht2 ht4 i hi a ha => ?_⟩
      interval_cases t
      · exact he2 i hi a (Ideal.pow_le_pow_right (Nat.le_add_right e2 e3) ha)
      · exact he3 i hi a (Ideal.pow_le_pow_right (Nat.le_add_left e3 e2) ha)
      · have h := Submodule.smul_mem _ (⟨algebraMap Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)) a,
          Subalgebra.algebraMap_mem _ a⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i) (hL4 i hi).2.2
        rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
    · intro t ht2 ht4 i hi i' hi'
      interval_cases t
      · exact (hOv k p s j R W w G C hCtx).1 _ _ _ _ (hL2 i hi).2.2.2 (hL2 i' hi').2.2.2
      · exact (hOv k p s j R W w G C hCtx).2 _ _ _ _ (hL3 i hi).2.2.2 (hL3 i' hi').2.2.2
      · have hsub : ∀ (X : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤))) (H : List (FractionRing Γ(W.variety.X, ⊤))),
            X ≤ Algebra.adjoin Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i : Set (FractionRing Γ(W.variety.X, ⊤))) ∪
              _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i') → loc4 X H →
            Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i :
              Set (FractionRing Γ(W.variety.X, ⊤))) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i')) {g | g ∈ H} =
            Submodule.span (Algebra.adjoin Γ(W.variety.X, ⊤) ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i :
              Set (FractionRing Γ(W.variety.X, ⊤))) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i')) {(1 : FractionRing Γ(W.variety.X, ⊤))} := by
          intro X H hX hH
          refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.span_eq_span_one_of_one_mem _ _ (fun g hg => hX (hH.2.1 g hg).1) ?_
          have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.one_mem_span_image_of_one_mem_span X _ (RingHom.id _) (fun x hx => hX hx) {g | g ∈ H} hH.2.2
          rwa [RingHom.coe_id, Set.image_id] at h
        rw [hsub _ _ (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (hL4 i hi),
          hsub _ _ (fun x hx => Algebra.subset_adjoin (Or.inr hx)) (hL4 i' hi')]
    · intro Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ t ht2 ht4 i hi i' hi'
      interval_cases t
      · exact (hCa k p s j R W w G C hCtx).1 _ _ _ _ (hL2 i hi).2.2.2 (hL2 i' hi').2.2.2 Y hY hYd y hgen b₁ b₂ hb₁ hb₂
          φ₁ φ₂ hφ₁ hφ₂
      · exact (hCa k p s j R W w G C hCtx).2.1 _ _ _ _ (hL3 i hi).2.2.2 (hL3 i' hi').2.2.2 Y hY hYd y hgen b₁ b₂ hb₁ hb₂
          φ₁ φ₂ hφ₁ hφ₂
      · have hB : ∀ (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)) (X : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)))
            (H : List (FractionRing Γ(W.variety.X, ⊤))), (∀ x ∈ X, φ x ∈ Algebra.adjoin Γ(Y.variety.X, ⊤)
              ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
                φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i' : Set (FractionRing Γ(W.variety.X, ⊤))))) → loc4 X H →
            Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤)
              ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
                φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i' : Set (FractionRing Γ(W.variety.X, ⊤))))) (φ '' {g | g ∈ H}) =
            Submodule.span (Algebra.adjoin Γ(Y.variety.X, ⊤)
              ((φ₁ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
                φ₂ '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainIndexing.parent gens) 4 i' : Set (FractionRing Γ(W.variety.X, ⊤))))) {(1 : FractionRing Γ(Y.variety.X, ⊤))} := by
          intro φ X H hX hH
          refine _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.span_eq_span_one_of_one_mem _ _ ?_ (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.one_mem_span_image_of_one_mem_span X _ φ hX _ hH.2.2)
          rintro _ ⟨g, hg, rfl⟩
          exact hX g (hH.2.1 g hg).1
        rw [hB φ₁ _ _ (fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)) (hL4 i hi),
          hB φ₂ _ _ (fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)) (hL4 i' hi')]
        exact ⟨1, fun h => (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h),
          fun x hx => by rwa [one_smul], fun x hx => by rwa [one_smul]⟩
  · intro Y hY hYd y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂ i hi i' hi'
    exact (hCa k p s j R W w G C hCtx).2.2 _ _ _ _ (hD i hi).1 (hD i hi).2 (hD i' hi').1 (hD i' hi').2 Y hY hYd y hgen
      b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂

end

end Desingularization.FunctorialResolution.LaurentCharts.ChainAssembly.ChainAssembly
