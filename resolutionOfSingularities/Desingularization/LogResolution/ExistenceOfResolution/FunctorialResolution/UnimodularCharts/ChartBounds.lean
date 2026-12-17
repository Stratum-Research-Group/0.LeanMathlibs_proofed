import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.FiniteGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
universe u

section

open Algebra

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet {M : Type u} [CommMonoid M] (μ : (M →* Multiplicative ℕ) → ℤ) (q : ℕ) : Set M :=
  {m | ∀ u, (q : ℤ) * μ u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of m)}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound {M : Type u} [CommMonoid M] {n : ℕ}
    (p p' : (Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ))) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup fun i => (Finset.univ : Finset (Fin n)).sup fun j => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)).natAbs

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound {M : Type u} [CommMonoid M] {n : ℕ}
    (E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))) : ℕ :=
  E.sup fun p => E.sup fun p' => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound p p'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natAbs_pairing_le_pairChartBound {M : Type u} [CommMonoid M] {n : ℕ}
    (p p' : (Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ))) (i j : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)).natAbs ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound p p' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound_le_chartBound {M : Type u} [CommMonoid M] {n : ℕ}
    {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))} {p p'}
    (hp : p ∈ E) (hp' : p' ∈ E) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound p p' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound
  exact Finset.le_sup_of_le hp (Finset.le_sup_of_le hp' le_rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.neg_pairing_le_chartBound {M : Type u} [CommMonoid M] {n : ℕ}
    {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))} {p p'}
    (hp : p ∈ E) (hp' : p' ∈ E) (i j : Fin n) : -(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)) ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E : ℤ) := by
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)).natAbs ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E := le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natAbs_pairing_le_pairChartBound p p' i j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairChartBound_le_chartBound hp hp')
  have h2 : -(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (p.1 i)).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]; exact neg_le_abs _
  exact le_trans h2 (by exact_mod_cast h1)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum {M : Type u} [CommMonoid M] {n : ℕ}
    (E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ))))
    (V : Finset (GrothendieckGroup M)) (μ : (M →* Multiplicative ℕ) → ℤ) : Prop :=
  (∀ p ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2) ∧ (∀ u, ∀ w ∈ V, μ u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w) ∧ (∀ u, ∃ w ∈ V, μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w) ∧
    (∀ w ∈ V, ∃ p ∈ E, ∀ u, (μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i))) ∧ ∀ u, 0 ≤ μ u

section
variable {M : Type u} [CommMonoid M] {n : ℕ}
  {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))}
  {V : Finset (GrothendieckGroup M)} {μ : (M →* Multiplicative ℕ) → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.eq_pairing_of_dominant (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {w p} (hp : p ∈ E) (hdom : ∀ u, (μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i)))
    (j : Fin n) : μ (p.2 j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 j) w := by
  rw [hdom]; intro i; rw [(hG.1 p hp).2]; split_ifs <;> norm_num

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.exists_unimodularBasis (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) : ∃ p ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2 := by
  obtain ⟨w, hw, _⟩ := hG.2.2.1 1
  obtain ⟨p, hp, _⟩ := hG.2.2.2.1 w hw
  exact ⟨p, hp, hG.1 p hp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.exists_vertex_lift (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) (q : ℕ) {w} (hw : w ∈ V) :
    ∃ kw ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q, GrothendieckGroup.of kw = w ^ q := by
  obtain ⟨p, _, hU⟩ := hG.exists_unimodularBasis
  have hge : ∀ u, (q : ℤ) * μ u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (w ^ q) := fun u => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow]; exact mul_le_mul_of_nonneg_left (hG.2.1 u w hw) (by positivity)
  obtain ⟨kw, hkw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pairing_nonneg hM hU (x := w ^ q) (fun u =>
    le_trans (mul_nonneg (by positivity) (hG.2.2.2.2 u)) (hge u))
  exact ⟨kw, fun u => by rw [hkw]; exact hge u, hkw⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.mul_additive (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} (hq : 0 < q) {k : M} (hk : k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) {u u' : M →* Multiplicative ℕ}
    (hu : (q : ℤ) * μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of k)) (hu' : (q : ℤ) * μ u' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u' (GrothendieckGroup.of k)) :
    (q : ℤ) * μ (u * u') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (u * u') (GrothendieckGroup.of k) ∧ μ (u * u') = μ u + μ u' := by
  obtain ⟨w0, hw0, h0⟩ := hG.2.2.1 (u * u')
  have h1 : μ u + μ u' ≤ μ (u * u') := by
    rw [h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left]; exact add_le_add (hG.2.1 u w0 hw0) (hG.2.1 u' w0 hw0)
  have h2 := hk (u * u')
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left, ← hu, ← hu'] at h2
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have h3 : μ (u * u') ≤ μ u + μ u' := by nlinarith
  refine ⟨?_, le_antisymm h3 h1⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left, ← hu, ← hu', le_antisymm h3 h1]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.exists_vertex (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} (hq : 0 < q) {k : M} (hk : k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) :
    ∃ w ∈ V, ∀ u, (q : ℤ) * μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of k) → μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w := by
  classical
  by_contra hcon
  push Not at hcon
  have hS : ∀ S : Finset (GrothendieckGroup M), S ⊆ V →
      ∃ u, (q : ℤ) * μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of k) ∧ ∀ w ∈ S, μ u < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, ?_, by simp⟩
      obtain ⟨w, _, hw⟩ := hG.2.2.1 1
      rw [hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one_left, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_one_left, mul_zero]
    | insert a S ha ih =>
      intro hSV
      obtain ⟨u, hu, hlt⟩ := ih (fun x hx => hSV (Finset.mem_insert_of_mem hx))
      obtain ⟨u', hu', hne⟩ := hcon a (hSV (Finset.mem_insert_self a S))
      have hlt' : μ u' < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u' a :=
        lt_of_le_of_ne (hG.2.1 u' a (hSV (Finset.mem_insert_self a S))) hne
      obtain ⟨hZ, hadd⟩ := hG.mul_additive hq hk hu hu'
      refine ⟨u * u', hZ, ?_⟩
      intro w hw
      rw [hadd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul_left]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact add_lt_add_of_le_of_lt (hG.2.1 u w (hSV (Finset.mem_insert_self w S))) hlt'
      · exact add_lt_add_of_lt_of_le (hlt w hw) (hG.2.1 u' w (hSV (Finset.mem_insert_of_mem hw)))
  obtain ⟨u, _, hlt⟩ := hS V le_rfl
  obtain ⟨w, hw, hμ⟩ := hG.2.2.1 u
  exact absurd hμ (ne_of_lt (hlt w hw))

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
