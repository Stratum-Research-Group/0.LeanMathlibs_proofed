import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.FiniteGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.CoordinateSubmonoids
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.GoodMinimumSlack
universe u

section

open Algebra

section
variable {M : Type u} [CommMonoid M] {n : ℕ}
  {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))}
  {V : Finset (GrothendieckGroup M)} {μ : (M →* Multiplicative ℕ) → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.slack (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E < q) {w p} (hwV : w ∈ V) (hp : p ∈ E)
    (hdom : ∀ u, (μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i))) (i : Fin n) (u : M →* Multiplicative ℕ) :
    (q : ℤ) * μ u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (w ^ q * p.1 i) := by
  obtain ⟨w', hw', hμ⟩ := hG.2.2.1 u
  obtain ⟨p', hp', hdom'⟩ := hG.2.2.2.1 w' hw'
  have hU' := hG.1 p' hp'
  have hu : ∀ j, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p'.1 j) := (hdom' u).1 hμ
  have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (w ^ q * p.1 i) - q * μ u =
      ∑ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (w ^ q * p.1 i / w' ^ q) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p'.1 j) := by
    rw [← hU'.pairing_eq_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow u w', hμ]
  have hq' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E : ℤ) < q := by exact_mod_cast hq
  have hT : ∀ j, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (w ^ q * p.1 i / w' ^ q) := by
    intro j
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow]
    have h1 : μ (p'.2 j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w' := hG.eq_pairing_of_dominant hp' hdom' j
    have h2 : μ (p'.2 j) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w := hG.2.1 _ w hwV
    rcases eq_or_lt_of_le h2 with h3 | h3
    · have h4 := (hdom (p'.2 j)).1 h3 i
      have h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w' := by rw [← h3, h1]
      rw [h5]; linarith
    · have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.neg_pairing_le_chartBound hp hp' i j
      have h5 : (1 : ℤ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w' := by omega
      have h6 : (q : ℤ) * 1 ≤ q * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) w') :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      nlinarith
  have : 0 ≤ ∑ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p'.2 j) (w ^ q * p.1 i / w' ^ q) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p'.1 j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hT j) (hu j)
  linarith

end

section
variable {M : Type u} [CommMonoid M] {n : ℕ}
  {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))}
  {V : Finset (GrothendieckGroup M)} {μ : (M →* Multiplicative ℕ) → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.div_mem_chart (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} {k : M} (hk : k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) {w p kv}
    (hp : p ∈ E) (hwZ : ∀ u, (q : ℤ) * μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of k) → μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w)
    (hkvK : kv ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) (hkv : GrothendieckGroup.of kv = w ^ q) :
    GrothendieckGroup.of k / GrothendieckGroup.of kv ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := by
  classical
  have hU := hG.1 p hp
  have : Monoid.FG M := hM.2.2.1
  obtain ⟨s, hsK, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FinitelyGeneratedMonoids.exists_finite_generators_of_fg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q)
  obtain ⟨t, ht⟩ := Monoid.isMulFG_iff.1 hM.2.2.1
  let S : Finset (GrothendieckGroup M) :=
    t.image GrothendieckGroup.of ∪ s.image fun i => GrothendieckGroup.of i / GrothendieckGroup.of k
  have hS : ∀ m, GrothendieckGroup.of m ∈ Submonoid.closure (S : Set (GrothendieckGroup M)) := by
    intro m
    have hm : m ∈ Submonoid.closure (t : Set M) := by rw [ht]; trivial
    have h1 : GrothendieckGroup.of m ∈
        Submonoid.closure ((t.image GrothendieckGroup.of : Finset _) : Set (GrothendieckGroup M)) := by
      rw [Finset.coe_image, ← MonoidHom.map_mclosure]
      exact Submonoid.mem_map_of_mem _ hm
    exact Submonoid.closure_mono (by simp [S]) h1
  have hgen : ∀ k' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q, GrothendieckGroup.of k' / GrothendieckGroup.of k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k :=
    fun k' hk' => Submonoid.subset_closure (Or.inr ⟨k', hk', rfl⟩)
  have hSC : Submonoid.closure (S : Set (GrothendieckGroup M)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := by
    rw [Submonoid.closure_le]
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hg
      exact Submonoid.subset_closure (Or.inl ⟨m, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      exact hgen i (hsK hi)
  obtain ⟨N, hN, hxN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.gordan_lemma hU S hS (GrothendieckGroup.of k / GrothendieckGroup.of kv) (by
    intro u hu
    obtain ⟨w', hw', hμ⟩ := hG.2.2.1 u
    obtain ⟨kw', hkw'K, hkw'⟩ := hG.exists_vertex_lift hM q hw'
    obtain ⟨i, his, p0, hip⟩ := hs kw' hkw'K
    have h0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of i / GrothendieckGroup.of k) :=
      hu _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ his))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div] at h0
    have hp0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of p0) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; exact Nat.cast_nonneg _
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of kw') = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of i) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of p0) := by
      rw [hip, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul]
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of kw') = q * μ u := by rw [hkw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, hμ]
    have hZ : (q : ℤ) * μ u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of k) := le_antisymm (hk u) (by linarith)
    have h3 := hwZ u hZ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, hkv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, ← h3]; linarith)
  have hy : GrothendieckGroup.of kv / GrothendieckGroup.of k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := hgen kv hkvK
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hxe : GrothendieckGroup.of k / GrothendieckGroup.of kv =
      (GrothendieckGroup.of k / GrothendieckGroup.of kv) ^ (N' + 1) *
        (GrothendieckGroup.of kv / GrothendieckGroup.of k) ^ N' :=
    hU.inj fun j => by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div]; push_cast; ring
  rw [hxe]
  exact mul_mem (hSC hxN) (pow_mem hy _)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.GoodMinimumSlack
