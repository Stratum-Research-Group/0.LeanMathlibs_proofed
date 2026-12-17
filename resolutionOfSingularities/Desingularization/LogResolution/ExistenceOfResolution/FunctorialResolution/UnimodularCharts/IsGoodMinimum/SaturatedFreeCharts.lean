import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.ChartBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.CoordinateSubmonoids
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.GoodMinimumSlack
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.SaturatedFreeCharts
universe u

section

open Algebra

section
variable {M : Type u} [CommMonoid M] {n : ℕ}
  {E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))}
  {V : Finset (GrothendieckGroup M)} {μ : (M →* Multiplicative ℕ) → ℤ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.exists_chart_eq_coordinateSubmonoid (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E < q) {k : M} (hk : k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) :
    ∃ (e : Fin n → GrothendieckGroup M) (r : Fin n → (M →* Multiplicative ℕ)) (X : Fin n → ℤ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis e r ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid r X := by
  classical
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨w, hwV, hwZ⟩ := hG.exists_vertex hq0 hk
  obtain ⟨p, hpE, hdom⟩ := hG.2.2.2.1 w hwV
  have hU := hG.1 p hpE
  obtain ⟨kv, hkvK, hkv⟩ := hG.exists_vertex_lift hM q hwV
  have hx := hG.div_mem_chart hM hk hpE hwZ hkvK hkv
  have hgen : ∀ k' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q, GrothendieckGroup.of k' / GrothendieckGroup.of k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k :=
    fun k' hk' => Submonoid.subset_closure (Or.inr ⟨k', hk', rfl⟩)
  have hy : GrothendieckGroup.of kv / GrothendieckGroup.of k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := hgen kv hkvK
  have he : ∀ i, p.1 i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := by
    intro i
    have hsl := hG.slack hq hwV hpE hdom i
    obtain ⟨ki, hki⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.mem_range_of_pairing_nonneg hM hU (x := w ^ q * p.1 i)
      (fun u => le_trans (mul_nonneg (by positivity) (hG.2.2.2.2 u)) (hsl u))
    have hkiK : ki ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q := fun u => by rw [hki]; exact hsl u
    have : p.1 i = GrothendieckGroup.of ki / GrothendieckGroup.of k *
        (GrothendieckGroup.of k / GrothendieckGroup.of kv) :=
      hU.inj fun j => by simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, hki, hkv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow]; ring
    rw [this]; exact mul_mem (hgen ki hkiK) hx
  have hX : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) (GrothendieckGroup.of k / GrothendieckGroup.of kv) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) (GrothendieckGroup.of k) - q * μ (p.2 i) := by
    intro i; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, hkv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, hG.eq_pairing_of_dominant hpE hdom i]
  refine ⟨p.1, p.2, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) (GrothendieckGroup.of k / GrothendieckGroup.of kv), hU, le_antisymm ?_ ?_⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid, Submonoid.closure_le]
    rintro g (⟨m, rfl⟩ | ⟨k', hk', rfl⟩) i hi
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; exact Nat.cast_nonneg _
    · simp only at hi
      rw [hX] at hi
      have := hk' (p.2 i)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div]; linarith
  · intro g hg
    have hXn : ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) (GrothendieckGroup.of k / GrothendieckGroup.of kv) := fun i => by
      rw [hX]; linarith [hk (p.2 i)]
    obtain ⟨s0, hs0⟩ : ∃ s0 : ℕ, ∀ i, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) g).natAbs : ℤ) ≤ s0 := by
      refine ⟨∑ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) g).natAbs, fun i => ?_⟩
      have := Finset.single_le_sum (s := Finset.univ) (f := fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) g).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast this
    obtain ⟨h, hhd⟩ : ∃ h, h = g * (GrothendieckGroup.of k / GrothendieckGroup.of kv) ^ s0 := ⟨_, rfl⟩
    have hh : ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) h := by
      intro i
      rw [hhd, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow]
      rcases eq_or_lt_of_le (hXn i) with h0 | h0
      · rw [← h0, mul_zero, add_zero]; exact hg i h0.symm
      · have h1 := hs0 i
        have h2 : -(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) g) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) g).natAbs : ℤ) := by
          rw [Int.natCast_natAbs]; exact neg_le_abs _
        have h3 : (s0 : ℤ) * 1 ≤ s0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) (GrothendieckGroup.of k / GrothendieckGroup.of kv) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    have hhC : h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k := by
      have hexp : h = ∏ i, p.1 i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (p.2 i) h).toNat := by
        conv_lhs => rw [hU.expand h]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, Int.toNat_of_nonneg (hh i)]
      rw [hexp]
      exact Submonoid.prod_mem _ fun i _ => pow_mem (he i) _
    have hg' : g = h * (GrothendieckGroup.of kv / GrothendieckGroup.of k) ^ s0 :=
      hU.inj fun j => by rw [hhd]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div]; ring
    rw [hg']
    exact mul_mem hhC (pow_mem hy _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.chart_saturated_and_free (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum E V μ) {q : ℕ} (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.chartBound E < q) :
    ∀ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.superlevelSet μ q) k) := by
  intro k hk
  obtain ⟨e, r, X, hU, heq⟩ := hG.exists_chart_eq_coordinateSubmonoid hM hq hk
  rw [heq]
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid_saturated X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.coordinateSubmonoid_free hU X⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.IsGoodMinimum.SaturatedFreeCharts
