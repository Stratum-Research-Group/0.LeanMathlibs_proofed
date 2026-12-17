import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.DifferencesOfEvaluations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.LinearBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Pieces
universe u

section

open Filter Algebra

variable {M : Type u} [CommMonoid M]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_div (u : M →* Multiplicative ℕ) (a b : M) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (GrothendieckGroup.of a / GrothendieckGroup.of b) : ℚ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u a - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u b := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_div, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing_of]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.unimodular_gluing_of_pieces {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} {F : Finset (Submonoid M) → Finset (ℕ → ℚ)}
    {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hProj : B.IsProjective) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R) {n : ℕ}
    (hP : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → ∀ l ∈ F s, ∃ p : (Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2 ∧ ∀ u, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i))) :
    ∃ (N₀ d : ℕ) (E : Finset ((Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))),
      0 < d ∧ (∀ p ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2) ∧ ∀ N, N₀ ≤ N → ∃ V : Finset (GrothendieckGroup M),
        (∀ u, ∀ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ)) ∧
        (∀ u, ∃ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ)) ∧
        ∀ w ∈ V, ∃ p ∈ E, ∀ u, ((d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i)) := by
  classical
  obtain ⟨v, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_generic_valuation hB.1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_all_linearBounds hB hProj hψ hD).and (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.coordinates_mem_span_of_eq_linearBound hB hProj hψ hD hgen))
  obtain ⟨D₀, hD₀, hint⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_common_denominator (F := F) hB.1
  have hfin := hB.1.1
  have hpq : ∀ q : Finset (Submonoid M) × (ℕ → ℚ),
      ∃ p : (Fin n → GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1) →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2 ∧ ∀ u, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B q.1 u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R q.1 q.2) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i)) := by
    intro q
    by_cases h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1
    · obtain ⟨p, hp⟩ := hP q.1 h.1 q.2 h.2; exact ⟨p, fun _ => hp⟩
    · exact ⟨(fun _ => 1, fun _ => 1), fun h' => absurd h' h⟩
  choose P hPq using hpq
  set FP := (hfin.toFinset.filter (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B)).biUnion (fun s => (F s).image (fun l => (s, l)))
  have hFP : ∀ q ∈ FP, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1 := by
    intro q hq
    obtain ⟨s, hs, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨(Finset.mem_filter.1 hs).2, hl⟩
  have hFP' : ∀ s l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → l ∈ F s → (s, l) ∈ FP := fun s l hs hl =>
    Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hs.1, hs⟩, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩
  refine ⟨N₁, D₀, FP.image P, hD₀, ?_, fun N hN => ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact (hPq q (hFP q hq)).1
  have hform : ∀ q : Finset (Submonoid M) × (ℕ → ℚ), ∃ w : GrothendieckGroup M, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1) →
      ∀ u, (D₀ : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N q.1 q.2 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ) := by
    intro q
    by_cases h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B q.1 ∧ q.2 ∈ F q.1
    · obtain ⟨p, hp⟩ := hint N 1 q.1 h.1 q.2 h.2
      refine ⟨GrothendieckGroup.of p.1 / GrothendieckGroup.of p.2, fun _ u => ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.pairing_of_div, ← hp u]; simp
    · exact ⟨1, fun h' => absurd h' h⟩
  choose W hW using hform
  have hPsi : ∀ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u := fun u => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_eq_mul]; simp
  have hD₀q : (0 : ℚ) < D₀ := by exact_mod_cast hD₀
  refine ⟨FP.image W, fun u w hw => ?_, fun u => ?_, fun w hw => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    rw [hPsi, ← hW q (hFP q hq) u]
    exact mul_le_mul_of_nonneg_left ((hN₁ N hN).1 q.1 (hFP q hq).1 q.2 (hFP q hq).2 u) hD₀q.le
  · obtain ⟨s, l, x, hs, hl, hx, hxu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining hB hD hgen u
    refine ⟨W (s, l), Finset.mem_image_of_mem _ (hFP' s l hs hl), ?_⟩
    rw [hPsi, ← hW (s, l) ⟨hs, hl⟩ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs hl hx hxu N]
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨P q, Finset.mem_image_of_mem _ hq, fun u => ?_⟩
    obtain ⟨hs, hl⟩ := hFP q hq
    rw [hPsi, ← hW q ⟨hs, hl⟩ u, ← (hPq q ⟨hs, hl⟩).2 u]
    constructor
    · intro h
      have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N q.1 q.2 u := mul_left_cancel₀ hD₀q.ne' h
      exact (hN₁ N hN).2 q.1 hs q.2 hl u h'
    · intro h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs hl h (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs u).2 N]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularGluing.Pieces
