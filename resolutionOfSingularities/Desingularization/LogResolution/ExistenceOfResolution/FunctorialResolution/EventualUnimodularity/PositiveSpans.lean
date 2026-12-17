import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.DifferencesOfEvaluations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.LinearBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.Pairings
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.PositiveSpans
universe u

section

open Filter

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.zero_mem_positiveSpan (Q : Finset (ℕ → ℚ)) : (0 : ℕ → ℚ) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q :=
  ⟨fun _ => 0, fun _ _ => le_refl _, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.add_mem_positiveSpan {Q : Finset (ℕ → ℚ)} {x y : ℕ → ℚ} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) : x + y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun r => a r + b r, fun r hr => add_nonneg (ha r hr) (hb r hr), ?_⟩
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [add_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.smul_mem_positiveSpan {Q : Finset (ℕ → ℚ)} {x : ℕ → ℚ} {c : ℚ} (hc : 0 ≤ c) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) : c • x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun r => c * a r, fun r hr => mul_nonneg hc (ha r hr), ?_⟩
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_smul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.sum_mem_positiveSpan {Q : Finset (ℕ → ℚ)} {ι : Type*} (S : Finset ι) (a : ι → ℚ) (y : ι → ℕ → ℚ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hy : ∀ i ∈ S, a i ≠ 0 → y i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) : ∑ i ∈ S, a i • y i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q := by
  apply Finset.sum_induction _ (fun x => x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan Q) (fun _ _ h1 h2 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.add_mem_positiveSpan h1 h2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.zero_mem_positiveSpan Q)
  intro i hi
  by_cases h : a i = 0
  · rw [h, zero_smul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.zero_mem_positiveSpan Q
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.smul_mem_positiveSpan (ha i hi) (hy i hi h)

variable {M : Type u} [CommMonoid M]
variable {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} {F : Finset (Submonoid M) → Finset (ℕ → ℚ)}
  {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.coordinates_sum (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {u : M →* Multiplicative ℕ}
    (R0 : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ) (p : (ℕ → ℚ) → M →* Multiplicative ℕ)
    (hu : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m = ∑ r ∈ R0, a r * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (p r) m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u = ∑ r ∈ R0, a r • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s (p r) := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_eq hB hs
  · intro j hj
    simp [Finset.sum_apply, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs _).1 j hj]
  · intro m
    rw [hu m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs (p r)).2 m]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eventually_totalHeight_lt_linearBound (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hProj : B.IsProjective) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R)
    {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) {l : ℕ → ℚ} (hl : l ∈ F s) (w : M →* Multiplicative ℕ)
    (hw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l)) :
    ∀ᶠ N : ℕ in atTop, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w := by
  classical
  obtain ⟨N₀, hN₀⟩ := hProj
  obtain ⟨-, -, -, -, hlab, hloc, -, -⟩ := hB.1
  obtain ⟨hx0, hxw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs w
  have ht0 : ∀ j ∉ (B.cone (B.locate w).1).support, (B.locate w).2 j = 0 := (hloc w).2.1.2.1
  set x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s w
  set sw := (B.locate w).1
  set t := (B.locate w).2
  set J := (B.cone s).support ∪ (B.cone sw).support
  have hbeta : ∀ N : ℕ, B.correction N w = ∑ j ∈ J, (N : ℚ) ^ j * t j := by
    intro N
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.correction
    apply Finset.sum_subset Finset.subset_union_right
    intro j _ hj
    have := ht0 j hj
    simp only [t, sw] at this
    rw [this, mul_zero]
  have hsx : ∀ N : ℕ, ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * x j = ∑ j ∈ J, (N : ℚ) ^ j * x j := by
    intro N
    apply Finset.sum_subset Finset.subset_union_left
    intro j _ hj
    simp [hx0 j hj]
  have hlinx : ∀ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support (fun j => (N : ℚ) ^ j) x = ∑ j ∈ (B.cone s).support, (N : ℚ) ^ j * x j :=
    fun N => rfl
  have hdiff : ∀ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l w - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N w =
      ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) - (ψ (B.cone sw) t - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x) := by
    intro N
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight
    rw [hbeta, hlinx, hsx]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : ∀ N : ℕ, N₀ ≤ N → 0 ≤ ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) := by
    intro N hN
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.heightFunction_le_sum hB.1 (fun u v => (hN₀ N hN u v).1) hs.1 hx0 hxw
    rw [hbeta N, hsx N] at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  by_cases hall : ∀ j ∈ J, x j = t j
  · have hxt : x = t := by
      funext j
      by_cases hj : j ∈ J
      · exact hall j hj
      · rw [Finset.mem_union, not_or] at hj
        rw [hx0 j hj.1, ht0 j hj.2]
    have hxP : x ∈ (B.cone s).positiveOrthant := ⟨hx0, fun j => by rw [hxt]; exact (hloc w).2.1.2.2 j⟩
    have hψ' : ψ (B.cone sw) t = ψ (B.cone s) x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.piecewiseFunction_location_eq hB hψ hs.1 hxP hxw
    have hle := (hD s hs.1).2.1 x hxP l hl
    have hlt : ψ (B.cone s) x < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x := by
      refine lt_of_le_of_ne hle (fun h => hw ?_)
      rw [← ((hD s hs.1).2.2.2 l hl).2]
      exact ⟨hxP, h⟩
    filter_upwards with N
    have h1 := hdiff N
    have hsum : ∑ j ∈ J, (N : ℚ) ^ j * (x j - t j) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hall j hj, sub_self, mul_zero])
    linarith
  · push Not at hall
    obtain ⟨j0, hj0, hne⟩ := hall
    have hJ : ∀ j ∈ J, 1 ≤ j := by
      intro j hj
      rcases Finset.mem_union.1 hj with h | h
      · exact hlab s hs.1 j h
      · exact hlab sw (hloc w).1 j h
    have hev := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_le_polynomial_sum J hJ (fun j => x j - t j) j0 hj0 (sub_ne_zero.2 hne)
      (eventually_atTop.2 ⟨N₀, hnn⟩) (ψ (B.cone sw) t - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s).support l x + 1)
    filter_upwards [hev] with N hN
    have h1 := hdiff N
    linarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.coordinates_mem_span_of_eq_linearBound (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hProj : B.IsProjective) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R)
    {v : M →* Multiplicative ℕ} (hgen : ∀ s ∈ B.charts, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat v ∈ LinearMap.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.chainLinearMap B s) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) :
    ∀ᶠ N : ℕ in atTop, ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → ∀ l ∈ F s, ∀ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l u → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) := by
  classical
  have hfin := hB.1.1
  have hpt : ∀ (s' : Finset (Submonoid M)) (r : ℕ → ℚ), ∃ w : M →* Multiplicative ℕ, s' ∈ B.charts →
      r ∈ (B.cone s').dualLattice ∩ (B.cone s').positiveOrthant → ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat w m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s').support (B.rationalEvaluation s' m) r := by
    intro s' r
    by_cases h : s' ∈ B.charts ∧ r ∈ (B.cone s').dualLattice ∩ (B.cone s').positiveOrthant
    · obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_lattice_point_valuation hB h.1 h.2.1 h.2.2
      exact ⟨w, fun _ _ => hw⟩
    · exact ⟨1, fun a b => absurd ⟨a, b⟩ h⟩
  choose pt hpt using hpt
  set S := hfin.toFinset
  have hev : ∀ᶠ N : ℕ in atTop, ∀ s ∈ S, ∀ l ∈ F s, ∀ s' ∈ S, ∀ l' ∈ F s', ∀ r ∈ R s' l',
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s (pt s' r) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N (pt s' r) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l (pt s' r) := by
    refine (Filter.eventually_all_finset S).2 (fun s _ => (Filter.eventually_all_finset (F s)).2 (fun l hl =>
      (Filter.eventually_all_finset S).2 (fun s' _ => (Filter.eventually_all_finset (F s')).2 (fun l' _ =>
        (Filter.eventually_all_finset (R s' l')).2 (fun r _ => ?_)))))
    by_cases hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s
    · by_cases hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s (pt s' r) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan (R s l)
      · exact Filter.Eventually.of_forall (fun N _ h => absurd hm h)
      · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.eventually_totalHeight_lt_linearBound hB hProj hψ hD hf hl (pt s' r) hm).mono (fun N h _ _ => h)
    · exact Filter.Eventually.of_forall (fun N h => absurd h hf)
  filter_upwards [hev, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_all_linearBounds hB hProj hψ hD] with N hN hdom
  intro s hs l hl u hGu
  obtain ⟨s', l', x, hs', hl', hx, hxu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_piece_attaining hB hD hgen u
  have hx' := hx
  obtain ⟨a, ha, hxa⟩ := hx'
  have hUni := ((hD s' hs'.1).2.2.2 l' hl').1
  have hptr : ∀ r ∈ R s' l', ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (pt s' r) m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (B.cone s').support (B.rationalEvaluation s' m) r :=
    fun r hr => hpt s' r hs'.1 (hUni.2.1 hr)
  have hu : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m = ∑ r ∈ R s' l', a r * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (pt s' r) m := by
    intro m
    rw [hxu m, hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hptr r hr m]
  have hGr : ∀ r ∈ R s' l', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N (pt s' r) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s' l' (pt s' r) := by
    intro r hr
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs' hl' _ (hptr r hr) N
    refine ⟨fun r' => if r' = r then 1 else 0, fun r' _ => by
      show (0:ℚ) ≤ if r' = r then 1 else 0
      split_ifs <;> norm_num, ?_⟩
    simp [ite_smul, Finset.sum_ite_eq', hr]
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l u - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u = ∑ r ∈ R s' l', a r * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l (pt s' r) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N (pt s' r)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs' hl' hx hxu N, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound_linear_combination hB.1 hs' N l' _ a _ hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound_linear_combination hB.1 hs N l _ a _ hu,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hGr r hr]
    ring
  have hnn : ∀ r ∈ R s' l', 0 ≤ a r * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l (pt s' r) - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N (pt s' r)) := fun r hr =>
    mul_nonneg (ha r hr) (sub_nonneg.2 (hdom s hs l hl _))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by rw [← h1, hGu, sub_self])
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.coordinates_sum hB.1 hs _ a _ hu]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.sum_mem_positiveSpan _ _ _ ha
  intro r hr har
  by_contra hcon
  have hlt := hN s (hfin.mem_toFinset.2 hs.1) l hl s' (hfin.mem_toFinset.2 hs'.1) l' hl' r hr hs hcon
  have := hz r hr
  rcases mul_eq_zero.1 this with h | h
  · exact har h
  · linarith

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EventualUnimodularity.PositiveSpans
