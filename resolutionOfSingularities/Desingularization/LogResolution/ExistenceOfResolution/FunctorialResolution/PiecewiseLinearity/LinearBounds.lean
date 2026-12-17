import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.Coordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.FullChains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.PiecewiseLinearData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.RationalEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.LinearBounds
universe u

section

open Filter

variable {M : Type u} [CommMonoid M]
variable {B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} {ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ} {F : Finset (Submonoid M) → Finset (ℕ → ℚ)}
  {R : Finset (Submonoid M) → (ℕ → ℚ) → Finset (ℕ → ℚ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound_linear_combination (hB : B.IsAdmissible) {s : Finset (Submonoid M)} (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s) (N : ℕ) (l : ℕ → ℚ)
    {u : M →* Multiplicative ℕ} (R0 : Finset (ℕ → ℚ)) (a : (ℕ → ℚ) → ℚ)
    (p : (ℕ → ℚ) → M →* Multiplicative ℕ) (hu : ∀ m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat u m = ∑ r ∈ R0, a r * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.evalRat (p r) m) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l u = ∑ r ∈ R0, a r * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l (p r) := by
  have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s u = ∑ r ∈ R0, a r • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates B s (p r) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_eq hB hs
    · intro j hj
      simp [Finset.sum_apply, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs _).1 j hj]
    · intro m
      rw [hu m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.coordinates_spec hs (p r)).2 m]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound
  rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearForm_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_all_linearBounds (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B) (hProj : B.IsProjective) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsPiecewiseLinearData B ψ F R) :
    ∀ᶠ N : ℕ in atTop, ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → ∀ l ∈ F s, ∀ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N u ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l u := by
  classical
  have hfin := hB.1.1
  obtain ⟨v, hgen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.exists_generic_valuation hB.1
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
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight B ψ N (pt s' r) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound B N s l (pt s' r) := by
    refine (Filter.eventually_all_finset S).2 (fun s _ => (Filter.eventually_all_finset (F s)).2 (fun l hl =>
      (Filter.eventually_all_finset S).2 (fun s' _ => (Filter.eventually_all_finset (F s')).2 (fun l' _ =>
        (Filter.eventually_all_finset (R s' l')).2 (fun r _ => ?_)))))
    by_cases hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.IsFullChain B s
    · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.eventually_totalHeight_le_linearBound hB hProj hψ hD hf hl (pt s' r)).mono (fun N h _ => h)
    · exact Filter.Eventually.of_forall (fun N h => absurd h hf)
  filter_upwards [hev] with N hN
  intro s hs l hl u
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
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.totalHeight_eq_linearBound hB hψ hD hs' hl' hx hxu N, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound_linear_combination hB.1 hs' N l' _ a _ hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.linearBound_linear_combination hB.1 hs N l _ a _ hu]
  apply Finset.sum_le_sum
  intro r hr
  rw [← hGr r hr]
  exact mul_le_mul_of_nonneg_left
    (hN s (hfin.mem_toFinset.2 hs.1) l hl s' (hfin.mem_toFinset.2 hs'.1) l' hl' r hr hs) (ha r hr)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PiecewiseLinearity.LinearBounds
