import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.BoundedSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.PerfectUltraproduct
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.AlgebraicClosure
open Filter Topology NNReal Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isDomain_of_perfectCompleteValuation {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have : Nontrivial O := ⟨⟨1, 0, fun h => by
    have := congrArg V.v h; rw [map_one, map_zero] at this; exact one_ne_zero this⟩⟩
  have : NoZeroDivisors O := ⟨fun {x y} h => by
    have := congrArg V.v h
    rw [map_mul, map_zero, mul_eq_zero] at this
    exact this.imp (V.eq_zero x) (V.eq_zero y)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable {p : ℕ} [Fact p.Prime] {O₁ : Type u} [CommRing O₁] [IsDomain O₁] [CharP O₁ p] [PerfectRing O₁ p]
  {V₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O₁} {ι : Type u} {U : Ultrafilter ι}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_root_of_monic_ultraproductRing (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁) (f : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U)[X]) (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ x, f.eval x = 0 := by
  classical
  obtain ⟨ϖ0, hϖ0⟩ := V₁.exists_val (1 / 2) (by norm_num) (by norm_num)
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U (fun _ => ϖ0)
  have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U c = 1 / 2 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct_const, hϖ0]
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc; norm_num at hc
  set d := f.natDegree with hddef
  set g := f.scaleRoots c with hgdef
  have hgm : g.Monic := (monic_scaleRoots_iff c).2 hf
  have hgd : g.natDegree = d := natDegree_scaleRoots f c
  have hcoef : ∀ i < d, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (g.coeff i) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U c ^ (d - i) := fun i _ => by
    rw [hgdef, coeff_scaleRoots, map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one _)
  have hlift : g ∈ lifts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U) := by
    rw [lifts_iff_coeff_lifts]; intro i
    by_cases hi : i < d
    · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_sequenceToUltraproduct_eq_of_lt_one
      refine lt_of_le_of_lt (hcoef i hi) ?_
      rw [hc]
      calc (1 / 2 : ℝ≥0) ^ (d - i) ≤ 1 / 2 := pow_le_of_le_one zero_le (by norm_num) (by omega)
        _ < 1 := by norm_num
    · rw [hgdef, coeff_scaleRoots, ← hddef, Nat.sub_eq_zero_of_le (not_lt.1 hi), pow_zero, mul_one]
      rcases (not_lt.1 hi).eq_or_lt with h | h
      · rw [← h, hddef, hf.coeff_natDegree]; exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h]; exact ⟨0, map_zero _⟩
  obtain ⟨P, hPg, hPd, hPm⟩ := lifts_and_natDegree_eq_and_monic hlift hgm
  have hroot : ∀ t : ι, ∃ r : O₁, (P.map (Pi.evalRingHom (fun _ : ι => O₁) t)).eval r = 0 := fun t => by
    apply hAC _ (hPm.map _)
    rw [hPm.natDegree_map, hPd, hgd]; exact hd
  choose r hr using hroot
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U r
  have hP0 : P.eval r = 0 := funext fun t => by
    have e := eval₂_at_apply (p := P) (Pi.evalRingHom (fun _ : ι => O₁) t) r
    rw [← eval_map] at e
    exact e.symm.trans (hr t)
  have hRg : g.eval R = 0 := by
    rw [← hPg, eval_map, eval₂_at_apply, hP0, map_zero]
  have hRc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U c := by
    by_contra hlt
    push Not at hlt
    have hR0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
    have e : (X ^ g.natDegree + ∑ i ∈ Finset.range g.natDegree, C (g.coeff i) * X ^ i).eval R = 0 := by
      rw [← hgm.as_sum]; exact hRg
    rw [hgd, eval_add, eval_pow, eval_X, eval_finsetSum] at e
    have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (R ^ d) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (∑ i ∈ Finset.range d, (C (g.coeff i) * X ^ i).eval R) := by
      rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg]
    have hlt2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (∑ i ∈ Finset.range d, (C (g.coeff i) * X ^ i).eval R) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ d := by
      refine Valuation.map_sum_lt _ (pow_ne_zero _ hR0) fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (g.coeff i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ i ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U c ^ (d - i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ i :=
            mul_le_mul_of_nonneg_right (hcoef i hi') zero_le
        _ < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ (d - i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ i :=
            mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt zero_le (by omega))
              (pow_pos (pos_iff_ne_zero.2 hR0) i)
        _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U R ^ d := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
    rw [← e2, map_pow] at hlt2
    exact lt_irrefl _ hlt2
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.dvd_of_ultraproductValuation_le R c hRc
  refine ⟨y, ?_⟩
  rw [hy, hgdef, scaleRoots_eval_mul, ← hddef] at hRg
  exact (mul_eq_zero.1 hRg).resolve_left (pow_ne_zero _ hc0)

variable (V₁ U) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding : O₁ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.sequenceToUltraproduct V₁ U).comp (Pi.constRingHom ι O₁)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_constEmbedding (a : O₁) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding V₁ U a) = V₁.v a := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_sequenceToUltraproduct_const a

variable (V₁ U) in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation (c : ι → ℕ) (hc : ∀ n, ∀ᶠ t in (U : Filter ι), n ≤ c t) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.UltraproductRing V₁ U) where
  v := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U
  le_one := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one
  eq_zero := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.eq_zero_of_ultraproductValuation_eq_zero
  dvd_of_le x y h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.dvd_of_ultraproductValuation_le x y h
  exists_val r h0 h1 := by
    obtain ⟨a, ha⟩ := V₁.exists_val r h0 h1
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding V₁ U a, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_constEmbedding, ha]⟩
  res_infinite s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_valuation_sub_eq_one_of_finset (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.constEmbedding V₁ U) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation_constEmbedding s
  complete ϖ h0 h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.isAdicComplete_ultraproductRing c hc ϖ h0 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation_v (c : ι → ℕ) (hc : ∀ n, ∀ᶠ t in (U : Filter ι), n ≤ c t) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation V₁ U c hc).v = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductValuation V₁ U := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.monicPolynomialsHaveRoots_ultraproductValuation (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V₁) (c : ι → ℕ) (hc : ∀ n, ∀ᶠ t in (U : Filter ι), n ≤ c t) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.ultraproductPerfectValuation V₁ U c hc) := fun f hf hd => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.exists_root_of_monic_ultraproductRing hAC f hf hd

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UltraproductAmalgamation.AlgebraicClosure
