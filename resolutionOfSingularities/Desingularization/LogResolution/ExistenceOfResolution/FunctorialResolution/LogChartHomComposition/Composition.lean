import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.logChartHomComp {n n' n'' : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
    {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n'' S''} (L₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (L₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C'') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'' where
  Φ := L₂.Φ.comp L₁.Φ
  a := fun i k => ∑ l, L₁.a i l * L₂.a l k
  a_zero := by
    intro i k hk
    exact Finset.sum_eq_zero fun l _ => by rw [L₂.a_zero l k hk, mul_zero]
  u := fun i => (∏ l, L₂.u l ^ L₁.a i l) * L₂.Φ (L₁.u i)
  u_unit := fun i => IsUnit.mul (IsUnit.prod_univ_iff.mpr fun l => (L₂.u_unit l).pow _) ((L₁.u_unit i).map L₂.Φ)
  hx := by
    intro i hi
    have key : ∀ l, L₂.Φ (C'.coord l) ^ L₁.a i l =
        (∏ k, C''.coord k ^ L₂.a l k) ^ L₁.a i l * L₂.u l ^ L₁.a i l := by
      intro l
      by_cases hl : l ∈ C'.xs
      · rw [L₂.hx l hl, mul_pow]
      · rw [L₁.a_zero i l hl]; simp
    have hprod : (∏ l, (∏ k, C''.coord k ^ L₂.a l k) ^ L₁.a i l) = ∏ k, C''.coord k ^ ∑ l, L₁.a i l * L₂.a l k := by
      simp_rw [← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [RingHom.comp_apply, L₁.hx i hi, map_mul, map_prod]
    simp_rw [map_pow, key, Finset.prod_mul_distrib]
    rw [hprod, mul_assoc]
  v := L₂.Φ L₁.v * L₂.v
  v_unit := ((L₁.v_unit).map L₂.Φ).mul L₂.v_unit
  map_relation := by
    rw [RingHom.comp_apply, L₁.map_relation, map_mul, L₂.map_relation]; ring
  wπ := L₂.wπ * L₂.Φ L₁.wπ
  wπ_unit := L₂.wπ_unit.mul ((L₁.wπ_unit).map L₂.Φ)
  hπ := by
    rw [RingHom.comp_apply, L₁.hπ, map_mul, L₂.hπ]; ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogChartHomComposition.Composition
