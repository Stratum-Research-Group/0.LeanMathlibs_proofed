import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianNormUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantSubstitution
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetSubstitution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPowerSeries
universe u w w' w''

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n n' n'' : ℕ} {S : Type w} {S' : Type w'} {S'' : Type w''} [CommRing S] [CommRing S'] [CommRing S'']

theorem toRingHom_coord_pow {C' : LogChart n' S'} {C'' : LogChart n'' S''} (M : LogChartHom p C' C'') (l : Fin n') (e : ℕ)
    (he : e ≠ 0 → l ∈ C'.xs) :
    M.Φ (C'.coord l) ^ e = (∏ m, C''.coord m ^ (e * M.a l m)) * M.u l ^ e := by
  by_cases h0 : e = 0
  · subst h0; simp
  rw [M.hx l (he h0), mul_pow, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun m _ => by rw [← pow_mul, mul_comm]

noncomputable def comp {C : LogChart n S} {C' : LogChart n' S'} {C'' : LogChart n'' S''} (L : LogChartHom p C C')
    (M : LogChartHom p C' C'') : LogChartHom p C C'' where
  Φ := M.Φ.comp L.Φ
  a := fun i m => ∑ l, L.a i l * M.a l m
  a_zero := fun i m hm => Finset.sum_eq_zero fun l _ => by
    by_cases hl : l ∈ C'.xs
    · rw [M.a_zero l m hm, mul_zero]
    · rw [L.a_zero i l hl, zero_mul]
  u := fun i => (∏ l, M.u l ^ L.a i l) * M.Φ (L.u i)
  u_unit := fun i => (IsUnit.mul (isUnit_iff_exists_inv.mpr (by
      refine ⟨∏ l, (M.u_unit l).unit⁻¹.1 ^ L.a i l, ?_⟩
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun l _ => by rw [← mul_pow, IsUnit.mul_val_inv, one_pow])))
    ((L.u_unit i).map M.Φ)
  hx := fun i hi => by
    rw [RingHom.comp_apply, L.hx i hi, map_mul, map_prod]
    simp only [map_pow]
    rw [Finset.prod_congr rfl fun l _ => toRingHom_coord_pow M l (L.a i l) fun h => by
      by_contra hl; exact h (L.a_zero i l hl)]
    rw [Finset.prod_mul_distrib, Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum]
    ring
  v := M.Φ L.v * M.v
  v_unit := (L.v_unit.map M.Φ).mul M.v_unit
  map_relation := by rw [RingHom.comp_apply, L.map_relation, map_mul, M.map_relation]; ring
  wπ := M.Φ L.wπ * M.wπ
  wπ_unit := (L.wπ_unit.map M.Φ).mul M.wπ_unit
  hπ := by rw [RingHom.comp_apply, L.hπ, map_mul, M.hπ]; ring

theorem comp_toRingHom {C : LogChart n S} {C' : LogChart n' S'} {C'' : LogChart n'' S''} (L : LogChartHom p C C')
    (M : LogChartHom p C' C'') : (comp L M).Φ = M.Φ.comp L.Φ := rfl

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianDetSubstitution
