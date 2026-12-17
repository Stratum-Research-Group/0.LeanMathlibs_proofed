import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AlgClosedOfDivisible
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerNormDefs

open Set Polynomial

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries.SphericallyCompleteField in
theorem isAlgClosedOfIsAlgClosed_of_divisible (hd : IsAlgClosedOfSphericallyCompleteDivisible.{u}) (h2 : SphericallyCompleteOfField.{u}) (hu : IsUltrametricDistOfField.{u}) (hres : ResidueCoeffZeroRingHom.{u})
    (hn : TeichmullerNormProperties.ExistsNormEq.{u}) (hC : TeichmullerNormProperties.NormTeichmullerLeOne.{u}) : IsAlgClosedOfIsAlgClosed.{u} := by
  intro p _ e he κ _ _ _ _ _
  have hU : IsUltrametricDist (TeichmullerSeries p e κ) := hu p e he κ
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hres p e he κ
  refine isAlgClosedOfSphericallyCompleteNormSurjective_of_divisible hd (TeichmullerSeries p e κ) (h2 p e he κ) (hn p e he κ) ?_
  intro f hm hdeg hf
  let res : closedUnitBall (TeichmullerSeries p e κ) →+* κ :=
    { toFun := fun x => x.1.coeff 0
      map_one' := hr3
      map_mul' := fun x y => (hr1 x.1 y.1 x.2 y.2).2
      map_zero' := (hr2 0 (by simp)).2 (by simp)
      map_add' := fun x y => (hr1 x.1 y.1 x.2 y.2).1 }
  have hs : (↑f.coeffs : Set (TeichmullerSeries p e κ)) ⊆ closedUnitBall (TeichmullerSeries p e κ) := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 (Finset.mem_coe.1 hc)
    exact hf n
  have hgm : (f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs).Monic := (monic_toSubring f _ hs).2 hm
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root ((f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs).map res) (by
    rw [degree_eq_natDegree (hgm.map res).ne_zero, hgm.natDegree_map, natDegree_toSubring]
    exact_mod_cast hdeg.ne')
  let x' : closedUnitBall (TeichmullerSeries p e κ) := ⟨teichmuller a, hC p e he κ a⟩
  have hx' : res x' = a := hr4 a
  have h0 : res ((f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs).eval x') = 0 := by
    rw [← eval₂_at_apply, hx', ← eval_map]; exact ha
  have h1 : (((f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs).eval x' : closedUnitBall (TeichmullerSeries p e κ)) : TeichmullerSeries p e κ) =
      f.eval (teichmuller a) := by
    have := eval₂_at_apply (p := f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs) (closedUnitBall (TeichmullerSeries p e κ)).subtype x'
    rw [← eval_map, map_toSubring] at this
    exact this.symm
  refine ⟨teichmuller a, hC p e he κ a, ?_⟩
  rw [← h1]
  exact (hr2 _ ((f.toSubring (closedUnitBall (TeichmullerSeries p e κ)) hs).eval x').2).1 h0

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
