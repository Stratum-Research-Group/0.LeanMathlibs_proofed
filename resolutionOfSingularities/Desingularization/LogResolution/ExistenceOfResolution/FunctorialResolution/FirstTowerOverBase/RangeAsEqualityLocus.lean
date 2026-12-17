import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.UntiltIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeAsEqualityLocus
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeIsEqualityLocus (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) : Prop :=
  ∀ x : (U.T1.level κ.L).2.V, x ∈ Set.range U.ι.base ↔ ∃ W : (U.T1.level κ.L).2.V.affineOpens, x ∈ W.1 ∧
    ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).ideal W = ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase).ideal W

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_parameterIdeal_eq_span (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (W0 : (U.T1.level κ.L).2.V.affineOpens) :
    ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase).ideal W0 = Ideal.span
      {((U.T1.level κ.L).2.V.presheaf.map (homOfLE le_top).op (U.firstTowerToBase.appTop Er.boundaryFunction)) ^ (κ.N - 1)} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal, map_pow, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.param_pow_mem_comap_ideal (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (W0 : (U.T1.level κ.L).2.V.affineOpens) :
    ((U.T1.level κ.L).2.V.presheaf.map (homOfLE le_top).op (U.firstTowerToBase.appTop Er.boundaryFunction)) ^ (κ.N - 1) ∈
      ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).ideal W0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply]
  apply Ideal.mem_sup_right
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_parameterIdeal_eq_span]
  exact Ideal.subset_span rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.mem_range_of_mem_basicOpen (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeIsEqualityLocus U) (x : (U.T1.level κ.L).2.V)
    (W0 : (U.T1.level κ.L).2.V.affineOpens) (f a : Γ((U.T1.level κ.L).2.V, W0.1))
    (hW0 : ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).ideal W0 = Ideal.span {f})
    (ha : a * f = ((U.T1.level κ.L).2.V.presheaf.map (homOfLE le_top).op (U.firstTowerToBase.appTop Er.boundaryFunction)) ^ (κ.N - 1))
    (hxa : x ∈ (U.T1.level κ.L).2.V.basicOpen a) : x ∈ Set.range U.ι.base := by
  rw [hR]
  have hle : (U.T1.level κ.L).2.V.affineBasicOpen a ≤ W0 := (U.T1.level κ.L).2.V.affineBasicOpen_le a
  refine ⟨(U.T1.level κ.L).2.V.affineBasicOpen a, hxa, ?_⟩
  rw [← Scheme.IdealSheafData.map_ideal ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase) hle, hW0,
    ← Scheme.IdealSheafData.map_ideal ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase) hle, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.comap_parameterIdeal_eq_span, ← ha, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, map_mul]
  have hu : IsUnit (((U.T1.level κ.L).2.V.presheaf.map (homOfLE hle).op).hom a) :=
    (U.T1.level κ.L).2.V.toRingedSpace.isUnit_res_basicOpen a
  exact (Ideal.span_singleton_mul_left_unit hu _).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.basicOpen_le_pow {X : Scheme.{u}} {W : X.Opens} (t : Γ(X, W)) (n : ℕ) :
    X.basicOpen t ≤ X.basicOpen (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, Scheme.basicOpen_of_isUnit _ isUnit_one]; exact X.basicOpen_le t
  | succ n ih => rw [pow_succ, Scheme.basicOpen_mul]; exact le_inf ih le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.mem_range_of_not_mem_boundary (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeIsEqualityLocus U) (hEC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase))
    (x : (U.T1.level κ.L).2.V)
    (hx : x ∉ (((Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction})).comap U.firstTowerToBase).support :
      Set (U.T1.level κ.L).2.V)) : x ∈ Set.range U.ι.base := by
  obtain ⟨W0, f, hxW0, -, hW0⟩ := hEC x
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hW0 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.param_pow_mem_comap_ideal U W0)
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.mem_range_of_mem_basicOpen U hR x W0 f a hW0 ha ?_
  by_contra hxa
  apply hx
  refine (Scheme.IdealSheafData.mem_support_iff_of_mem (U := W0) hxW0).mpr ?_
  rw [Scheme.mem_zeroLocus_iff]
  intro g hg hxg
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_span_singleton_ideal] at hg
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
  rw [Scheme.basicOpen_mul] at hxg
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.basicOpen_le_pow _ (κ.N - 1) hxg.2
  rw [← ha, Scheme.basicOpen_mul] at h1
  exact hxa h1.1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.RangeAsEqualityLocus
