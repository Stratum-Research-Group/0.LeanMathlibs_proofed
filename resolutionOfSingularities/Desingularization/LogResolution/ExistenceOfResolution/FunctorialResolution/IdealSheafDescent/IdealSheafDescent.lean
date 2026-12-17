import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.KernelBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.IdealSheafDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.comap_finset_inf {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] {ι : Type} (s : Finset ι)
    (M : ι → Y.IdealSheafData) : (s.inf M).comap g = s.inf (fun i => (M i).comap g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Scheme.IdealSheafData.comap_top]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.inf_insert, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_inf_flat Y X g (M a) (s.inf M), ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.mul_le_inf' {X : Scheme.{u}} (I J : X.IdealSheafData) : I * J ≤ I ⊓ J :=
  Scheme.IdealSheafData.le_def.2 fun U => by
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
    exact Ideal.mul_le_inf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.support_finset_inf_subset {X : Scheme.{u}} {ι : Type} (s : Finset ι) (M : ι → X.IdealSheafData) :
    ((s.inf M).support : Set X) ⊆ ⋃ i ∈ s, ((M i).support : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro x hx
    rw [Finset.inf_insert] at hx
    have h1 : x ∈ ((M a * s.inf M).support : Set X) :=
      Scheme.IdealSheafData.support_antitone (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.mul_le_inf' _ _) hx
    rw [Scheme.IdealSheafData.support_mul] at h1
    rcases h1 with h1 | h1
    · exact Set.mem_biUnion (Finset.mem_insert_self a s) h1
    · obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.1 (ih h1)
      exact Set.mem_biUnion (Finset.mem_insert_of_mem hi) hx'

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_ideal_sheaf_descent_along_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.CenterIdealDescends.{u} p := by
  intro XX π ch Jd hsupp hcomp
  classical
  let J : ∀ k, (ch.E k).I.subscheme.IdealSheafData := fun k => (Jd k).comap (ch.E k).I.subschemeι
  let M : Fin ch.n → XX.IdealSheafData := fun k => (J k).map (ch.ι k)
  refine ⟨Finset.univ.inf M, fun k => ?_, ?_⟩
  · have := ch.flat k
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.comap_finset_inf]
    apply le_antisymm
    · exact (Finset.inf_le (Finset.mem_univ k)).trans
        ((Scheme.IdealSheafData.map_gc (ch.ι k)).l_u_le _)
    · refine Finset.le_inf fun l _ => ?_
      have := ch.quasiCompact l
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback (IsPullback.of_hasPullback (ch.ι k) (ch.ι l)).flip (J l)
      change ((J l).comap (pullback.snd _ _)).map (pullback.fst _ _) =
        ((J l).map (ch.ι l)).comap (ch.ι k) at h
      show J k ≤ ((J l).map (ch.ι l)).comap (ch.ι k)
      rw [← h]
      have e : (J l).comap (pullback.snd (ch.ι k) (ch.ι l)) =
          (J k).comap (pullback.fst (ch.ι k) (ch.ι l)) := by
        simp only [J, ← Scheme.IdealSheafData.comap_comp]
        exact (hcomp k l).symm
      rw [e]
      exact (Scheme.IdealSheafData.map_gc (pullback.fst (ch.ι k) (ch.ι l))).le_u_l _
  · intro x hx
    obtain ⟨k, -, hk⟩ := Set.mem_iUnion₂.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.support_finset_inf_subset _ _ hx)
    have := ch.quasiCompact k
    have hk' : x ∈ closure ((ch.ι k) '' ((J k).support : Set _)) := by
      simpa [M, Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure] using hk
    have hsub : (ch.ι k) '' ((J k).support : Set _) ⊆
        (π.support : Set XX) \ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' : (ch.E k).I.subschemeι y ∈ ((Jd k).support : Set (ch.E k).EE) := by
        simpa [J, Scheme.IdealSheafData.support_comap] using hy
      refine ⟨(ch.mem_support_iff k y).2 (hsupp k hy'), fun hv => ?_⟩
      have h0 := ch.range_disjoint_fiber k
      exact (Set.eq_empty_iff_forall_notMem.1 h0) _ ⟨⟨y, rfl⟩, hv⟩
    exact closure_minimal hsub ch.isClosed_support_diff hk'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealSheafDescent.IdealSheafDescent
