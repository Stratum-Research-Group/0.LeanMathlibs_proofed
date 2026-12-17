import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousSummandBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSupIndependence
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.principalIdeal (x : K) : IdealSheaf k K := fun R => spanIn R {x}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.invariant_bot {j} (G : TorusGrading k K j) : G.IsHomogeneous (⊥ : Subalgebra k K) := by
  intro y hy
  have hy' : y ∈ (⊥ : Subalgebra k K) := hy
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hy'
  have h0 : algebraMap k K c ∈ G.pc 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (G.pc 0).smul_mem c G.one
  exact Submodule.mem_iSup_of_mem (0 : Fin j → ℤ) (Submodule.mem_inf.mpr ⟨h0, hy⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.adjoin_bot_union_singleton (x : K) :
    Algebra.adjoin k (((⊥ : Subalgebra k K) : Set K) ∪ {x}) = Algebra.adjoin k {x} := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    exact Set.union_subset
      (fun y hy => (bot_le : (⊥ : Subalgebra k K) ≤ Algebra.adjoin k {x}) hy)
      Algebra.subset_adjoin
  · exact Algebra.adjoin_mono Set.subset_union_right

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.v_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).mpr (fun h => h.2.1 rfl)
end

section
variable {k : Type u} [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.isOpenSubspace_setOf_adjoin_le_of_homogeneous (hg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) (x : K) (hx : IsHomogeneous F.G x) :
    IsOpenSubspace {R ∈ F.X | Algebra.adjoin k {x} ≤ R} F.X ∧ F.G.IsCoveredByHomogeneousCharts {R ∈ F.X | Algebra.adjoin k {x} ≤ R} := by
  have hA : F.G.IsHomogeneous (Algebra.adjoin k {x}) := by
    rw [← adjoin_bot_union_singleton]
    exact hg.adjoin (invariant_bot F.G) (fun f hf => by rw [Set.mem_singleton_iff.mp hf]; exact hx)
  have hfg : (Algebra.adjoin k {x}).FG := ⟨{x}, by simp⟩
  exact ⟨(hv.above F.var hfg).1, (hv.above F.var hfg).2 F.G F.inv hA⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.homogeneousIdeal_of_chartAxioms (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hg : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k) (hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hi : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExtensionByClosure k) (hp : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k)
    (hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) : ExistsAdmissibleIdealNormEqMaxHomogeneous k := by
  intro K _ _ _ j F R hR x hxR hxd m hm0
  by_cases hx0 : x = 0
  · subst hx0
    have hQ := (hm.self F).2
    have hopen : IsOpenSubspace F.X F.X := ⟨subset_rfl, fun R' hR' => hv.pt F.var hR'⟩
    refine ⟨idealPow F.π m, (hm.qops (hm.self F).1 hopen hQ hQ).2.2.1 m, fun w hw => ?_⟩
    have hops := hp.norm_ops F.var F.idl F.idl ⟨R, hR, hw⟩
    rw [hops.2.2.1 m, v_zero w]
    exact (max_eq_right (pow_nonneg hops.2.2.2.2.1 m)).symm
  have hxh : IsHomogeneous F.G x := hxd
  obtain ⟨hVo, hVinv⟩ := isOpenSubspace_setOf_adjoin_le_of_homogeneous hg hv F x hxh
  set V : PointSpace k K := {R' ∈ F.X | Algebra.adjoin k {x} ≤ R'} with hVdef
  have hRV : R ∈ V := ⟨hR, by rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]; exact hxR⟩
  have hVX : V ⊆ F.X := fun R' h => h.1
  have hVvar : IsNormalVariety V := hv.openVar K V F.X F.var hVo ⟨R, hRV⟩
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R' h => hVo.2 R' h⟩
  have hxA : ∀ A : Subalgebra k K, spec A ⊆ V → x ∈ A := fun A hA =>
    hb.mem_local.mpr (fun R' hR' => (Algebra.adjoin_le_iff.mp (hA hR').2) (Set.mem_singleton x))
  have hxI : IsCoherentIdeal V (principalIdeal x) := hi.loc (fun R' hR' => by
    obtain ⟨A, hA, hRA, hAV⟩ := hVo.2 R' hR'
    exact ⟨A, {x}, hA, hRA, ⟨Set.singleton_subset_iff.mpr (hxA A hAV), fun _ _ => rfl⟩,
      x, Set.mem_singleton x, hx0⟩)
  have hxIinv : F.G.IsHomogeneousIdeal V (principalIdeal x) := hi.inv_loc (fun R' hR' => by
    obtain ⟨A, hA, hAi, hRA, hAV⟩ := hVinv R' hR'
    exact ⟨A, {x}, hA, hAi, hRA, ⟨Set.singleton_subset_iff.mpr (hxA A hAV), fun _ _ => rfl⟩,
      fun f hf => by rw [Set.mem_singleton_iff.mp hf]; exact hxh⟩)
  have hπV : IsCoherentIdeal V F.π := fun A hA hAV => F.idl A hA (hAV.trans hVX)
  have hπVi : F.G.IsHomogeneousIdeal V F.π := fun A hA hAi hAV => F.πinv A hA hAi (hAV.trans hVX)
  have hπVc : IsCosupportedIn V F.π (pullback F.X F.π) := fun R' hR' => (hm.self F).2.2.2 R' (hVX hR')
  have hP : IsCoherentIdeal V (idealPow F.π m) := (hi.ops hπV hπV).2.2.1 m
  have hJ : IsCoherentIdeal V (idealAdd (principalIdeal x) (idealPow F.π m)) := (hi.ops hxI hP).2.1
  have hPi : F.G.IsHomogeneousIdeal V (idealPow F.π m) := (hi.ops_inv hπV hπVi hπVi).2.2.1 m
  have hJi : F.G.IsHomogeneousIdeal V (idealAdd (principalIdeal x) (idealPow F.π m)) := (hi.ops_inv hxI hxIinv hPi).2.1
  have hPc : IsCosupportedIn V (idealPow F.π m) (pullback F.X F.π) := (hi.ops_cos hVV hπV hπV hπVc).2.2.2.1 m
  have hJc : IsCosupportedIn V (idealAdd (principalIdeal x) (idealPow F.π m)) (pullback F.X F.π) :=
    (hi.ops_cos hVV hP hxI hPc).2.2.1
  obtain ⟨hC1, hC2, hC3, hC4⟩ := hc F.var hVvar hJ
  refine ⟨extendByClosure V (idealAdd (principalIdeal x) (idealPow F.π m)), ⟨hC1, hC4 F.G F.inv hVinv hJi, ?_⟩, fun w hw => ?_⟩
  · have h := hC3 F.π F.idl hJc
    intro R' hR'
    rw [hi.pull_self F.var F.idl hR']
    exact h R' hR'
  · have hwV : ∃ R' ∈ V, w.IsCentredAt R' := ⟨R, hRV, hw⟩
    have e1 : idealNorm F.X (extendByClosure V (idealAdd (principalIdeal x) (idealPow F.π m))) w
        = idealNorm V (extendByClosure V (idealAdd (principalIdeal x) (idealPow F.π m))) w := (hp.norm_res F.var hVX hwV).symm
    have e2 : idealNorm V (extendByClosure V (idealAdd (principalIdeal x) (idealPow F.π m))) w
        = idealNorm V (idealAdd (principalIdeal x) (idealPow F.π m)) w := by
      unfold idealNorm
      congr 1
      ext t
      constructor
      · rintro ⟨R', hR', hc', f, hf, rfl⟩
        exact ⟨R', hR', hc', f, by rw [← hC2 R' hR']; exact hf, rfl⟩
      · rintro ⟨R', hR', hc', f, hf, rfl⟩
        exact ⟨R', hR', hc', f, by rw [hC2 R' hR']; exact hf, rfl⟩
    have hn := hp.norm_ops hVvar hxI hP hwV
    have hnπ := hp.norm_ops hVvar hπV hπV hwV
    have e4 : idealNorm V F.π w = idealNorm F.X F.π w := hp.norm_res F.var hVX hwV
    have e5 : idealNorm V (principalIdeal x) w = w.v x := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := hp.norm hVvar hRV hw (Set.finite_singleton x)
        (Set.singleton_nonempty x)
        (Set.singleton_subset_iff.mpr hxR) (show principalIdeal x R = spanIn R {x} from rfl)
      rw [hgv, Set.mem_singleton_iff.mp hg]
    rw [e1, e2, hn.2.1, hnπ.2.2.1 m, e4, e5]
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart.homogeneousIdeal_of_frobeniusLiftBase (k : Type u) [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e m : ℕ} {s : Fin e → k} {t : Fin m → k} {φ : k →+* k} (hB : FrobeniusLiftBase k p κ red s t φ) (hFN : FiniteNormalization k) : ExistsAdmissibleIdealNormEqMaxHomogeneous k :=
  homogeneousIdeal_of_chartAxioms (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) (BlowupFoundationsOfFrobeniusLift.gradingProperties k hB) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hB) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hB) (BlowupFoundationsOfFrobeniusLift.extensionByClosure k hB)
    (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hB) (BlowupFoundationsOfFrobeniusLift.modelProperties k hB hFN)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousIdealOfChart
