import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GaussPointAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase {R' : Subalgebra k K'} {f : K} : f ∈ comapBase (K := K) R' ↔ algebraMap K K' f ∈ R' := by
  change (IsScalarTower.toAlgHom k K K') f ∈ R' ↔ _
  rw [IsScalarTower.coe_toAlgHom']

theorem comapBase_self (R : Subalgebra k K) : comapBase (K := K) (K' := K) R = R :=
  Subalgebra.ext fun _ => Iff.rfl

theorem restrictsTo_self (w : LocalSeminorm k K) : LocalSeminorm.RestrictsTo (K := K) (K' := K) w w :=
  ⟨(comapBase_self w.R).symm, fun _ => rfl⟩

theorem isCenteredAt_restrict_comapBase (u : LocalSeminorm k K') (R' : Subalgebra k K') (hc : u.IsCentredAt R') :
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrict (K := K) u).IsCentredAt (comapBase (K := K) R') := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · exact (mem_comapBase (K := K)).2 (hc.1 ((mem_comapBase (K := K)).1 hf))
  · have hf' := (mem_comapBase (K := K)).1 hf
    have h := hc.2 _ hf'
    refine ⟨h.1, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.isUnitIn_comapBase_iff]
    exact h.2

theorem restrict_eq_of_restrictsTo (w' : LocalSeminorm k K') (w : LocalSeminorm k K) (h : w'.RestrictsTo w) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrict (K := K) w' = w := by
  obtain ⟨h1, h2⟩ := h
  cases w
  simp only [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrict, LocalSeminorm.mk.injEq]
  exact ⟨h1.symm, funext fun f => (h2 f).symm⟩

theorem eq_of_toFun_eq_on_chart {g g' : LocalSeminorm k K} (hg : g.R = ⊤) (hg' : g'.R = ⊤) {A : Subalgebra k K} (hA : IsNormalAffineChart A)
    (h : ∀ f ∈ A, g.v f = g'.v f) : g = g' := by
  refine GaussPointExistence.localSeminorm_ext (hg.trans hg'.symm) fun x => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  rw [GaussPointExistence.toFun_div_of_point_eq_top hg hb0, GaussPointExistence.toFun_div_of_point_eq_top hg' hb0, h a ha, h b hb]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction
