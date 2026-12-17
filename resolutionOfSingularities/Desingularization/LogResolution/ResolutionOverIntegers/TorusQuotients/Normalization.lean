import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupSequences
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogBlowupSequence
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem normalization_mono {A A' : Subalgebra k K} (h : A ≤ A') : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A' :=
  Algebra.adjoin_le fun x hx => Algebra.subset_adjoin
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl) hx)

theorem normalization_le_of_isNormal {A S : Subalgebra k K} (h : A ≤ S) (hn : IsNormal S) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ≤ S :=
  Algebra.adjoin_le fun x hx => hn x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl) hx)

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem mem_normalizedBlowup_normalizedBlowup_of_dominates (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hi : IdealSheafProperties k) (hv : VarietyProperties k) (hn : NormalizedBlowupProperties k) {X : PointSpace k K} (hX : IsNormalVariety X)
    {I m : IdealSheaf k K} (hI : IsCoherentIdeal X I) (hm : IsCoherentIdeal X m) {R₀ R R' : Subalgebra k K} (h0 : R₀ ∈ X) (hR : R ∈ normalizedBlowup X I)
    (hRR0 : Dominates R R₀) (hR' : R' ∈ normalizedBlowup X m) (hdom : Dominates R' R) : R' ∈ normalizedBlowup (normalizedBlowup X I) (pullback X m) := by
  have hVv := (hn.var hX hI).1
  have hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup X I) X := (hn.var hX hI).2.1.1
  have hmV : IsCoherentIdeal (normalizedBlowup X I) (pullback X m) := (hi.pull_idl hX (isOpenSubspace_self hVv) hov hm).1
  obtain ⟨s, hs, s0, hsp⟩ := (hn.at_pt hX hm h0 (spanIn_eq_self (isOpenSubspace_self hX) hm h0).symm).1 ⟨hR', hRR0.1.trans hdom.1⟩
  have hn' : IsNormal R' := (hb.pt (isChartPoint_of_isNormalVariety (hn.var hX hm).1 hR')).2.1
  have l1 : normalizedBlowupChart R₀ (m R₀) s ≤ R' := NormalizedBlowupCalculus.le_of_mem_spec hb hsp
  have l2 : normalizedBlowupChart R₀ (m R₀) s ≤ normalizedBlowupChart R (m R₀) s :=
    normalization_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ hRR0.1))
  have l3 : normalizedBlowupChart R (m R₀) s ≤ R' := by
    refine normalization_le_of_isNormal (Algebra.adjoin_le ?_) hn'
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hdom.1 hx
    · exact l1 (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have e : pullback X m R = spanIn R (m R₀) := hi.pull_at hX h0 (hb.pt (isChartPoint_of_isNormalVariety hVv hR)).1 hRR0
  exact ((hn.at_pt hVv hmV hR e).2 ⟨s, hs, s0, hb.mid hsp l2 l3⟩).1
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialAtPoint
