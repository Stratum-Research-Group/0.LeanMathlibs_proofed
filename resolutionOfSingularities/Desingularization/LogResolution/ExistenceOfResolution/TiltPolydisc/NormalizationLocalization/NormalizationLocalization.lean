import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterMatchingConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
section
universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt (A₀ : Subalgebra k K) (q : Ideal A₀) : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ q := fun _ hx =>
  Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_normalization (A₀ : Subalgebra k K) : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A₀ := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A₀) (x := (⟨x, hx⟩ : A₀)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.isIntegral_of_le_subalgebra {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  have e : (algebraMap T K).comp (Subalgebra.inclusion h).toRingHom = algebraMap S K :=
    RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map]
  erw [e]
  exact hp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.normalization_le (A₀ R : Subalgebra k K) (h : A₀ ≤ R) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A₀ ≤ R :=
  Algebra.adjoin_le fun x hx => hR x (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.isIntegral_of_le_subalgebra h hx)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.normalLocalizationPoint_of_normalizationFinite (k : Type u) [CommRing k] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalLocalizationIsPoint k := by
  intro L _ _ _ A₀ q hq hfg hfr hnorm
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A₀, (hN hfg hfr).1, ?_⟩
  exact hB.mid ⟨q, hq, rfl⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_normalization A₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.normalization_le A₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt A₀ q) hnorm)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
