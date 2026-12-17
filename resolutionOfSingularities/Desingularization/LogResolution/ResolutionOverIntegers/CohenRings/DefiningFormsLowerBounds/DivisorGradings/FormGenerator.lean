import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointUnitsAlgebraMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.StandardChartRatio
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CenteredChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UniformCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.EmbeddingGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.HomogeneousSections
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_div_mem_embeddingGenericPoint : ∃ a, ∀ i, D.S.s i / D.S.s a ∈ D.S.e.η := by
  have h1 : D.S.e.η ∈ projectiveClosure (k := Λ) D.S.s := D.S.isOpenInProjectiveSpace.2.1.1 D.S.e.mem
  obtain ⟨a, q, _, hc⟩ := Set.mem_iUnion.1 h1
  refine ⟨a, fun i => ?_⟩
  rw [hc]; exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_formIdeal_eq_spanIn_not_isUnitIn (X : GenericTorsorPoint D) : ∃ f : D.Hp.K, D.formIdeal X.ξ = spanIn X.ξ {f} ∧ f ∈ nonUnitsIn X.ξ := by
  obtain ⟨a, ha⟩ := exists_div_mem_embeddingGenericPoint (D := D)
  have hP := D.fd.hom ⟨D.j, D.hj⟩
  have hya : ∀ i, ∃ y : D.ym.η, (y : D.S.KY) = D.S.s i / D.S.s a ∧ D.ym.ρ y ∈ D.xm.η :=
    fun i => ⟨⟨_, embeddingGenericPoint_le_genericPoint (ha i)⟩, rfl, residueMap_mem_genericPoint_of_mem (ha i)⟩
  set z := D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP a (PullbackFormIdeal.ratio_mem_domain D.ym hya)) with hz
  have hzx : z ∈ D.xm.η := PullbackFormIdeal.map_dehomogenize_mem D.ym hP hya
  have hat := PullbackFormIdeal.pullbackFormIdeal_eq_span_dehomogenize D.ym hP D.xm.mem hya
  refine ⟨algebraMap D.H.K D.Hp.K z, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · show ((Submodule.span X.ξ _ : Submodule X.ξ D.Hp.K) : Set D.Hp.K) ⊆ _
      refine Submodule.span_le.2 ?_
      rintro _ ⟨g, ⟨R, hR, hdom, hg⟩, rfl⟩
      have hRx : R ≤ D.xm.η := by rw [← X.ξover]; exact hdom.1
      obtain ⟨c, hc⟩ := PullbackFormIdeal.exists_index_residueMap_coordinate_div_mem D.ym hR
      have hatR := PullbackFormIdeal.pullbackFormIdeal_eq_span_dehomogenize D.ym hP hR hc
      have hg' : g ∈ spanIn R {D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c (PullbackFormIdeal.ratio_mem_domain D.ym hc))} := by
        rw [← hatR]; exact hg
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hg'
      have e := PullbackFormIdeal.dehomogenize_eq_ratio_pow_mul D.ym hP (PullbackFormIdeal.ratio_mem_domain D.ym hc) (PullbackFormIdeal.ratio_mem_domain D.ym hya)
      obtain ⟨y, hy, hyR⟩ := hc a
      have hyv : y = ⟨D.S.s a / D.S.s c, PullbackFormIdeal.ratio_mem_domain D.ym hc a⟩ := Subtype.ext hy
      have h2 : (r • D.ym.ρ (PullbackFormIdeal.formQuotientByCoordinatePow D.ym hP c (PullbackFormIdeal.ratio_mem_domain D.ym hc)) : D.H.K) =
          ((r : D.H.K) * D.ym.ρ y ^ D.fd.d) * z := by
        rw [e, map_mul, map_pow, hyv]
        show (r : D.H.K) * _ = _
        ring
      rw [h2, map_mul]
      exact Submodule.smul_mem _ (⟨_, algebraMap_mem_point X (hRx (mul_mem r.2 (pow_mem hyR _)))⟩ : X.ξ)
        (Submodule.mem_span_singleton_self _)
    · show ((Submodule.span X.ξ _ : Submodule X.ξ D.Hp.K) : Set D.Hp.K) ⊆
        ((Submodule.span X.ξ _ : Submodule X.ξ D.Hp.K) : Set D.Hp.K)
      refine Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨z, ⟨D.xm.η, D.xm.mem, ?_, ?_⟩, rfl⟩))
      · rw [X.ξover]; exact NormalAffineChart.dominates_refl _
      · show z ∈ PullbackFormIdeal.pullbackFormIdeal D.ym _ _ D.xm.η
        rw [hat]; exact Submodule.mem_span_singleton_self _
  · refine ⟨algebraMap_mem_point X hzx, fun hU => ?_⟩
    have hUx : IsUnitIn D.xm.η z := by
      refine ⟨hzx, fun h0 => hU.2.1 (by rw [h0, map_zero]), ?_⟩
      have h3 : algebraMap D.H.K D.Hp.K z⁻¹ ∈ X.ξ := by rw [map_inv₀]; exact hU.2.2
      have h4 : z⁻¹ ∈ comapBase (K := D.H.K) X.ξ := h3
      rwa [X.ξover] at h4
    have hFe := AmbientChart.aeval_div_pow_mem_of_forall_div_mem hP D.S.s a D.S.e.η ha
    obtain ⟨hx', hy', hag⟩ := exists_residueMap_comp_eq (D := D) ⟨_, hFe⟩
    have he0 : D.S.e.ρ ⟨_, hFe⟩ = 0 := D.fd.onX ⟨D.j, D.hj⟩ ⟨_, hFe⟩ (Submodule.subset_span ⟨a, ha, rfl⟩)
    have h0 : D.xm.ρ ⟨z, hzx⟩ = 0 := by
      rw [show (⟨z, hzx⟩ : D.xm.η) = ⟨_, hy'⟩ from rfl, hag, he0, map_zero]
    exact (D.xm.ker _).1 h0 hUx

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsFormGenerator (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ExistsFormGeneratorAtGenericPoint Λ p κ red s t φ := fun _ _ X => TorsorPointExtension.exists_formIdeal_eq_spanIn_not_isUnitIn X

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
