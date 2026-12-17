import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadicalInSpanIn
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BoundaryMonoidUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.isUnitIn_of_mem_boundaryMonoid (hM : ModelProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {x : Subalgebra Λ D.Hp.K} (hx : x ∈ D.blowupSpace) (hxη : x ≤ P.η)
    {m : D.Hp.K} (hm : m ∈ boundaryMonoid (pullback D.Hp.F.X D.Hp.F.π) x) : IsUnitIn P.η m := by
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  obtain ⟨hV, -, -, hQ, -, hiff⟩ := hM.var hmod
  have hidl := hQ.1
  obtain ⟨hξV, hξ1⟩ := (hiff P.ξ).2 ⟨P.ξmem, P.ξoff⟩
  have hηξ : P.η ∈ spec P.ξ := mem_spec_of_le hV hξV P.ηmem P.ξη
  obtain ⟨A', hA', hξA', hA'V⟩ := exists_isNormalAffineChart_mem_spec hV hξV
  obtain ⟨S', -, -, -, hS'⟩ := hidl A' hA' hA'V
  have h1η : (1 : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π P.η := by
    rw [hS' _ (NormalAffineChart.mem_spec_trans hξA' hηξ)]
    rw [hS' _ hξA'] at hξ1
    exact mem_spanIn_of_le P.ξη hξ1
  have hspec : P.η ∈ spec x := mem_spec_of_le hV hx P.ηmem hxη
  obtain ⟨A, hA, hxA, hAV⟩ := exists_isNormalAffineChart_mem_spec hV hx
  obtain ⟨S, -, hSA, -, hS⟩ := hidl A hA hAV
  have hηA := NormalAffineChart.mem_spec_trans hxA hspec
  rw [hS _ hηA] at h1η
  have hηloc : IsLocalSubalgebra P.η := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint (isChartPoint_of_mem hV P.ηmem)).1
  obtain ⟨s, hsS, hsu⟩ : ∃ s ∈ S, IsUnitIn P.η s := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ nonUnitsIn P.η := fun s hs => ⟨NormalAffineChart.le_of_mem_spec hηA (hSA hs), hno s hs⟩
    have h2 : (1 : D.Hp.K) ∈ spanIn P.η (nonUnitsIn P.η) := Submodule.span_mono hsub h1η
    rw [NormalAffineChart.spanIn_nonUnitsIn_eq hηloc] at h2
    exact h2.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  have hsx : s ∈ pullback D.Hp.F.X D.Hp.F.π x := by
    rw [hS _ hxA]
    exact Submodule.subset_span hsS
  obtain ⟨-, n, hn⟩ := hm.2.2 hsx
  obtain ⟨w, hw, hwe⟩ := mem_spanIn_singleton_iff.1 hn
  have hu : IsUnitIn P.η (m * w) := by
    rw [mul_comm, ← hwe]
    exact isUnitIn_pow hsu n
  exact NormalAffineChart.IsUnitIn.of_mul_left hu (hxη hm.1) (hxη hw)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.not_isUnitIn_of_pullback_formIdeal_eq_spanIn (hM : ModelProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D)
    (hVan : ∀ R ∈ D.Hp.F.X, R ≤ P.η → D.formIdeal R ⊆ nonUnitsIn P.η) {x : Subalgebra Λ D.Hp.K} (hxη : x ≤ P.η)
    {m f' : D.Hp.K} (hmu : IsUnitIn P.η m) (hgen : pullback D.Hp.F.X D.formIdeal x = spanIn x {m * f'}) : ¬ IsUnitIn P.η f' := by
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  have hV := (hM.var hmod).1
  have hηloc : IsLocalSubalgebra P.η := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint (isChartPoint_of_mem hV P.ηmem)).1
  have hmf : m * f' ∈ pullback D.Hp.F.X D.formIdeal x := by
    rw [hgen]
    exact Submodule.subset_span rfl
  have hgens : {z | ∃ R ∈ D.Hp.F.X, Dominates x R ∧ z ∈ D.formIdeal R} ⊆ nonUnitsIn P.η := by
    rintro z ⟨R0, hR0, hd, hz⟩
    exact hVan R0 hR0 (hd.1.trans hxη) hz
  have h2 : m * f' ∈ spanIn P.η (nonUnitsIn P.η) := Submodule.span_mono hgens (mem_spanIn_of_le hxη hmf)
  rw [NormalAffineChart.spanIn_nonUnitsIn_eq hηloc] at h2
  intro hf'u
  exact h2.2 (NormalAffineChart.IsUnitIn.mul hmu hf'u)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
