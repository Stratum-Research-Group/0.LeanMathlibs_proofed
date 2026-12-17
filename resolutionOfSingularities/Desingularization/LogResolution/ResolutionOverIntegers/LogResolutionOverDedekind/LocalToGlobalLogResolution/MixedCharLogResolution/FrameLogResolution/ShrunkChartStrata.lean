import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StarSubdivisionDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpaceFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ShrunkChartStrata
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {g : K} (hg : g ∈ R) (h : (1 : K) ∈ spanIn R {g}) :
    IsUnitIn R g := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hc' : (c : K) * g = 1 := hc
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hc'
  refine ⟨hg, hg0, ?_⟩
  have hinv : g⁻¹ = (c : K) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hg0]
    exact hc'
  rw [hinv]
  exact c.2

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {g : K} (h : IsUnitIn R g) : (1 : K) ∈ spanIn R {g} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨⟨g⁻¹, h.2.2⟩, ?_⟩
  change g⁻¹ * g = 1
  exact inv_mul_cancel₀ h.2.1

end

section
variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)} {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}

theorem isSncWithDivisors_of_isUnitIn_unitMonomial (hGS : IsGoodChartSpace p F D V) {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {r : ℕ} {e : Fin r → Kˣ}
    {α β : Fin r → ℤ} (hAV : spec A ⊆ V) (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β) :
    ∀ R' ∈ spec A, IsUnitIn R' (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R' := by
  intro R' hR' hu
  have h1 : (1 : K) ∈ pullback F.X F.π R' := by
    rw [(hb R' hR').1]
    exact one_mem_spanIn_of_isUnitIn hu
  rcases (hGS.2.2.2.2 R' (hAV hR')).1.2 with ⟨-, hs⟩ | ⟨A₂, r₂, Q₂, e₂, α₂, β₂, -, hRA₂, -, hb₂, hnu⟩
  · exact hs
  · exfalso
    rw [(hb₂ R' hRA₂).1] at h1
    exact hnu.2 (isUnitIn_of_one_mem_spanIn hnu.1 h1)

theorem one_not_mem_pullback_of_le (hGS : IsGoodChartSpace p F D V) {η R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hηV : η ∈ V)
    (h1 : (1 : K) ∉ pullback F.X F.π η) (hR : R ∈ V) (hRη : R ≤ η) : (1 : K) ∉ pullback F.X F.π R := by
  intro h
  apply h1
  rw [(Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p).gen hGS.2.2.1 (BoundaryIdealCoherence.isCoherentIdeal_pullback_boundaryIdeal hGS) hR hηV hRη]
  exact Submodule.subset_span h

theorem exists_shrunk_chart_with_strata_above (hGS : IsGoodChartSpace p F D V) {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V)
    {A₀ : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}
    (hA₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A₀) (hRA₀ : R ∈ spec A₀) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A₀ Q e α β) (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A₀ e α β)
    (hcs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A₀ Q e) :
    ∃ A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ spec A₀ ∧ spec A ⊆ V ∧
      Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β) ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β ∧ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e ∧
      ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), R₁ ≤ ρ → R ≤ ρ := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVv := hGS.2.2.1
  have hFfin : {ρ | ρ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ∧ ¬ R ≤ ρ}.Finite :=
    (strata_finite_of_isGoodChartSpace p K F D V hGS).subset fun ρ hρ => hρ.1
  have hUo := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart.isOpenSubspace_setOf_not_le_finite hI hVr hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨f, hfA, hfR, hfU⟩ := hVr.basis hUo ⟨hR, fun ρ hρ h => hρ.2 h⟩ hA₀ hRA₀
  obtain ⟨hch, hsub, hT, hb', hcs'⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricAdicChartLocalization.toricAdicChart_away hA₀ T hb hfA hfR.2.1
  have hRf : R ∈ spec (away A₀ f) := by
    rw [(hB.away_chart hA₀ hfA hfR.2.1).2]
    exact ⟨hRA₀, hfR⟩
  refine ⟨away A₀ f, hch, hRf, hsub, fun x hx => (hfU hx).1, hT, hb', hcs' R hRf hcs, ?_⟩
  intro R₁ hR₁ ρ hρ hle
  by_contra hn
  exact (hfU hR₁).2 ρ ⟨hρ, hn⟩ hle

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ShrunkChartStrata

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ShrunkChartStrata
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem isCoherentBoundaryIdeal : IsCoherentBoundaryIdeal.{u} p := by
  intro K _ _ _ F nD D V h
  exact BoundaryIdealCoherence.isCoherentIdeal_boundaryIdealWithDivisors h

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
