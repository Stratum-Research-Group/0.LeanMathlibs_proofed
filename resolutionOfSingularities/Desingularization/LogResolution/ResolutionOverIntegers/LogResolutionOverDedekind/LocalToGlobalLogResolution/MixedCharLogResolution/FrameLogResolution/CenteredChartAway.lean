import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricAdicChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricAdicChartLocalization

variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem toricAdicChart_away {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ} {p : ℕ} [Fact p.Prime] {s : K}
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β)
    (hb : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) (hs : s ∈ A)
    (hs0 : s ≠ 0) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A s) ∧ spec (away A s) ⊆ spec A ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p (away A s) Q e α β) ∧
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D (away A s) e α β ∧
      ∀ R ∈ spec (away A s), Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R (away A s) Q e := by
  obtain ⟨hch, hspec⟩ := (chartAxioms_of_isNoetherianRing k).away_chart hA hs hs0
  have hsub : spec (away A s) ⊆ spec A := fun R hR => by rw [hspec] at hR; exact hR.1
  refine ⟨hch, hsub, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences.nonempty_toricAdicChart_away (chartAxioms_of_isNoetherianRing k) T hs hs0,
    fun R' hR' => hb R' (hsub hR'), ?_⟩
  intro R hR hC
  refine ⟨hC.1, hC.2.1, fun φ hφ hne R' hR' hnon => ?_⟩
  obtain ⟨η, hη, h1, h2, h3⟩ := hC.2.2 φ hφ hne R' (hsub hR') hnon
  rw [hspec] at hR
  refine ⟨η, ?_, h1, h2, h3⟩
  rw [hspec]
  exact ⟨hη, h2 hR.2.1, hR.2.2.1, h2 hR.2.2.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricAdicChartLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricAdicChartLocalization

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem exists_centered_chart_inside : ExistsCentredChartInside.{u} p := by
  intro K _ _ _ F nD D V hV R hR h1
  have : IsNoetherianRing (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := inferInstance
  obtain ⟨A, r, Q, e, α, β, hA, hRA, ⟨T⟩, hb, hnu, hcs⟩ :=
    exists_centered_chart p K F D V hV R hR h1
  obtain ⟨⟨cov, -, -, hcovc, hVeq⟩, -⟩ := hV.2.2.1
  rw [hVeq] at hR
  obtain ⟨B, hBc, hRB⟩ := Set.mem_iUnion₂.1 hR
  obtain ⟨f, hfA, g, hgB, hfR, hgR, heq⟩ := (chartAxioms_of_isNoetherianRing _).refine hA (hcovc B hBc) hRA hRB
  obtain ⟨hch, -, hT, hb', hcs'⟩ := toricAdicChart_away hA T hb hfA hfR.2.1
  have hRf : R ∈ spec (away A f) := by
    rw [((chartAxioms_of_isNoetherianRing _).away_chart hA hfA hfR.2.1).2]; exact ⟨hRA, hfR⟩
  refine ⟨away A f, r, Q, e, α, β, hch, hRf, ?_, hT, hb', hnu, hcs' R hRf hcs⟩
  rw [heq, ((chartAxioms_of_isNoetherianRing _).away_chart (hcovc B hBc) hgB hgR.2.1).2, hVeq]
  intro R' hR'
  exact Set.mem_iUnion₂.2 ⟨B, hBc, hR'.1⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
