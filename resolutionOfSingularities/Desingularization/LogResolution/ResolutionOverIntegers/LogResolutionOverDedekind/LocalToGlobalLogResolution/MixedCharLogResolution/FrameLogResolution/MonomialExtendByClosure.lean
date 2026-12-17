import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ExtendByClosureToricAdic
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IntegralClosureMonomialIdealOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartMonomialExpansionPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.GoodChartSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isMonomialIdealAt_extendByClosure_of_one_mem {R : Subalgebra k K} {V' : PointSpace k K} {J π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (hπR : π R ⊆ R) (hJid : ∀ R' ∈ V', spanIn R' (J R') = J R') (h1 : (1 : K) ∈ extendByClosure V' J R) :
    IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) (extendByClosure V' J) R := by
  have hbdR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R ⊆ R :=
    spanIn_subset_of_subset (by rintro y ⟨a, ha, b, hb, rfl⟩; exact R.mul_mem (hπR ha) hb.1)
  have h1M : (1 : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R :=
    ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hbdR hx, 1, LocalToricChart.mem_spanIn_singleton.2 ⟨x, hbdR hx, by ring⟩⟩⟩
  apply Set.Subset.antisymm
  · intro f hf
    have : f = (⟨f, hf.1⟩ : R) • (1 : K) := by change _ = f * 1; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h1, h1M⟩)
  · exact spanIn_subset_extendByClosure hJid Set.inter_subset_left

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExtensionByClosure
universe u

theorem monomialExtendByClosure (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : MonomialExtendByClosure.{u} p := by
  intro K _ _ _ F m D V V' hV hV'V J hJ hmono hcos hicl
  obtain ⟨hFok, -, hVvar, hOver, hgood⟩ := hV
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hVr := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties.{u} p
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties.{u} p
  have hCG : ExtensionByClosure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.extensionByClosure.{u} p
  have hp : p.p.Prime := Fact.out
  have hpu : ¬ IsUnit (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have := F.p_nonunit; rwa [hFok.1] at this
  have hTM := chartMonomialExpansionProperties_powerSeriesBaseRing.{u} p
  have hMI := integralClosureMonomialIdealOnChart_powerSeriesBaseRing.{u} p hTM
  have hVopen : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hVr.pt hVvar hR⟩
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := (hI.pull_idl F.var hVopen hOver F.idl).1
  have hπR : ∀ R ∈ V, pullback F.X F.π R ⊆ R := fun R hR => (hI.at_pt hVopen hπV hR).1
  have hV'open : IsOpenSubspace V' V' := ⟨subset_rfl, hV'V.2⟩
  have hJid : ∀ R' ∈ V', spanIn R' (J R') = J R' := fun R' hR' => (hI.at_pt hV'open hJ hR').2.1
  by_cases hne : V'.Nonempty
  · have hV'var := hVr.openVar K V' V hVvar hV'V hne
    obtain ⟨c1, c2, c3, -⟩ := hCG hVvar hV'var hJ
    refine ⟨c1, fun R hR => ?_, c3 _ hπV fun R hR => ?_, c2⟩
    · rcases (hgood R hR).1.2 with h1 | ⟨A, r, Q, e, α, β, hch, hRA, ⟨T⟩, hbd, hα⟩
      · refine isMonomialIdealAt_extendByClosure_of_one_mem (hπR R hR) hJid ⟨R.one_mem, fun R' hR' hle => ?_⟩
        have hπ' : pullback F.X F.π R' = spanIn R' (pullback F.X F.π R) := hI.gen hVvar hπV hR (hV'V.1 hR') hle
        have h1' : (1 : K) ∈ pullback F.X F.π R' := by rw [hπ']; exact Submodule.subset_span h1.1
        obtain ⟨-, n, hn⟩ := hcos R' hR' h1'
        rwa [one_pow, hJid R' hR'] at hn
      · exact isMonomialIdealAt_extendByClosure_of_toricAdicChart hB hTM hMI hp hpu T hch hRA hα hbd
          (fun R' hR' hle => (hVr.gen hVvar hR).2 ⟨hV'V.1 hR', hle⟩) hJid hmono hcos hicl
    · rw [hI.pull_self hVvar hπV (hV'V.1 hR)]; exact hcos R hR
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hcu : extendByClosure (∅ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) J = unitIdeal := by
      funext R; ext f; simp [extendByClosure, unitIdeal]
    have h1cu : ∀ R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, (1 : K) ∈ extendByClosure (∅ : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) J R :=
      fun R => ⟨R.one_mem, fun R' hR' => absurd hR' (Set.notMem_empty R')⟩
    refine ⟨?_, fun R hR => isMonomialIdealAt_extendByClosure_of_one_mem (hπR R hR) (fun R' hR' => absurd hR' (Set.notMem_empty R')) (h1cu R),
      fun R hR x hx => ⟨hπR R hR hx, 1, ?_⟩, fun R hR => absurd hR (Set.notMem_empty R)⟩
    · rw [hcu]; exact ((hI.ops hπV hπV).2.2.2.2)
    · rw [pow_one]; exact Submodule.subset_span ⟨hπR R hR hx, fun R' hR' => absurd hR' (Set.notMem_empty R')⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
