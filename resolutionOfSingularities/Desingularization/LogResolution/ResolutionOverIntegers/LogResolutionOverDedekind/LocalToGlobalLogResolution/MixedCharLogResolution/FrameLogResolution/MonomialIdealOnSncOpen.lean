import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupCenterIdealMul
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartDefs
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftAndIntegerChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_eq_spanIn {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {T : Subalgebra k K}
    (hT : T ∈ X) : ∃ S : Set K, J T = spanIn T S := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  rw [hXs] at hT
  obtain ⟨A, hA, hTA⟩ := Set.mem_iUnion₂.mp hT
  have hAX : spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, -, -, hJS⟩ := hJ A (hch A hA) hAX
  exact ⟨S, hJS T hTA⟩

theorem exists_mem_ne_zero {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {T : Subalgebra k K}
    (hT : T ∈ X) : ∃ f ∈ J T, f ≠ 0 := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  rw [hXs] at hT
  obtain ⟨A, hA, hTA⟩ := Set.mem_iUnion₂.mp hT
  have hAX : spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, -, ⟨f, hf, hf0⟩, hJS⟩ := hJ A (hch A hA) hAX
  exact ⟨f, by rw [hJS T hTA]; exact Submodule.subset_span hf, hf0⟩

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, hq, rfl⟩ := h
  exact fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_of_mem_spanIn_of_eq_spanIn {R : Subalgebra k K} {I T : Set K} (hI : I = spanIn R T) {x : K} (hx : x ∈ spanIn R I) :
    x ∈ I := by
  rw [hI] at hx ⊢
  unfold spanIn at hx ⊢
  rwa [Submodule.span_eq] at hx

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupCenterIdealMonomial

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem idealMonomialOnSncOpenOfLogBlowup (hK4 : MonomialOfPrincipalOnLogBlowup.{u} p) (hFr : NormalizedBlowupProperties.ExistsHypersurfaceFrame.{u} p) : NormalizedBlowupProperties.IdealMonomialOnSncOpenOfLogBlowup.{u} p := by
  intro K _ _ _ h _ j0 MM NH NH1 hpK hj0 hbl hicl hMMidl hMMcos hNHo hsnc hprin hlog hiff S hS
  obtain ⟨-, FH', hHF', hok', hdd', -⟩ :=
    hFr K h.F h.okF h.D h.dd h.sat h.Wa h.model h.O h.hO h.KH h.ρ h.res
  have hXe : FH'.X = h.FH.X := hHF'.1.trans h.hfr.1.symm
  have hπe : ∀ R ∈ h.FH.X, FH'.π R = h.FH.π R := fun R hR => by
    rw [hHF'.2.1 R (by rw [hXe]; exact hR), h.hfr.2.1 R hR]
  have hpull : pullback FH'.X FH'.π = pullback h.FH.X h.FH.π := by
    funext R
    unfold pullback
    congr 1
    ext f
    constructor
    · rintro ⟨R', hR', hd, hf⟩
      rw [hXe] at hR'
      exact ⟨R', hR', hd, by rw [← hπe R' hR']; exact hf⟩
    · rintro ⟨R', hR', hd, hf⟩
      exact ⟨R', by rw [hXe]; exact hR', hd, by rw [hπe R' hR']; exact hf⟩
  have hps : ∀ R ∈ h.FH.X, pullback h.FH.X h.FH.π R = h.FH.π R := fun R hR =>
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms.{u} p).pull_self h.FH.var h.FH.idl hR
  have hNX : NH ⊆ h.FH.X := hNHo.1
  have hgen : ∀ R ∈ NH, ∃ g : h.KH, g ≠ 0 ∧ h.FH.π R = spanIn R {g} := by
    intro R hR
    obtain ⟨g, hg⟩ := hprin R hR
    rw [hps R (hNX hR)] at hg
    refine ⟨g, ?_, hg⟩
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := exists_mem_ne_zero h.FH.var h.FH.idl (hNX hR)
    rw [hg] at hf
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton_iff.1 hf
    rw [mul_zero] at hc
    exact hf0 hc
  let J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := idealMul h.FH.π MM
  have hJR : ∀ R ∈ NH, ∀ g : h.KH, h.FH.π R = spanIn R {g} → J R = (g * ·) '' MM R := by
    intro R hR g hg
    obtain ⟨T, hT⟩ := exists_eq_spanIn h.FH.var hMMidl (hNX hR)
    show spanIn R {f | ∃ a ∈ h.FH.π R, ∃ b ∈ MM R, f = a * b} = _
    rw [hg]
    exact spanIn_mul_spanIn_singleton_eq_image hT
  have hSnc : ∀ R ∈ NH, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisorsPrincipal (pullback FH'.X FH'.π) (traceDivisors h.F h.D h.O h.ρ) R := by
    intro R hR
    rw [hpull]
    refine ⟨?_, hprin R hR⟩
    by_cases h1 : (1 : h.KH) ∈ pullback h.FH.X h.FH.π R
    · have hR' : R ∈ FH'.X := by rw [hXe]; exact hNX hR
      have h1' : (1 : h.KH) ∈ FH'.π R := by rw [hπe R (hNX hR), ← hps R (hNX hR)]; exact h1
      exact isSncWithDivisors_congr (by rw [hπe R (hNX hR), hps R (hNX hR)]) (hdd'.2 R hR' h1')
    · exact hsnc R hR h1
  have hJidl : IsCoherentIdeal NH J := by
    intro A hA hAN
    obtain ⟨S1, hS1f, hS1A, ⟨f1, hf1, hf10⟩, hS1⟩ := h.FH.idl A hA (hAN.trans hNX)
    obtain ⟨S2, hS2f, hS2A, ⟨f2, hf2, hf20⟩, hS2⟩ := hMMidl A hA (hAN.trans hNX)
    refine ⟨S1 * S2, hS1f.mul hS2f, ?_, ⟨f1 * f2, Set.mul_mem_mul hf1 hf2, mul_ne_zero hf10 hf20⟩, ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact A.mul_mem (hS1A ha) (hS2A hb)
    · intro R hR
      show spanIn R {f | ∃ a ∈ h.FH.π R, ∃ b ∈ MM R, f = a * b} = _
      rw [hS1 R hR, hS2 R hR]
      exact spanIn_products_eq_spanIn_mul R S1 S2
  have hJcos : IsCosupportedIn NH J (pullback FH'.X FH'.π) := by
    intro R hR f hf
    rw [hpull, hps R (hNX hR)] at hf
    obtain ⟨hfR, n, hn⟩ := hMMcos R (hNX hR) hf
    obtain ⟨T, hT⟩ := exists_eq_spanIn h.FH.var hMMidl (hNX hR)
    have hn' : f ^ n ∈ MM R := mem_of_mem_spanIn_of_eq_spanIn hT hn
    refine ⟨hfR, n + 1, ?_⟩
    rw [pow_succ']
    exact mem_spanIn_of_mem (mem_spanIn_of_mem ⟨f, hf, f ^ n, hn', rfl⟩)
  have hJicl : ∀ R ∈ NH, idealIntegralClosure R (J R) = J R := by
    intro R hR
    obtain ⟨g, hg0, hg⟩ := hgen R hR
    rw [hJR R hR g hg]
    exact idealIntegralClosure_image_mul_eq hg0 (hicl R (hNX hR))
  have hlog' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback FH'.X FH'.π) (traceDivisors h.F h.D h.O h.ρ) NH NH1 := by
    rw [hpull]; exact hlog
  have hup : ∀ R₁ ∈ NH1, IsPrincipalAt (pullback NH J) R₁ := by
    intro R₁ hR₁
    have hin := hR₁
    obtain ⟨J0, -, -, -, hNH1⟩ := hlog
    rw [hNH1] at hin
    obtain ⟨T, hT, j', -, -, A', -, -, hdT⟩ := hin
    have hb : R₁ ∈ blowup h.FH.X MM := by rw [hbl]; exact (hiff R₁ ⟨T, hT, hdT⟩).2 hR₁
    obtain ⟨R, hRX, j, hjM, hj0, hR₁sp, hdR⟩ := hb
    have hloc : IsLocalSubalgebra R₁ := by
      obtain ⟨q, hq, e⟩ := hR₁sp
      rw [e]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_localizationAt hq
    have hTR : T = R := eq_of_dominates_of_mem h.FH.var hloc (hNX hT) hRX hdT hdR
    subst hTR
    obtain ⟨g, hg0, hg⟩ := hgen T hT
    refine ⟨g * j, ?_⟩
    have hset : {f | ∃ R' ∈ NH, Dominates R₁ R' ∧ f ∈ J R'} = J T := by
      ext f
      constructor
      · rintro ⟨R', hR', hd, hf⟩
        have e : R' = T := eq_of_dominates_of_mem h.FH.var hloc (hNX hR') (hNX hT) hd hdT
        rw [e] at hf; exact hf
      · intro hf; exact ⟨T, hT, hdT, hf⟩
    show spanIn R₁ {f | ∃ R' ∈ NH, Dominates R₁ R' ∧ f ∈ J R'} = _
    rw [hset, hJR T hT g hg]
    have hA := le_of_mem_spec hR₁sp
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      have hbj : b / j ∈ R₁ := hA (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
      have e : g * b = b / j * (g * j) := by field_simp
      show g * b ∈ spanIn R₁ {g * j}
      rw [e]
      exact mul_mem_spanIn hbj (mem_spanIn_of_mem rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨j, hjM, rfl⟩
  have hmono := hK4 h.KH FH' (traceDivisors h.F h.D h.O h.ρ) hok' hpK hdd' FH'.X NH ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties.{u} p).self FH').1
    (by rw [hXe]; exact hNHo) hSnc J hJidl hJcos hJicl NH1 hlog' hup S hS
  rw [hpull] at hmono
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt IsMonomialIdealAt at hmono ⊢
  rw [blowupCenterIdeal_eq_idealMul h hMMidl (hNX hS)]
  exact hmono

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
