import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitGeneratorSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Submodule
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

structure IsChartDatumWithUnitGenerator (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) : Prop where
  chart : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart c.A
  noeth : IsNoetherianRing c.A
  inWa : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ⊆ h.Wa
  leO : c.A ≤ h.O
  off : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, h.OffOtherComponents R
  sfin : c.S.Finite
  sA : c.S ⊆ c.A
  fS : c.f ∈ c.S
  f0 : c.f ≠ 0
  πA : c.π₀ ∈ c.A
  fsA : ∀ i, c.fs i ∈ c.A
  divO : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R = spanIn R {c.f}
  preJ : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) R = spanIn R c.S
  πgen : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, pullback h.F.X h.F.π R = spanIn R {c.π₀}
  divs : ∀ i, ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D i.succ \ {h.O}) R = spanIn R {c.fs i}
  gex : ∃ g0 ∈ c.S, IsUnitIn h.O g0

def withGenerator {m : ℕ} (c : ChartDatum p K m) (g : K) : ChartDatum p K m := { c with g := g }

theorem IsChartDatumWithUnitGenerator.isAdaptedChartDatum_withGenerator {h : ComponentSetting p K} {MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH} {c : ChartDatum p K h.m} (hc : IsChartDatumWithUnitGenerator h MM c)
    {g : K} (hgS : g ∈ c.S) (hg0 : g ≠ 0) (hgU : IsUnitIn h.O g) : IsAdaptedChartDatum h MM (withGenerator c g) where
  chart := hc.chart
  noeth := hc.noeth
  inWa := hc.inWa
  leO := hc.leO
  off := hc.off
  sfin := hc.sfin
  sA := hc.sA
  fS := hc.fS
  f0 := hc.f0
  gS := hgS
  g0 := hg0
  πA := hc.πA
  fsA := hc.fsA
  divO := hc.divO
  preJ := hc.preJ
  gunit := fun hg h0 => ((h.res.2 ⟨g, hg⟩).1 h0) hgU
  πgen := hc.πgen
  divs := hc.divs

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L] [FaithfulSMul k L]

theorem pullback_subset_of_dominates {X : PointSpace k L} {J : IdealSheaf k L} {R₁ R₂ : Subalgebra k L} (h : Dominates R₂ R₁) :
    pullback X J R₁ ⊆ pullback X J R₂ :=
  fun x hx => by
    have h1 : x ∈ spanIn R₂ {f | ∃ R ∈ X, Dominates R₁ R ∧ f ∈ J R} := NormalizedBlowupProperties.spanIn_mono h.1 hx
    exact (Submodule.span_mono (s := {f | ∃ R ∈ X, Dominates R₁ R ∧ f ∈ J R}) (t := {f | ∃ R ∈ X, Dominates R₂ R ∧ f ∈ J R})
      (fun f hf => by obtain ⟨R₀, hR₀, hd, hf'⟩ := hf; exact ⟨R₀, hR₀, NormalizedBlowupProperties.dominates_trans hd h, hf'⟩)) h1

theorem mul_inv_pow_mem_of_mem_pow {C : Subalgebra k L} {S : Set L} {g : L} (hS : ∀ s ∈ S, s * g⁻¹ ∈ C) :
    ∀ (n : ℕ) (z : L), z ∈ S ^ n → z * (g ^ n)⁻¹ ∈ C := by
  intro n
  induction n with
  | zero => intro z hz; rw [pow_zero, Set.mem_one] at hz; rw [hz]; simp
  | succ n ih =>
    intro z hz
    rw [pow_succ] at hz
    obtain ⟨a, ha, b, hb, hab⟩ := hz
    subst hab
    have key : a * b * (g ^ (n + 1))⁻¹ = (a * (g ^ n)⁻¹) * (b * g⁻¹) := by
      rw [pow_succ, mul_inv]; ring
    rw [key]
    exact mul_mem (ih a ha) (hS b hb)

theorem mul_inv_pow_mem_of_mem_span_pow {R C : Subalgebra k L} (hRC : R ≤ C) {S : Set L} {g : L} (hS : ∀ s ∈ S, s * g⁻¹ ∈ C)
    (n : ℕ) {z : L} (hz : z ∈ ((span R S) ^ n : Submodule R L)) : z * (g ^ n)⁻¹ ∈ C := by
  rw [span_pow] at hz
  exact NormalizedBlowupProperties.mul_mem_of_mem_spanIn hRC (mul_inv_pow_mem_of_mem_pow hS n) hz

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover
