import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionOfCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.AffineCoverCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolutionConditions
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularParametersOfSnc
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupChartPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.Conductor
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IntegralClosurePowers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealSheafOnAffine
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.IdealOfPushforward
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.NormalizedBlowupResolution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RelativeResolutionInitialFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.TopologicalKrullDimBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.NormalizedBlowupResolution.ReducedResolutionConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.ProjectiveVarietyModel
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TorusActionDirectSum
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusActionHomogeneousSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ChartGrading
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.RealValuationPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealProductPower
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CentersInNormalizedBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundedNonarchimedeanAbsValue
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FlattenPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SumVariableSplit
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LiftCoeffs
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LocalUniformization.ResolutionAndUniformization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
universe u

namespace BlowupCenterGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_image_pow_le {A : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K) (I : Ideal R) (n : ℕ) :
    Submodule.span A (ψ '' (I : Set R)) ^ n ≤ Submodule.span A (ψ '' ((I ^ n : Ideal R) : Set R)) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨1, by simp, map_one ψ⟩
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb, map_mul ψ a b⟩

theorem exists_mem_ideal_of_mem_span_image {A : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K)
    (hA : ∀ a ∈ A, ∃ r, ψ r = a) (I : Ideal R) {x : K}
    (hx : x ∈ Submodule.span A (ψ '' (I : Set R))) : ∃ g ∈ I, ψ g = x := by
  induction hx using Submodule.span_induction with
  | mem t ht => obtain ⟨g, hg, rfl⟩ := ht; exact ⟨g, hg, rfl⟩
  | zero => exact ⟨0, I.zero_mem, map_zero ψ⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg, rfl⟩ := ha
    obtain ⟨h, hh, rfl⟩ := hb
    exact ⟨g + h, I.add_mem hg hh, map_add ψ g h⟩
  | smul c b _ hb =>
    obtain ⟨g, hg, rfl⟩ := hb
    obtain ⟨r, hr⟩ := hA c c.2
    exact ⟨r * g, I.mul_mem_left r hg, by rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hr]⟩

theorem mul_mem_image_of_pow_le {A B : Subalgebra k K} {R : Type u} [CommRing R] (ψ : R →+* K) (hA : ∀ a ∈ A, ∃ r, ψ r = a)
    (I e : Ideal R) {c : Set K} (hc : Submodule.span A c = Submodule.span A (ψ '' (I : Set R)))
    {n : ℕ} (hn : I ^ n ≤ e) {s₀ : ℕ}
    (hcond : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span A c ^ s : Submodule A K) : Set K), ∀ h ∈ B, x * h ∈ A) :
    ∀ s ≥ s₀ + n, ∀ x ∈ ((Submodule.span A c ^ s : Submodule A K) : Set K), ∀ h ∈ B,
      x * h ∈ ψ '' (e : Set R) := by
  intro s hs x hx h hh
  obtain ⟨t, rfl⟩ : ∃ t, s = n + t := ⟨s - n, by omega⟩
  have ht : s₀ ≤ t := by omega
  rw [SetLike.mem_coe, pow_add] at hx
  refine exists_mem_ideal_of_mem_span_image ψ hA e ?_
  refine Submodule.mul_induction_on (C := fun x => x * h ∈ Submodule.span A (ψ '' (e : Set R))) hx ?_ ?_
  · intro y hy z hz
    have hzh : z * h ∈ A := hcond t ht z hz h hh
    have hy' : y ∈ Submodule.span A (ψ '' (e : Set R)) := by
      rw [hc] at hy
      exact (Submodule.span_mono (Set.image_mono hn) (span_image_pow_le ψ I n hy))
    have := Submodule.smul_mem _ (⟨z * h, hzh⟩ : A) hy'
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    convert this using 1
    simp only; ring
  · intro x y hx hy
    rw [add_mul]; exact Submodule.add_mem _ hx hy

end BlowupCenterGenerators

namespace BlowupCenterGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] (M₀ : FunctionFieldModel X₀ k K)

theorem exists_ne_zero_of_idealOfSheaf_eq_spanIn (I₀ : X₀.IdealSheafData) (hgen : genericPoint X₀ ∉ I₀.support) {U : X₀.Opens}
    (hη : genericPoint X₀ ∈ U) {c : Set K}
    (hc : ∀ x ∈ U, M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) c) : ∃ g ∈ c, g ≠ 0 := by
  by_contra hn
  have h : ∀ g ∈ c, g = 0 := fun g hg => by_contra fun hg0 => hn ⟨g, hg, hg0⟩
  have h1 : (1 : K) ∈ M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra (genericPoint X₀)) := NormalizedBlowupModels.one_mem_idealOfSheaf_of_not_mem_support M₀ hgen
  rw [hc _ hη] at h1
  have h0 := (Submodule.span_eq_bot (R := M₀.stalkSubalgebra (genericPoint X₀)) (s := c)).2 h
  simp only [spanIn, h0, Submodule.bot_coe, Set.mem_singleton_iff, one_ne_zero] at h1

theorem exists_finite_generators_idealOfSheaf [Desingularization.LogResolution.FFiniteCharPos k] (hIA : IdealOfSheafEqSpanSectionsOnAffine k) (I₀ : X₀.IdealSheafData) (U : X₀.affineOpens)
    (hη : genericPoint X₀ ∈ (U : X₀.Opens)) :
    ∃ c : Set K, c.Finite ∧ c ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη ∧
      (∀ x ∈ (U : X₀.Opens), M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) = spanIn (M₀.stalkSubalgebra x) c) ∧
      Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c = Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
        (SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I₀.ideal U : Set Γ(X₀, (U : X₀.Opens)))) := by
  have : Algebra.FiniteType k (SectionSubalgebras.sectionsSubalgebra M₀ U hη) := (Subalgebra.fg_iff_finiteType _).1 (sectionsSubalgebra_fg M₀ U.2 hη)
  have := Algebra.FiniteType.isNoetherianRing k (SectionSubalgebras.sectionsSubalgebra M₀ U hη)
  have hS0 : SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (I₀.ideal U : Set Γ(X₀, (U : X₀.Opens))) ⊆ SectionSubalgebras.sectionsSubalgebra M₀ U hη := by
    rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
  obtain ⟨T, hTS, hTf, hTe⟩ := (StructuralProperties.subalgebraSpecProperties k).fin_span inferInstance hS0
  refine ⟨T, hTf, hTS.trans hS0, fun x hx => ?_, SetLike.coe_injective hTe⟩
  have hle : SectionSubalgebras.sectionsSubalgebra M₀ U hη ≤ M₀.stalkSubalgebra x := SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra M₀ hx
  rw [hIA X₀ M₀ I₀ U hη x hx, ← NormalizedBlowupModels.spanIn_spanIn_of_le hle, ← hTe, NormalizedBlowupModels.spanIn_spanIn_of_le hle]

structure IdealBoundedChart (J : IdealSheaf k K) (I₀ e : X₀.IdealSheafData) extends AffineCoverChart M₀ J I₀ where
  ecd : ∀ s ≥ s₀, ∀ x ∈ ((Submodule.span (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c ^ s : Submodule (SectionSubalgebras.sectionsSubalgebra M₀ U hη) K) : Set K),
    ∀ h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη),
      x * h ∈ SectionSubalgebras.sectionsToField M₀ (U : X₀.Opens) hη '' (e.ideal U : Set Γ(X₀, (U : X₀.Opens)))

theorem exists_idealBoundedChart_mem [Desingularization.LogResolution.FFiniteCharPos k] [QuasiSeparatedSpace X₀] [IsLocallyNoetherian X₀] (hNF : NormalizationFinite k)
    (hIA : IdealOfSheafEqSpanSectionsOnAffine k) (hCond : ConductorContainsPow k) (I₀ e : X₀.IdealSheafData)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support)
    (J : IdealSheaf k K) (hJ : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J) (y : X₀) :
    ∃ ch : IdealBoundedChart M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) := by
  obtain ⟨U, hU, hy⟩ := SectionSubalgebras.exists_isAffineOpen_mem y
  have hη : genericPoint X₀ ∈ U := SectionSubalgebras.genericPoint_mem_of_mem hy
  obtain ⟨c, hcf, hcs, hcg, hcsp⟩ := _root_.Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.BlowupCenterGenerators.exists_finite_generators_idealOfSheaf M₀ hIA I₀ ⟨U, hU⟩ hη
  have hch := (hNF (sectionsSubalgebra_fg M₀ hU hη) (isFractionSubalgebra_sectionsSubalgebra M₀ hU hη)).1
  obtain ⟨S, hSf, hSs, -, hSg⟩ := hJ _ hch (spec_normalization_subset_space M₀ hNF hU hη)
  obtain ⟨s₀, hs₀⟩ := hCond (SectionSubalgebras.sectionsSubalgebra M₀ U hη) c (sectionsSubalgebra_fg M₀ hU hη) (isFractionSubalgebra_sectionsSubalgebra M₀ hU hη) hcf hcs (by
    rintro R hR ⟨g, hg, hu⟩ z hz
    obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hU hη hR
    have h1 : (1 : K) ∈ M₀.idealOfSheaf I₀ (M₀.stalkSubalgebra x) := by
      rw [hcg x hx]
      have := Submodule.smul_mem (Submodule.span (M₀.stalkSubalgebra x) c) (⟨g⁻¹, hu.2.2⟩ : M₀.stalkSubalgebra x)
        (Submodule.subset_span hg)
      rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this
    have hreg : IsRegularLocalRing (X₀.presheaf.stalk x) := by
      by_contra hn; exact notMemSupportOfOneMemIdeal k K X₀ M₀ I₀ x h1 (hnr x hn)
    exact NormalizationModels.mem_of_isIntegral_of_isIntegrallyClosed (NormalizationModels.isFractionSubalgebra_stalkSubalgebra M₀ x)
      (isIntegrallyClosed_of_regularModelPoint k K X₀ M₀ x ((stalkRegularNormalIffSubalgebra k K X₀ M₀ x).1.mp hreg)) z hz)
  obtain ⟨d₀, hd₀⟩ :=
    Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.normalBlowupChartsOfLargePow_of_normalizationFinite (StructuralProperties.subalgebraSpecProperties k) (StructuralProperties.integralClosureProperties k) hNF (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) S hch hSf hSs
  have hI₀e : I₀ ≤ e.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support,
      ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    exact he
  have hrad : I₀.ideal ⟨U, hU⟩ ≤ (e.ideal ⟨U, hU⟩).radical := by
    simpa only [Scheme.IdealSheafData.radical_ideal] using Scheme.IdealSheafData.le_def.1 hI₀e ⟨U, hU⟩
  have : IsNoetherianRing Γ(X₀, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  have hecd := mul_mem_image_of_pow_le (B := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (SectionSubalgebras.sectionsSubalgebra M₀ U hη)) (SectionSubalgebras.sectionsToField M₀ U hη)
    (fun a ha => (SectionSubalgebras.mem_sectionsSubalgebra M₀).1 ha) _ _ hcsp hn hs₀
  exact ⟨⟨⟨⟨U, hU⟩, hη, c, S, s₀ + n, d₀, hcf, hcs, hcg, _root_.Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.BlowupCenterGenerators.exists_ne_zero_of_idealOfSheaf_eq_spanIn M₀ I₀ hgen hη hcg, hSf, hSs, hSg,
    fun s hs => hs₀ s (by omega), hd₀⟩, hecd⟩, hy⟩

theorem exists_uniform_exponentBounds_idealBoundedChart {J : IdealSheaf k K} {I₀ e : X₀.IdealSheafData} [CompactSpace X₀]
    (hch : ∀ y : X₀, ∃ ch : IdealBoundedChart M₀ J I₀ e, y ∈ (ch.U : X₀.Opens)) :
    ∃ s d : ℕ, 0 < d ∧ ∀ y : X₀, ∃ ch : IdealBoundedChart M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) ∧ ch.s₀ ≤ s ∧ ch.d₀ ≤ d := by
  choose ch hy using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X₀ => (((ch x).U : X₀.Opens) : Set X₀))
    (fun x => ((ch x).U : X₀.Opens).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hy y⟩)
  refine ⟨t.sup fun x => (ch x).s₀, max 1 (t.sup fun x => (ch x).d₀),
    Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _), fun y => ?_⟩
  obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨ch i, hyi, Finset.le_sup (f := fun x => (ch x).s₀) hi,
    le_max_of_le_right (Finset.le_sup (f := fun x => (ch x).d₀) hi)⟩

end BlowupCenterGenerators

namespace BlowupCenterGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X₀ : Scheme.{u}} [IsIntegral X₀] [QuasiSeparatedSpace X₀] {M₀ : FunctionFieldModel X₀ k K} {hNF : NormalizationFinite k}
  {J : IdealSheaf k K} {I₀ e : X₀.IdealSheafData}

theorem one_mem_spanIn_blowupCenterGenerators_of_not_mem_support [Desingularization.LogResolution.FFiniteCharPos k] (hBg : PowMulIntegralClosurePowEqSpanAt k) (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hone : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) R → (1 : K) ∈ J R)
    (ch : AffineCoverChart M₀ J I₀) (s d : ℕ) {y : X₀} (hy : y ∈ (ch.U : X₀.Opens))
    (hy0 : y ∉ I₀.support) : (1 : K) ∈ spanIn (M₀.stalkSubalgebra y) (ch.blowupCenterGenerators s d) := by
  have hreg : IsRegularLocalRing (X₀.presheaf.stalk y) := by_contra fun hn => hy0 (hnr y hn)
  have hic : IsIntegrallyClosed (M₀.stalkSubalgebra y) :=
    isIntegrallyClosed_of_regularModelPoint k K X₀ M₀ y ((stalkRegularNormalIffSubalgebra k K X₀ M₀ y).1.mp hreg)
  have hnorm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M₀.stalkSubalgebra y) = M₀.stalkSubalgebra y :=
    le_antisymm (normalization_le_of_integrallyClosed le_rfl (NormalizationModels.mem_of_isIntegral_of_isIntegrallyClosed (NormalizationModels.isFractionSubalgebra_stalkSubalgebra M₀ y) hic)) (le_normalization _)
  have hloc := modelPointIsLocal k K X₀ M₀ y
  obtain ⟨x', hx'⟩ :=
    NormalizationModels.exists_normalizationModel_stalkSubalgebra_eq M₀ hNF (M₀.stalkSubalgebra y) ⟨M₀.stalkSubalgebra y, ⟨y, rfl⟩, by rw [hnorm]; exact hloc, NormalizedBlowupModels.dominates_refl _⟩
  have hfx : NormalizationModels.normalizationMap X₀ x' = y := by
    have h := NormalizationModels.dominates_normalizationModel_stalkSubalgebra M₀ hNF x'
    rw [hx'] at h
    exact (modelPointDominatedUnique k K X₀ M₀ (M₀.stalkSubalgebra y) y _ hloc (NormalizedBlowupModels.dominates_refl _) h).symm
  have hdom : Dominates ((NormalizationModels.normalizationModel M₀ hNF).stalkSubalgebra x') (M₀.stalkSubalgebra y) := by rw [← hfx]; exact NormalizationModels.dominates_normalizationModel_stalkSubalgebra M₀ hNF x'
  have h1 := powMulIntegralClosurePowIdeal_eq_spanIn hBg hV ch s d x' (hfx ▸ hy)
  rw [hx'] at h1
  rw [← h1]
  have hP1 : (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) (M₀.stalkSubalgebra y) := by
    rw [← hx']
    exact NormalizedBlowupModels.one_mem_pullback_of_one_mem M₀ (NormalizationModels.normalizationModel M₀ hNF) (M₀.idealOfSheaf I₀) hdom (NormalizedBlowupModels.one_mem_idealOfSheaf_of_not_mem_support M₀ hy0)
  have hJ1 : (1 : K) ∈ J (M₀.stalkSubalgebra y) := hone _ ⟨x', hx'⟩ hP1
  have hpow : ∀ (I : IdealSheaf k K) (n : ℕ), (1 : K) ∈ I (M₀.stalkSubalgebra y) → (1 : K) ∈ powIdeal I n (M₀.stalkSubalgebra y) := by
    intro I n h
    have := Submodule.pow_mem_pow (Submodule.span (M₀.stalkSubalgebra y) (I (M₀.stalkSubalgebra y))) (Submodule.subset_span h) n
    rwa [one_pow] at this
  refine Submodule.subset_span ⟨1, hpow _ s hP1, 1, ?_, (one_mul 1).symm⟩
  exact (StructuralProperties.integralClosureProperties k).span.2.2.1 (Submodule.subset_span (hpow J d hJ1))

theorem blowupCenterGenerators_subset_image_ideal [Desingularization.LogResolution.FFiniteCharPos k] (ch : IdealBoundedChart M₀ J I₀ e) {s d : ℕ} (hs : ch.s₀ ≤ s) :
    ch.toAffineCoverChart.blowupCenterGenerators s d ⊆ SectionSubalgebras.sectionsToField M₀ (ch.U : X₀.Opens) ch.hη '' (e.ideal ch.U : Set Γ(X₀, (ch.U : X₀.Opens))) := by
  rintro f ⟨x, hx, h, hh, rfl⟩
  exact ch.ecd s hs x hx h (integralClosureSpanPow_subset_normalization ch.toAffineCoverChart d hh)

theorem map_idealSheaf_normalizationMap_le [Desingularization.LogResolution.FFiniteCharPos k] (hBg : PowMulIntegralClosurePowEqSpanAt k) (hMap : IdealOfPushforwardEqSpanOnAffine k) (hIA : IdealOfSheafEqSpanSectionsOnAffine k)
    (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) {s d : ℕ}
    (hJb : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space (powMulIntegralClosurePowIdeal M₀ I₀ J s d))
    (hu : ∀ y : X₀, ∃ ch : IdealBoundedChart M₀ J I₀ e, y ∈ (ch.U : X₀.Opens) ∧ ch.s₀ ≤ s ∧ ch.d₀ ≤ d) :
    (SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀) ≤ e := by
  rw [Scheme.IdealSheafData.le_def]
  rintro ⟨V, hV'⟩ f hf
  by_cases hη : genericPoint X₀ ∈ V
  · have hpt : ∀ x ∈ V, SectionSubalgebras.sectionsToField M₀ V hη f ∈
        spanIn (M₀.stalkSubalgebra x) (SectionSubalgebras.sectionsToField M₀ V hη '' (e.ideal ⟨V, hV'⟩ : Set Γ(X₀, V))) := by
      intro x hx
      have h1 : SectionSubalgebras.sectionsToField M₀ V hη f ∈ M₀.idealOfSheaf ((SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀))
          (M₀.stalkSubalgebra x) := by
        rw [hIA X₀ M₀ _ ⟨V, hV'⟩ hη x hx]; exact Submodule.subset_span ⟨f, hf, rfl⟩
      obtain ⟨ch, hxc, hs, -⟩ := hu x
      rw [idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hxc] at h1
      rw [← hIA X₀ M₀ e ⟨V, hV'⟩ hη x hx, hIA X₀ M₀ e ch.U ch.hη x hxc]
      exact Submodule.span_mono (blowupCenterGenerators_subset_image_ideal ch hs) h1
    have hA : SectionSubalgebras.sectionsToField M₀ V hη f ∈
        spanIn (SectionSubalgebras.sectionsSubalgebra M₀ V hη) (SectionSubalgebras.sectionsToField M₀ V hη '' (e.ideal ⟨V, hV'⟩ : Set Γ(X₀, V))) := by
      refine (StructuralProperties.subalgebraSpecProperties k).span_local.2 fun R hR => ?_
      obtain ⟨x, hx, rfl⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M₀ hV' hη hR
      exact hpt x hx
    obtain ⟨g, hg, hgf⟩ :=
      exists_mem_ideal_of_mem_span_image (SectionSubalgebras.sectionsToField M₀ V hη) (fun a ha => (SectionSubalgebras.mem_sectionsSubalgebra M₀).1 ha) _ hA
    rwa [SectionSubalgebras.sectionsToField_injective M₀ V hη hgf] at hg
  · have hV0 : V = ⊥ := eq_bot_iff.2 fun x hx => (hη (SectionSubalgebras.genericPoint_mem_of_mem hx)).elim
    subst hV0
    rw [Subsingleton.elim f 0]
    exact Ideal.zero_mem _

end BlowupCenterGenerators

open Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.BlowupCenterGenerators Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution.NormalizedBlowupCharts in
theorem exists_regular_isBlowupAlongIdealSheaf_le_of_support_subset (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hBlowupChartPointNormalized : BlowupChartPointIsNormalizedBlowupChartPoint k) (hCond : ConductorContainsPow k) (hRed : BlowupChartOfLocalRingDescendsToAffine k)
    (hBg : PowMulIntegralClosurePowEqSpanAt k) (hMap : IdealOfPushforwardEqSpanOnAffine k) (hIA : IdealOfSheafEqSpanSectionsOnAffine k) {K : Type u} [Field K] [Algebra k K] {X₀ : Scheme.{u}}
    [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : FunctionFieldModel X₀ k K) (hNF : NormalizationFinite k) (I₀ e : X₀.IdealSheafData)
    (hnr : ∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support)
    (hgen : genericPoint X₀ ∉ I₀.support) (he : (e.support : Set X₀) ⊆ I₀.support) (J : IdealSheaf k K)
    (hV : IsNormalSeparatedVariety (NormalizationModels.normalizationModel M₀ hNF).space) (hJ : IsCoherentIdeal (NormalizationModels.normalizationModel M₀ hNF).space J)
    (hreg : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsRegularLocalRing R')
    (hPr : ∀ R' ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J, IsPrincipalAt (pullback M₀.space (M₀.idealOfSheaf I₀)) R')
    (hone : ∀ R ∈ (NormalizationModels.normalizationModel M₀ hNF).space, (1 : K) ∈ pullback M₀.space (M₀.idealOfSheaf I₀) R → (1 : K) ∈ J R) :
    ∃ (a : X₀.IdealSheafData) (W : Scheme.{u}) (_ : IsIntegral W) (M' : FunctionFieldModel W k K) (π : W ⟶ X₀),
      Desingularization.Blowup.IsBlowupAlongIdealSheaf π a ∧ a ≤ e ∧ (a.support : Set X₀) ⊆ I₀.support ∧ IsCompatible M₀ M' π ∧
      (∀ w, M'.stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J) ∧ (∀ w, Dominates (M'.stalkSubalgebra w) (M₀.stalkSubalgebra (π.base w))) ∧
      (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ IsIso (π ∣_ supportCompl I₀) := by
  have := M₀.qc
  have := M₀.ft
  have hN : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian M₀.s
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace M₀.s
  have hchG := exists_idealBoundedChart_mem M₀ hNF hIA hCond I₀ e hnr hgen he J hJ
  have hch : ∀ y : X₀, ∃ ch : AffineCoverChart M₀ J I₀, y ∈ (ch.U : X₀.Opens) := fun y =>
    let ⟨ch, h⟩ := hchG y; ⟨ch.toAffineCoverChart, h⟩
  obtain ⟨s, d, hd0, hu⟩ := exists_uniform_exponentBounds_idealBoundedChart M₀ hchG
  have hJb := isCoherentIdeal_powMulIntegralClosurePowIdeal hV hJ hch s d
  set a := (SectionSubalgebras.idealSheaf (NormalizationModels.normalizationModel M₀ hNF) hV hJb).map (NormalizationModels.normalizationMap X₀) with ha_def
  have h1 : ∀ y, y ∉ I₀.support → (1 : K) ∈ M₀.idealOfSheaf a (M₀.stalkSubalgebra y) := by
    intro y hy
    obtain ⟨ch, hyc, hs, -⟩ := hu y
    rw [idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc]
    exact one_mem_spanIn_blowupCenterGenerators_of_not_mem_support hBg hV hnr hone ch.toAffineCoverChart s d hyc hy
  have hsupp : ∀ y ∈ a.support, y ∈ I₀.support := fun y hy =>
    by_contra fun hn => notMemSupportOfOneMemIdeal k K X₀ M₀ a y (h1 y hn) hy
  have hle : a ≤ e := map_idealSheaf_normalizationMap_le hBg hMap hIA hV hJb hu
  have hf := Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj a
  have hprop : IsProper (Desingularization.Blowup.blowup.proj a) := Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf hf
  have hsupp' : (a.support : Set X₀) ≠ Set.univ := fun h =>
    hgen (hsupp _ (by rw [← SetLike.mem_coe, h]; trivial))
  obtain ⟨hint, U0, hU0, -, hiso⟩ :=
    Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X₀ (Desingularization.Blowup.blowup a) (Desingularization.Blowup.blowup.proj a) a hf hsupp'
  have := hint
  have := hiso
  have hDU := modelPointDominatedUnique k
  have hPL := modelPointIsLocal k
  have hnbl : ∀ w, (BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0).stalkSubalgebra w ∈ normalizedBlowup (NormalizationModels.normalizationModel M₀ hNF).space J := by
    intro w
    obtain ⟨R, ⟨y, rfl⟩, j, hj, hj0, hT, -⟩ := BlowupModels.blowupModel_space_subset_blowup M₀ _ U0 hU0 hDU hPL a hf ⟨w, rfl⟩
    obtain ⟨ch, hyc, hs, hd⟩ := hu y
    exact mem_normalizedBlowup_of_mem_spec_adjoin_div hRed hBlowupChartPointNormalized hV hPr ch.toAffineCoverChart hs hd hd0 hyc (idealOfSheaf_map_normalizationMap_eq_spanIn hBg hMap hV hJb ch.toAffineCoverChart hs hyc) hj hj0 hT
  refine ⟨a, Desingularization.Blowup.blowup a, hint, BlowupModels.blowupModel M₀ (Desingularization.Blowup.blowup.proj a) U0 hU0, Desingularization.Blowup.blowup.proj a,
    hf, hle, fun y hy => hsupp y hy, BlowupModels.isCompatible_blowupModel M₀ _ U0 hU0, hnbl, BlowupModels.dominates_blowupModel_stalkSubalgebra M₀ _ U0 hU0, fun w => ?_, hprop,
    BlowupModels.isIso_restrict_of_one_mem_idealOfSheaf M₀ _ hDU hPL a hf (supportCompl I₀) (fun x hx => h1 x hx)⟩
  exact (stalkRegularNormalIffSubalgebra k K _ _ w).1.mpr (hreg _ (hnbl w))

end Desingularization.LogResolution.FFiniteRings.PDegree.NormalizedBlowupResolution
