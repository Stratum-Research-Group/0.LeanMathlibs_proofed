import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMultiple
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundedCoordinatesByComponents
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

def ExistsBoundedMonomialCoordinates (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∃ N : ℕ, ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      ∃ (r s : ℕ) (x : Fin r → T) (y : Fin h.m → T) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
        (b : Fin h.m → Fin r → ℕ),
        (∀ i, i ∉ Set.range σ → y i = 1) ∧ (∀ l, 1 ≤ α l) ∧ (∀ l, 1 ≤ γ l) ∧ (∀ l, α l ≤ N) ∧
        (∀ i l, b i l ≤ N) ∧ IsRegularLocalRing T ∧ IsPartOfRegularSystemOfParameters T (Fin.append x (fun j => y (σ j))) ∧
        Ideal.span {gT} = Ideal.span {∏ l, x l ^ γ l} ∧ Ideal.span {πT} = Ideal.span {∏ l, x l ^ α l} ∧
        ∀ i, Ideal.span {fT i} = Ideal.span {(∏ l, x l ^ b i l) * y i}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

set_option maxHeartbeats 1000000 in
theorem isLocalizationOf_residueSubalgebra_fractionChart (h : ComponentSetting p K) [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (c : ChartDatum p K h.m)
    (Q : Ideal (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)) [Q.IsPrime] (hR1O : c.fractionChart ≤ h.O)
    (T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (φ : Localization.AtPrime Q →+* T) (hφ : Function.Bijective φ)
    (hφρ : ∀ a : c.fractionChart, (φ (quotientStalkImage _ Q a) : h.KH) = h.ρ (Subalgebra.inclusion hR1O a)) :
    IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T := by
  let eφ : Localization.AtPrime Q ≃+* T := RingEquiv.ofBijective φ hφ
  have hin : ∀ a : c.fractionChart, h.ρ (Subalgebra.inclusion hR1O a) ∈ residueSubalgebra h.O h.ρ c.fractionChart := fun a =>
    Subalgebra.mem_map.2 ⟨Subalgebra.inclusion hR1O a, a.2, rfl⟩
  refine ⟨fun z hz => ?_, fun t ht => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    have := (φ (quotientStalkImage _ Q ⟨(y : K), hy⟩)).2
    rwa [hφρ] at this
  · obtain ⟨⟨z, s⟩, hw⟩ := IsLocalization.mk'_surjective Q.primeCompl (eφ.symm ⟨t, ht⟩)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (s : c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime Q) (Ideal.Quotient.mk _ a) s
    simp only at hw
    rw [hw, ← hb] at hspec
    have hbu : IsUnit (quotientStalkImage _ Q b) := by
      unfold quotientStalkImage; rw [hb]; exact IsLocalization.map_units _ s
    have h1 : (⟨t, ht⟩ : T) * φ (quotientStalkImage _ Q b) = φ (quotientStalkImage _ Q a) := by
      have := congrArg eφ hspec
      rw [map_mul, RingEquiv.apply_symm_apply] at this
      exact this
    have h2 : t * h.ρ (Subalgebra.inclusion hR1O b) = h.ρ (Subalgebra.inclusion hR1O a) := by
      rw [← hφρ, ← hφρ]
      exact congrArg Subtype.val h1
    have hU : IsUnitIn T (h.ρ (Subalgebra.inclusion hR1O b)) := by
      rw [← hφρ]
      exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff _).2 (hbu.map φ)
    refine ⟨_, hin a, _, hin b, hU, ?_⟩
    rw [← h2, mul_div_cancel_right₀ _ hU.2.1]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

set_option maxHeartbeats 1600000 in
theorem hasUniformBoundedCoordinatesOfDisjoint_of_existsBoundedMonomialCoordinates (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (H : ExistsBoundedMonomialCoordinates.{u} p) : HasUniformBoundedCoordinatesOfDisjoint.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy hdis
  obtain ⟨N, hN⟩ := H K h j0 MM JJ hy hdis
  refine ⟨N, ?_⟩
  intro c hc e P _ hu hπP Q _ hQc
  obtain ⟨hR1O, T, hT, φ, hφ, hφρ⟩ := exists_normalizedBlowup_point_bijective_localization h hy c hc Q
  have hZ := blowupPointLiesOverBoundary p K h j0 MM JJ hy c hc e P hu hπP Q hQc T hT φ hφ (fun a _ => hφρ a)
  have hLoc := isLocalizationOf_residueSubalgebra_fractionChart h c Q hR1O T φ hφ hφρ
  let eφ : Localization.AtPrime Q ≃+* T := RingEquiv.ofBijective φ hφ
  have : IsLocalRing T := by
    obtain ⟨R, -, j, -, -, A, -, hTA, -⟩ := hT
    exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).loc_iff.1 ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 hTA).1
  obtain ⟨r, s, xT, yT, σ, γ, α, b, hy1, hα1, hγ1, hαN, hbN, hreg, hrsp, hg, hπ, hf⟩ :=
    hN c hc T hT hZ hR1O hLoc (φ (quotientStalkImage _ Q (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)))
      (φ (quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart))) (fun i => φ (quotientStalkImage _ Q (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart)))
      (hφρ _) (hφρ _) (fun i => hφρ _)
  have hlift : ∀ t : T, ∃ a : c.fractionChart, IsUnitMultipleOf (quotientStalkImage _ Q a) (eφ.symm t) ∧ IsUnitMultipleOf (φ (quotientStalkImage _ Q a)) t := by
    intro t
    obtain ⟨⟨z, s⟩, hw⟩ := IsLocalization.mk'_surjective Q.primeCompl (eφ.symm t)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime Q) (Ideal.Quotient.mk _ a) s
    simp only at hw
    rw [hw] at hspec
    obtain ⟨w', hw'⟩ := (IsLocalization.map_units (Localization.AtPrime Q) s).exists_right_inv
    refine ⟨a, ⟨_, w', hw', hspec.symm⟩, ⟨φ (algebraMap (c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)
      (Localization.AtPrime Q) (s : c.fractionChart ⧸ saturationKernelIdeal c.A c.fractionChart c.f c.g)), φ w',
      by rw [← map_mul, hw', map_one], ?_⟩⟩
    change φ (algebraMap _ (Localization.AtPrime Q) (Ideal.Quotient.mk _ a)) = _
    rw [← hspec, map_mul]
    congr 1
    exact eφ.apply_symm_apply t
  choose L hL using hlift
  classical
  let y : Fin h.m → c.fractionChart := fun i => if i ∈ Set.range σ then L (yT i) else 1
  have hyA : ∀ i, IsUnitMultipleOf (quotientStalkImage _ Q (y i)) (eφ.symm (yT i)) ∧ IsUnitMultipleOf (φ (quotientStalkImage _ Q (y i))) (yT i) := by
    intro i
    by_cases hi : i ∈ Set.range σ
    · simp only [y, if_pos hi]; exact hL _
    · simp only [y, if_neg hi]
      rw [hy1 i hi]
      unfold quotientStalkImage
      rw [map_one, map_one, map_one, map_one]
      exact ⟨isUnitMultipleOf_refl _, isUnitMultipleOf_refl _⟩
  have hprod : ∀ (δ : Fin r → ℕ), IsUnitMultipleOf (φ (∏ l, quotientStalkImage _ Q (L (xT l)) ^ δ l)) (∏ l, xT l ^ δ l) := by
    intro δ
    rw [map_prod]
    simp only [map_pow]
    exact isUnitMultipleOf_prod_pow _ _ (fun l => (hL (xT l)).2) δ
  refine ⟨r, s, fun l => L (xT l), y, σ, γ, α, b, fun i hi => by
    show (if i ∈ Set.range σ then L (yT i) else 1) = 1
    rw [if_neg hi], hα1, hγ1, hαN, hbN,
    ?_, ?_, ?_, ?_, ?_⟩
  · have := hreg
    exact IsRegularLocalRing.of_ringEquiv eφ.symm
  · refine isPartOfRegularSystemOfParameters_of_ringEquiv eφ.symm _ hrsp _ (fun i => ?_)
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; exact (hL _).1
    · simp only [Fin.append_right]; exact (hyA _).1
  · exact span_singleton_eq_of_bijective φ hφ hg (isUnitMultipleOf_refl _) (hprod γ)
  · exact span_singleton_eq_of_bijective φ hφ hπ (isUnitMultipleOf_refl _) (hprod α)
  · intro i
    refine span_singleton_eq_of_bijective φ hφ (hf i) (isUnitMultipleOf_refl _) ?_
    have h2 := isUnitMultipleOf_mul (hprod (b i)) (hyA i).2
    rw [← map_mul] at h2
    exact h2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
