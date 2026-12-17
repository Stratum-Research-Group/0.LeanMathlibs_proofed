import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IdealNormOfResidueLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ResidueImageIntegrallyClosedOffBoundary : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F → ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
    IsResidueMap O ρ → ∀ R ∈ F.X, (1 : K) ∈ F.π R → R ≤ O → ∀ x : KH, IsIntegral (residueSubalgebra O ρ R) x → x ∈ residueSubalgebra O ρ R

variable {p}

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem spanIn_subset {R : Subalgebra k L} {G : Set L} (hG : G ⊆ R) : spanIn R G ⊆ R := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hG hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem a.2 hx

theorem exists_isUnitIn_of_one_mem_spanIn {S : Subalgebra k L} (hS : IsLocalSubalgebra S) {G : Set L} (hG : G ⊆ S) (h1 : (1 : L) ∈ spanIn S G) :
    ∃ g ∈ G, IsUnitIn S g := by
  by_contra hne
  push Not at hne
  exact (forall_mem_spanIn_not_isUnitIn hS (fun g hg => ⟨hG hg, hne g hg⟩) 1 h1).2 ⟨one_mem _, one_ne_zero, by simp [one_mem]⟩

theorem isIntegral_of_le {S T : Subalgebra k L} (h : S ≤ T) {x : L} (hx : IsIntegral S x) : IsIntegral T x := by
  obtain ⟨q, hm, hq⟩ := hx
  refine ⟨q.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  have e : (algebraMap T L).comp (Subalgebra.inclusion h).toRingHom = algebraMap S L := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map]
  erw [e]
  exact hq

end

theorem exists_residueSubalgebra_eq_of_one_mem_boundaryIdeal (hN : ResidueImageIntegrallyClosedOffBoundary.{u} p) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (hF : IsAdmissibleFrame p true F) {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K))
    (hD : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D) {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : F.IsBlowupModel W) {O : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hOD : O ∈ D 0)
    {KH : Type u} [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] {ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH}
    (hρ : IsResidueMap O ρ) {FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0} (hFH : IsComponentFrame F W O ρ FH)
    {S1 : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH} (hS1X : S1 ∈ FH.X) (h1 : (1 : KH) ∈ FH.π S1) :
    ∃ R ∈ W, R ∈ F.X ∧ (1 : K) ∈ F.π R ∧ R ≤ O ∧ residueSubalgebra O ρ R = S1 := by
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.idealSheafAxioms p
  obtain ⟨hWv, -, -, hπW, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var hW
  have hOv : IsValuationSubalgebra O := ((hD.1 0).2 O hOD).2.1.1
  rw [hFH.2.1 _ hS1X] at h1
  have hS1' : S1 ∈ normalizedClosure W O ρ := by rw [← hFH.1]; exact hS1X
  obtain ⟨A, -, hAW, hAO, Q, hQ, rfl⟩ := hS1'
  have hAB : residueSubalgebra O ρ A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := ↥(residueSubalgebra O ρ A)) (A := KH) (x := ⟨x, hx⟩))
  have hl1 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_localizationAt hQ
  obtain ⟨P, hP, hRO, hle, hdom, -⟩ := exists_isPrime_dominates_residueSubalgebra_localizationAt hρ hAO hl1 (hAB.trans (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.le_localizationAt _ Q))
  have hRW : localizationAt A P ∈ W := hAW ⟨P, hP, rfl⟩
  have hlR := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP
  have hπsub : ∀ R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, pullback F.X F.π R' ⊆ R' := fun R' => spanIn_subset (by
    rintro f ⟨R0, hR0, hd0, hf⟩
    exact hd0.1 ((hI.at_pt (isOpenSubspace_self F.var) F.idl hR0).1 hf))
  obtain ⟨-, ⟨x, RY, hRY, hRYO, hxJ, hall, rfl⟩, hu⟩ := exists_isUnitIn_of_one_mem_spanIn hl1 (by
    rintro z ⟨x, RY, -, -, hx, hall, rfl⟩; exact hall x (hπsub RY hx)) h1
  have hinst : IsLocalRing ↥(localizationAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) Q) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hl1
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates (localizationAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) Q)
  have hresY : residueSubalgebra O ρ RY ≤ localizationAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) Q := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hall y hy
  have hleY : RY ≤ localizationAt A P := le_of_residueSubalgebra_le_of_dominates hρ hOv hWv hRY hRW hRYO hRO hlR hV (hresY.trans hVd.1) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.dominates_trans hVd hdom)
  have hxR : (x : K) ∈ pullback F.X F.π (localizationAt A P) := by
    rw [hI.gen hWv hπW.1 hRY hRW hleY]; exact Submodule.subset_span hxJ
  have hxR' : (x : K) ∈ localizationAt A P := hπsub _ hxR
  have hxu : IsUnitIn (localizationAt A P) (x : K) :=
    (isUnitIn_residueSubalgebra_iff hρ hRO hlR hxR').1 ((isUnitIn_iff_of_dominates hdom (apply_mem_residueSubalgebra hRO hxR')).1 hu)
  have h1R : (1 : K) ∈ pullback F.X F.π (localizationAt A P) := by
    have hsp := (hI.at_pt (isOpenSubspace_self hWv) hπW.1 hRW).2.1
    rw [← hsp]
    have := Submodule.smul_mem (Submodule.span (localizationAt A P) (pullback F.X F.π (localizationAt A P)))
      (⟨(x : K)⁻¹, hxu.2.2⟩ : localizationAt A P) (Submodule.subset_span hxR)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hxu.2.1] at this
  obtain ⟨hRX, h1X⟩ := (hiff _).1 ⟨hRW, h1R⟩
  have hnorm := hN K F hF D hD O hOD KH ρ hρ _ hRX h1X hRO
  have hAR : residueSubalgebra O ρ A ≤ residueSubalgebra O ρ (localizationAt A P) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    exact Subalgebra.mem_map.2 ⟨y, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P hy, rfl⟩
  have hBR : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A) ≤ residueSubalgebra O ρ (localizationAt A P) :=
    Algebra.adjoin_le fun z hz => hnorm z (isIntegral_of_le hAR hz)
  have hge : localizationAt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) Q ≤ residueSubalgebra O ρ (localizationAt A P) := by
    intro z hz
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt hQ).1 hz
    have hbu : IsUnitIn (residueSubalgebra O ρ (localizationAt A P)) (b : KH) := by
      by_contra hn
      have hnb := (hdom.2 ⟨hBR b.2, hn⟩).2
      exact hnb ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.le_localizationAt _ Q b.2, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.coe_ne_zero_of_not_mem hb,
        (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.mem_localizationAt hQ).2 ⟨1, b, hb, by simp⟩⟩
    rw [div_eq_mul_inv]; exact mul_mem (hBR a.2) hbu.2.2
  exact ⟨localizationAt A P, hRW, hRX, h1X, hRO, le_antisymm hle hge⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
