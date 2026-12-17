import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.LiftSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SeparatedBallLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal
universe u

namespace LiftSpecialization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_untiltPoint_mem_untiltTube_isChartLift {l : ℕ} (F : EquivariantBoundaryVariety k K l) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t) (V : PointSpace k K)
    (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V) (j : c.S →+* WittVector p O)
    (τ : Fin c.n → O) (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ) (hD : IsDistinguished Vp (j (c.C.definingEquation p))) :
    ∃ P : UntiltPoint Vp k K t, P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  haveI : IsDomain (UntiltRing Vp (j (c.C.definingEquation p))) := (hC _ hD).2.1
  have hsc' : ∀ R ∈ spec c.A, ∀ i, algebraMap k K (t i) ∈ pullback F.X F.π R := by
    intro R hR i
    obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
    subst hWJ
    obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 (c.sub hR))
    exact Submodule.subset_span ⟨R₀, hR₀, hd₀, hsc R₀ hR₀ i⟩
  let P : UntiltPoint Vp k K t := liftPoint Vp c j hC hL hD t hsc'
  have hsp : P.R ∈ spec c.A := ⟨_, inferInstance, rfl⟩
  have hAP : ∀ a ∈ c.A, a ∈ P.R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha
  have hLO : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ := liftPoint_isChartLift Vp c j hC hL hD t hsc'
  have hA : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := hLO.1
  refine ⟨P, ?_, hLO⟩
  set mm : c.A := ∏ i, c.xA i ^ c.C.α i with hmm
  set g : K := (mm : K) with hg
  have hgP : g ∈ P.R := hAP _ mm.2
  have hPg : P.seminorm g = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := seminorm_coordinate_monomial_eq hC hLO
  have hg1 : P.seminorm g < 1 := by rw [hPg]; exact_mod_cast hL.2.2
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hM
  subst hWJ
  have hgpos : P.seminorm g ≠ 0 := by
    rw [hPg]; exact NNReal.coe_ne_zero.2 (fun h0 => hL.2.1 (Vp.eq_zero _ h0))
  have hgU : IsUnitIn P.R g := isUnitIn_support_of_seminorm_ne_zero hC P hgP hgpos
  have h1 : (1 : K) ∈ pullback F.X F.π P.R := by
    rw [c.pi P.R hsp]
    change (1 : K) ∈ Submodule.span P.R {g}
    have := Submodule.smul_mem (Submodule.span P.R {g}) (⟨g⁻¹, hgU.2.2⟩ : P.R) (Submodule.subset_span rfl)
    have e : ((⟨g⁻¹, hgU.2.2⟩ : P.R) : K) * g = 1 := inv_mul_cancel₀ hgU.2.1
    rwa [Subalgebra.smul_def, smul_eq_mul, e] at this
  haveI := isLocalRing_support hC P
  obtain ⟨hPX, hP1⟩ := mem_space_of_mem_normalizedBlowup F hJ (S := P.R) (hVW.1 (c.sub hsp)) h1
  have hAball : c.A ≤ unitBall hC P := fun a ha => hA a ha
  haveI := isLocalRing_unitBall hC P
  let q' : Ideal c.A := Ideal.comap (Subalgebra.inclusion hAball).toRingHom
    (IsLocalRing.maximalIdeal (unitBall hC P))
  have hq' : q'.IsPrime := Ideal.IsPrime.comap _
  have hU1 : ∀ a : K, a ∈ P.R → P.seminorm a ≤ 1 → (IsUnitIn (unitBall hC P) a ↔ P.seminorm a = 1) := by
    intro a haP ha1
    constructor
    · intro hu
      have hb : a⁻¹ ∈ P.R ∧ P.seminorm a⁻¹ ≤ 1 := hu.2.2
      have hi := seminorm_inv_mul_self hC P ⟨haP, hu.2.1, hb.1⟩
      have := hb.2
      nlinarith [seminorm_nonneg hC P a, seminorm_nonneg hC P a⁻¹]
    · exact isUnitIn_unitBall_of_seminorm_eq_one hC P haP
  have hmem : ∀ a : c.A, a ∈ q' ↔ P.seminorm a < 1 := by
    intro a
    show (Subalgebra.inclusion hAball a) ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    change ¬ IsUnitIn _ (a : K) ↔ _
    rw [hU1 a (hA a a.2).1 (hA a a.2).2]
    exact ⟨fun h => lt_of_le_of_ne (hA a a.2).2 h, fun h h' => h.ne h'⟩
  let R : Subalgebra k K := localizationAt c.A q'
  have hRsp : R ∈ spec c.A := ⟨q', hq', rfl⟩
  have hRV : R ∈ V := c.sub hRsp
  have hb1 : ∀ b : c.A, b ∉ q' → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hmem b).2 h))
  have hRP : R ≤ P.R := by
    show localizationAt c.A q' ≤ P.R
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP x hx
    · exact (isUnitIn_support_of_seminorm_ne_zero hC P (hAP b b.2) (by rw [hb1 b hb]; exact one_ne_zero)).2.2
  have hle1 : ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f = 1 → IsUnitIn R f) := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A q' hq' f hf
    have hfa : P.seminorm f = P.seminorm a := by
      have := seminorm_mul hC P (hRP hf) (hAP b b.2)
      rw [e, hb1 b hb, mul_one] at this
      exact this.symm
    refine ⟨hfa ▸ (hA a a.2).2, fun hf1 => ?_⟩
    have ha : a ∉ q' := fun h => by have := (hmem a).1 h; rw [← hfa, hf1] at this; exact lt_irrefl _ this
    have hf0 : f ≠ 0 := fun h => by rw [h, seminorm_zero hC P] at hf1; exact zero_ne_one hf1
    have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    refine ⟨hf, hf0, ?_⟩
    have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt c.A q' ha)
  have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
    refine ⟨hRP, fun f hf => ⟨(hle1 f hf).1, fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · have hi := seminorm_inv_mul_self hC P (isUnitIn_of_le hRP hU)
      have h2 := (hle1 _ hU.2.2).1
      nlinarith [seminorm_nonneg hC P f, seminorm_nonneg hC P f⁻¹]
    · by_contra h
      exact hnU ((hle1 f hf).2 (le_antisymm (hle1 f hf).1 (not_lt.1 h)))
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hcR hd₀
  refine ⟨hPX, hP1, ⟨R, hRV, hcR⟩, ?_⟩
  refine lt_of_le_of_lt (csSup_le ⟨_, R₀, hR₀, hc₀, _, F.pπ R₀ hR₀, rfl⟩ ?_) hg1
  rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have e := eq_of_isCenter_of_isCenter hC F.var P hR₁ hR₀ hc₁ hc₀
  subst e
  have hfm : f ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
  rw [c.pi R hRsp] at hfm
  exact seminorm_le_of_mem_spanIn hC P hRP (fun f hf => (hle1 f hf).1) (Set.singleton_subset_iff.2 hgP)
    (seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm

end
end LiftSpecialization

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.untiltPointsInTubeUnderPointHyp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UntiltPointsInTubeUnderPointHyp Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs
  intro c P₀ j₀ j τ₀ τ _ _ hL hD _ _
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_untiltPoint_mem_untiltTube_isChartLift X'.F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase (by have := hW.noeth; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing Λ) F₀.algebraMap_mem_boundaryIdeal X') V hs.2.2.1.2.2.2 c j τ hL hD

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.tubePointsLiftUnderPointHyp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TubePointsLiftUnderPointHyp Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs
  exact fun P hP => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_isChartLift_of_mem_untiltTube hs.2.1 X'.F V hs.2.2.1.2.2.2 P hP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ballReadOfResidueStandingHyp_of_existsLiftNear (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupIsVariety Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BallReadOfResidueStandingHyp Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs
  intro c P Q j τ r strict hP hr hs' hQ
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hs.2.2.1.2.2.2
  have hW : IsNormalVariety W := by
    rw [hWJ]
    exact (hN K' l X'.F X'.F.X J X'.F.var X'.F.inv hJ.1 hJ.2.1).1
  have hsep : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := fun R hR R' hR' O hO d d' =>
    hW.2 R (hVW.1 hR) R' (hVW.1 hR') O hO d d'
  exact hB K' K' p O Vp hs.2.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) (pullback X'.F.X X'.F.π) V hsep (AlgHom.id Λ K') c P Q j τ r
    strict hP hr hs' hQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
