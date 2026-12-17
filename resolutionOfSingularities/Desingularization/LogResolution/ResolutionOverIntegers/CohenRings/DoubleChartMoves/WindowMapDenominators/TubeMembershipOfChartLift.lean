import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointTilts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UntiltTubePoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.ChartReadingBallPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal

universe u

namespace UntiltPointOfRingHom
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.UntiltPointOfRingHom.exists_isCenter_of_le (hC : UntiltFieldIsValued Vp) (P : UntiltPoint Vp k K tt) (A : Subalgebra k K)
    (hA : ∀ a ∈ A, a ∈ P.R ∧ P.seminorm a ≤ 1) : ∃ R ∈ spec A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  have hAP : ∀ a ∈ A, a ∈ P.R := fun a ha => (hA a ha).1
  have hAball : A ≤ unitBall hC P := fun a ha => hA a ha
  have := isLocalRing_unitBall hC P
  let q' : Ideal A := Ideal.comap (Subalgebra.inclusion hAball).toRingHom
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
  have hmem : ∀ a : A, a ∈ q' ↔ P.seminorm a < 1 := by
    intro a
    show (Subalgebra.inclusion hAball a) ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_iff_isUnit]
    change ¬ IsUnitIn _ (a : K) ↔ _
    rw [hU1 a (hA a a.2).1 (hA a a.2).2]
    exact ⟨fun h => lt_of_le_of_ne (hA a a.2).2 h, fun h h' => h.ne h'⟩
  let R : Subalgebra k K := localizationAt A q'
  have hRsp : R ∈ spec A := ⟨q', hq', rfl⟩
  have hb1 : ∀ b : A, b ∉ q' → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hmem b).2 h))
  have hRP : R ≤ P.R := by
    show localizationAt A q' ≤ P.R
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP x hx
    · exact (isUnitIn_support_of_seminorm_ne_zero hC P (hAP b b.2) (by rw [hb1 b hb]; exact one_ne_zero)).2.2
  have hle1 : ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f = 1 → IsUnitIn R f) := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q' hq' f hf
    have hfa : P.seminorm f = P.seminorm a := by
      have := seminorm_mul hC P (hRP hf) (hAP b b.2)
      rw [e, hb1 b hb, mul_one] at this
      exact this.symm
    refine ⟨hfa ▸ (hA a a.2).2, fun hf1 => ?_⟩
    have ha : a ∉ q' := fun h => by
      have := (hmem a).1 h
      rw [← hfa, hf1] at this
      exact lt_irrefl _ this
    have hf0 : f ≠ 0 := fun h => by
      rw [h, seminorm_zero hC P] at hf1
      exact zero_ne_one hf1
    have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    refine ⟨hf, hf0, ?_⟩
    have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q' ha)
  have hcR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
    refine ⟨hRP, fun f hf => ⟨(hle1 f hf).1, fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · have hi := seminorm_inv_mul_self hC P (isUnitIn_of_le hRP hU)
      have h2 := (hle1 _ hU.2.2).1
      nlinarith [seminorm_nonneg hC P f, seminorm_nonneg hC P f⁻¹]
    · by_contra h
      exact hnU ((hle1 f hf).2 (le_antisymm (hle1 f hf).1 (not_lt.1 h)))
  exact ⟨R, hRsp, hcR⟩

end
end UntiltPointOfRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.memTubeOfChartLift (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : MemTubeOfChartLift Λ p κ red s t φ := by
  intro _ K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D P₁ j₁ τ₁ hP hL
  have hC : UntiltFieldIsValued Vp := hStd.2.2.2.2.2
  obtain ⟨hPX, hP1, ⟨Rv, hRV, hcR⟩, hlt⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hStd.2.2.1.2.2.2
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isCenter_of_dominates P₁ hcR hd₀
  refine ⟨⟨hPX, hP1, ⟨R₀, hR₀, hc₀⟩, hlt⟩, ?_⟩
  obtain ⟨Rc, hRc, hcc⟩ := UntiltPointOfRingHom.exists_isCenter_of_le hC P₁ D.c.A hL.1
  obtain ⟨R₁, hR₁, hd₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_dominates_of_mem_normalizedBlowup (hVW.1 (D.c.sub hRc))
  have hc₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isCenter_of_dominates P₁ hcc hd₁
  set mm : D.c.S := ∏ i, D.c.C.coord i ^ D.c.C.α i with hmm
  set g : K' := ((∏ i, D.c.xA i ^ D.c.C.α i : D.c.A) : K') with hg
  have hpi : pullback X'.F.X X'.F.π Rc = spanIn Rc {g} := D.c.pi Rc hRc
  have hgR : g ∈ Rc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hRc (∏ i, D.c.xA i ^ D.c.C.α i : D.c.A).2
  have e1 : P₁.seminorm g = (untiltNorm Vp P₁.ξ (j₁ mm) : ℝ) := UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL _ mm (UntiltChartLift.toQuotient_prod_coordinate_pow_exponent D.c).symm
  have e2 := UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp D.c.C P₁.dist j₁ τ₁ (fun i hi => UntiltChartLift.untiltNorm_lift_coord Vp hL.2.1 P₁.dist i hi)
  have hPg : P₁.seminorm g = (Vp.v (∏ i, τ₁ i ^ D.c.C.α i) : ℝ) := by rw [e1, e2]
  have hbdd : BddAbove {y | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R ∧ ∃ f ∈ X'.F.π R, y = P₁.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro y ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR' hf)).1
  have hup : ∀ R' ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R' → ∀ f ∈ X'.F.π R', P₁.seminorm f ≤ P₁.seminorm g := by
    intro R' hR' hc' f hf
    have e := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_isCenter_of_isCenter hC X'.F.var P₁ hR' hR₁ hc' hc₁
    subst e
    have hfm : f ∈ pullback X'.F.X X'.F.π Rc := Submodule.subset_span ⟨R', hR', hd₁, hf⟩
    rw [hpi] at hfm
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn hC P₁ hcc.1 (fun f hf => (hcc.2 f hf).1)
      (Set.singleton_subset_iff.2 (hcc.1 hgR)) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P₁ g) (fun t ht => by rw [ht]) f hfm
  have hne : {y | ∃ R ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P₁ R ∧ ∃ f ∈ X'.F.π R, y = P₁.seminorm f}.Nonempty :=
    ⟨_, R₁, hR₁, hc₁, _, X'.F.pπ R₁ hR₁, rfl⟩
  have hupper : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P₁ ≤ P₁.seminorm g :=
    csSup_le hne (by rintro y ⟨R', hR', hc', f, hf, rfl⟩; exact hup R' hR' hc' f hf)
  have hlow : P₁.seminorm g ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P₁ := by
    have hgm : g ∈ pullback X'.F.X X'.F.π Rc := by
      rw [hpi]
      exact Submodule.subset_span rfl
    have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P₁ :=
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hC P₁ _).trans (le_csSup hbdd ⟨R₁, hR₁, hc₁, _, X'.F.pπ R₁ hR₁, rfl⟩)
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_le_of_mem_spanIn hC P₁ hcc.1 (fun f hf => (hcc.2 f hf).1) ?_ hb0 ?_ g hgm
    · rintro f ⟨R', hR', hd, hf⟩
      exact hcc.1 (hd.1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR' hf))
    · rintro f ⟨R', hR', hd, hf⟩
      exact le_csSup hbdd ⟨R', hR', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isCenter_of_dominates P₁ hcc hd, f, hf, rfl⟩
  rw [le_antisymm hupper hlow, hPg]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
