import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TubePointLifts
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
variable (Vp : PerfectCompleteValuation p O)
variable {π : IdealSheaf k K} {U : PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltNorm_le_one (ξ x : WittVector p O) : untiltNorm Vp ξ x ≤ 1 := by
  unfold untiltNorm
  refine csInf_le (OrderBot.bddBelow _) ⟨1, ?_, map_one Vp.v⟩
  show x ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O))
  have h : WittVector.teichmuller p (1 : O) ∈ Ideal.span ({WittVector.teichmuller p 1, ξ} : Set (WittVector p O)) :=
    Ideal.subset_span (Set.mem_insert _ _)
  rw [Ideal.eq_top_of_isUnit_mem _ h (by rw [map_one]; exact isUnit_one)]
  exact Submodule.mem_top

variable (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (j : c.S →+* WittVector p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecializationOnChart : c.A →+* UntiltRing Vp (j (c.C.definingEquation p)) :=
  (Ideal.Quotient.lift (Ideal.span {c.C.definingEquation p}) ((Ideal.Quotient.mk _).comp j) (by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    show Ideal.Quotient.mk _ (j (d * c.C.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))).comp c.fch.ι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecializationOnChart_eq_mk (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    liftSpecializationOnChart Vp c j a = Ideal.Quotient.mk _ (j s) := by
  unfold liftSpecializationOnChart
  rw [RingHom.comp_apply, ← hs]
  rfl

variable [IsDomain (UntiltRing Vp (j (c.C.definingEquation p)))]

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftKernel : Ideal c.A := RingHom.ker (liftSpecializationOnChart Vp c j)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.instIsPrimeLiftKernel : (liftKernel Vp c j).IsPrime := RingHom.ker_isPrime _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSupport : Subalgebra k K := localizationAt c.A (liftKernel Vp c j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnit_liftSpecializationOnChart_of_mem_primeCompl : ∀ y : (liftKernel Vp c j).primeCompl,
    IsUnit ((algebraMap (UntiltRing Vp (j (c.C.definingEquation p))) (UntiltField Vp (j (c.C.definingEquation p)))).comp (liftSpecializationOnChart Vp c j) y) := by
  intro y
  have h : liftSpecializationOnChart Vp c j y ≠ 0 := fun h => y.2 (RingHom.mem_ker.mpr h)
  exact IsLocalization.map_units (UntiltField Vp _) (⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ : nonZeroDivisors (UntiltRing Vp _))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecialization : liftSupport Vp c j →+* UntiltField Vp (j (c.C.definingEquation p)) :=
  letI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt c.A (liftKernel Vp c j)
  haveI := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt c.A (liftKernel Vp c j) inferInstance
  IsLocalization.lift (M := (liftKernel Vp c j).primeCompl) (isUnit_liftSpecializationOnChart_of_mem_primeCompl Vp c j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecialization_mk (x : c.A) :
    liftSpecialization Vp c j ⟨x, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2⟩ =
      algebraMap _ (UntiltField Vp (j (c.C.definingEquation p))) (liftSpecializationOnChart Vp c j x) := by
  let _ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.algebraLocalizationAt c.A (liftKernel Vp c j)
  have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.isLocalization_localizationAt c.A (liftKernel Vp c j) inferInstance
  exact IsLocalization.lift_eq (M := (liftKernel Vp c j).primeCompl) (isUnit_liftSpecializationOnChart_of_mem_primeCompl Vp c j) x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecialization_eq_zero_iff (x : liftSupport Vp c j) : liftSpecialization Vp c j x = 0 ↔ ¬ IsUnitIn (liftSupport Vp c j) (x : K) := by
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A (liftKernel Vp c j) inferInstance x x.2
  have hb0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
  have e' : x * ⟨b, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2⟩ = ⟨a, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩ :=
    Subtype.ext e
  have he := congrArg (liftSpecialization Vp c j) e'
  rw [map_mul, liftSpecialization_mk, liftSpecialization_mk] at he
  have hgb : algebraMap _ (UntiltField Vp (j (c.C.definingEquation p))) (liftSpecializationOnChart Vp c j b) ≠ 0 := by
    have h : liftSpecializationOnChart Vp c j b ≠ 0 := fun h => hb (RingHom.mem_ker.mpr h)
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  have key : liftSpecialization Vp c j x = 0 ↔ a ∈ liftKernel Vp c j := by
    have h2 : liftSpecializationOnChart Vp c j a = 0 ↔ algebraMap _ (UntiltField Vp (j (c.C.definingEquation p))) (liftSpecializationOnChart Vp c j a) = 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).symm
    rw [RingHom.mem_ker, h2, ← he]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right hgb
  rw [key]
  constructor
  · rintro ha ⟨_, hx0, hxi⟩
    have e1 : x * ⟨(x : K)⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    have h3 := congrArg (liftSpecialization Vp c j) e1
    rw [map_mul, map_one, key.mpr ha, zero_mul] at h3
    exact zero_ne_one h3
  · intro hU
    by_contra ha
    apply hU
    have ha0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha
    have hx : (x : K) = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨x.2, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftSpecialization_algebraMap (x : k) : liftSpecialization Vp c j (algebraMap k (liftSupport Vp c j) x) =
    algebraMap _ (UntiltField Vp (j (c.C.definingEquation p))) (liftSpecializationOnChart Vp c j (algebraMap k c.A x)) :=
  liftSpecialization_mk Vp c j (algebraMap k c.A x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltRingNorm_le_one (hC : UntiltFieldIsValued Vp) (hD : IsDistinguished Vp (j (c.C.definingEquation p))) (x : UntiltRing Vp (j (c.C.definingEquation p))) :
    untiltRingNorm Vp (j (c.C.definingEquation p)) x ≤ 1 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [(hC _ hD).1]; exact untiltNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.untiltFieldNorm_liftSpecialization_lt_one (hC : UntiltFieldIsValued Vp) {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ) (hD : IsDistinguished Vp (j (c.C.definingEquation p)))
    {x : k} (hsc : ∀ R ∈ spec c.A, algebraMap k K x ∈ π R) :
    untiltFieldNorm Vp (j (c.C.definingEquation p)) (liftSpecialization Vp c j (algebraMap k (liftSupport Vp c j) x)) < 1 := by
  obtain ⟨hnO, -, hmulC, haddC, hN0, halg, -⟩ := hC _ hD
  let nn : c.A → ℝ≥0 := fun a => untiltRingNorm Vp (j (c.C.definingEquation p)) (liftSpecializationOnChart Vp c j a)
  have hmul : ∀ a b, nn (a * b) = nn a * nn b := fun a b => by
    simp only [nn]; rw [map_mul, ← halg, map_mul, hmulC, halg, halg]
  have hle : ∀ a, nn a ≤ 1 := fun a => untiltRingNorm_le_one Vp c j hC hD _
  have h0 : nn 0 = 0 := by simp only [nn]; rw [map_zero, ← halg, map_zero]; exact (hN0 0).2 rfl
  have h1 : nn 1 = 1 := by
    have e := hmul 1 1
    rw [mul_one] at e
    have hne : nn 1 ≠ 0 := by
      simp only [nn]; rw [map_one, ← halg, map_one]; exact fun h => one_ne_zero ((hN0 1).1 h)
    exact (mul_eq_left₀ hne).1 e.symm
  let q' : Ideal c.A :=
    { carrier := {a | nn a < 1}
      add_mem' := fun {a b} ha hb => by
        show nn (a + b) < 1
        refine lt_of_le_of_lt ?_ (max_lt ha hb)
        simp only [nn]; rw [map_add, ← halg, ← halg, ← halg, map_add]; exact haddC _ _
      zero_mem' := by show nn 0 < 1; rw [h0]; exact zero_lt_one
      smul_mem' := fun r a ha => by
        show nn (r * a) < 1
        rw [hmul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle r)) ha }
  have hq' : q'.IsPrime := ⟨fun h => by
      have : nn 1 < 1 := (Ideal.eq_top_iff_one q').1 h
      rw [h1] at this; exact lt_irrefl _ this, fun {a b} hab => by
      by_contra hn
      rw [not_or] at hn
      have ha : nn a = 1 := le_antisymm (hle a) (not_lt.1 hn.1)
      have hb : nn b = 1 := le_antisymm (hle b) (not_lt.1 hn.2)
      have : nn (a * b) < 1 := hab
      rw [hmul, ha, hb, mul_one] at this; exact lt_irrefl _ this⟩
  have hx := hsc _ ⟨q', hq', rfl⟩
  rw [c.pi _ ⟨q', hq', rfl⟩] at hx
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A q' hq' r r.2
  have hb1 : nn b = 1 := le_antisymm (hle b) (not_lt.1 hb)
  have e2 : algebraMap k c.A x * b = a * ∏ i, c.xA i ^ c.C.α i := Subtype.ext (by
    show algebraMap k K x * (b : K) = (a : K) * (((∏ i, c.xA i ^ c.C.α i : c.A)) : K)
    rw [← hr, ← e, Subalgebra.smul_def, smul_eq_mul]; ring)
  have hπ : nn (∏ i, c.xA i ^ c.C.α i) < 1 := by
    simp only [nn]
    rw [liftSpecializationOnChart_eq_mk Vp c j _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm, hnO,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp c.C hD j τ (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hL hD i hi)]
    exact hL.2.2
  have e3 := congrArg nn e2
  rw [hmul, hmul, hb1, mul_one] at e3
  rw [liftSpecialization_algebraMap, halg]
  exact e3.trans_lt (lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hπ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftPoint (hC : UntiltFieldIsValued Vp) {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ)
    (hD : IsDistinguished Vp (j (c.C.definingEquation p))) {mt : ℕ} (t : Fin mt → k) (hsc : ∀ R ∈ spec c.A, ∀ i, algebraMap k K (t i) ∈ π R) :
    UntiltPoint Vp k K t :=
  { ξ := j (c.C.definingEquation p), dist := hD, R := liftSupport Vp c j, η := liftSpecialization Vp c j, ker := liftSpecialization_eq_zero_iff Vp c j
    adm := fun i => untiltFieldNorm_liftSpecialization_lt_one Vp c j hC hL hD fun R hR => hsc R hR i
    bdd := fun x => by rw [liftSpecialization_algebraMap, (hC _ hD).2.2.2.2.2.1]; exact untiltRingNorm_le_one Vp c j hC hD _ }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.liftPoint_isChartLift (hC : UntiltFieldIsValued Vp) {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp c.C j τ)
    (hD : IsDistinguished Vp (j (c.C.definingEquation p))) {mt : ℕ} (t : Fin mt → k) (hsc : ∀ R ∈ spec c.A, ∀ i, algebraMap k K (t i) ∈ π R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) (liftPoint Vp c j hC hL hD t hsc) j τ := by
  have hAP : ∀ a ∈ c.A, a ∈ (liftPoint Vp c j hC hL hD t hsc).R := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ ha
  refine ⟨fun a ha => ⟨hAP a ha, ?_⟩, hL, fun a s hs => ⟨hAP _ a.2, ?_⟩⟩
  · show (liftPoint Vp c j hC hL hD t hsc).seminorm a ≤ 1
    unfold UntiltPoint.seminorm
    rw [dif_pos (hAP _ ha)]
    show (untiltFieldNorm Vp _ (liftSpecialization Vp c j ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ (⟨a, ha⟩ : c.A).2⟩) : ℝ) ≤ 1
    rw [liftSpecialization_mk, (hC _ hD).2.2.2.2.2.1]
    exact_mod_cast untiltRingNorm_le_one Vp c j hC hD _
  · show _ = liftSpecialization Vp c j ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ a.2⟩
    rw [liftSpecialization_mk, liftSpecializationOnChart_eq_mk Vp c j a s hs]
    rfl

end
end LiftSpecialization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
