import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ChartResidue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UntiltRingNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SameCenterUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem exists_toQuotient_eq_mk (c : ZariskiChart p π U) (a : c.A) : ∃ s : c.S, Ideal.Quotient.mk _ s = c.fch.ι a :=
  Ideal.Quotient.mk_surjective _

theorem valuation_constantCoeff_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) : Vp.v (WittVector.constantCoeff ξ) < 1 :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.v_coeff_zero_lt_one_of_isDistinguished hξ

theorem hasSameCenter_of_near {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hN : IsNear Vp C j j') (hd' : IsDistinguished Vp (j' (C.definingEquation p))) : HasSameCenter Vp j j' := by
  obtain ⟨ϖ, hϖ, h⟩ := hN
  intro s
  have hs := h s
  rw [Ideal.mem_span_singleton'] at hs
  obtain ⟨c0, hc0⟩ := hs
  obtain ⟨c1, rfl⟩ := Ideal.Quotient.mk_surjective c0
  rw [← map_mul, RingHom.comp_apply, ← map_sub, Ideal.Quotient.eq] at hc0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hc0
  have e : j' s - j s = c1 * WittVector.teichmuller p ϖ - b * j' (C.definingEquation p) := by rw [hb]; ring
  rw [e, map_sub, map_mul, map_mul]
  have h1 : Vp.v (WittVector.constantCoeff (WittVector.teichmuller p ϖ)) < 1 := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.constantCoeff_eq_coeff_zero, WittVector.teichmuller_coeff_zero]; exact hϖ
  have h2 : Vp.v (WittVector.constantCoeff (j' (C.definingEquation p))) < 1 := valuation_constantCoeff_lt_one_of_isDistinguished hd'
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one _)) h1
  · rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one _)) h2

theorem span_untiltGenerator_eq_span_definingEquation (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) :
    Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} := by
  have hd : IsDistinguished Vp (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C j τ hL.2.1
  have hFF : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) (c.C.definingEquation p) = c.fch.ι 0 := by
    rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨h0, e0⟩ := hL.2.2 0 (c.C.definingEquation p) hFF
  have : IsDomain (UntiltRing Vp P.ξ) := (hCy _ P.dist).2.1
  have hz : (⟨_, h0⟩ : P.R) = 0 := Subtype.ext (by simp)
  rw [hz, map_zero, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem] at e0
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 e0
  have hU : IsUnit u := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp P.ξ _ u P.dist hd (by rw [← hu, mul_comm])
  rw [← hu, mul_comm, Ideal.span_singleton_mul_right_unit hU]

theorem seminorm_eq_of_isChartLift (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (a : c.A) (s : c.S)
    (hs : Ideal.Quotient.mk _ s = c.fch.ι a) : P.seminorm (a : K) = untiltNorm Vp (j (c.C.definingEquation p)) (j s) := by
  obtain ⟨h, e⟩ := hL.2.2 a s hs
  have h' : (a : K) ∈ P.R := h
  have e' : P.η ⟨a, h'⟩ = algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ) (Ideal.Quotient.mk _ (j s)) := e.symm
  have hv : P.seminorm (a : K) = untiltFieldNorm Vp P.ξ (P.η ⟨a, h'⟩) := by unfold UntiltPoint.seminorm; rw [dif_pos h']
  rw [hv, e', Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy P.dist, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp (span_untiltGenerator_eq_span_definingEquation hCy hL)]

theorem mem_openUnitBallIdeal_iff (hCy : UntiltFieldIsValued Vp) (c : ZariskiChart p π U) {j : c.S →+* WittVector p O}
    (hd : IsDistinguished Vp (j (c.C.definingEquation p))) (a : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι a) :
    a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j) ↔
      untiltNorm Vp (j (c.C.definingEquation p)) (j s) < 1 := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.mem_normLtOneIdeal_iff, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart_of_toQuotient_eq Vp c j a s hs.symm, (hCy _ hd).1]

theorem openUnitBallIdeal_eq_of_hasSameCenter (hCy : UntiltFieldIsValued Vp) (c : ZariskiChart p π U) {j j' : c.S →+* WittVector p O} (hSameCenter : HasSameCenter Vp j j')
    (hd : IsDistinguished Vp (j (c.C.definingEquation p))) (hd' : IsDistinguished Vp (j' (c.C.definingEquation p))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd' c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j') := by
  ext a
  obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c a
  rw [mem_openUnitBallIdeal_iff hCy c hd a s hs, mem_openUnitBallIdeal_iff hCy c hd' a s hs]
  exact (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff_of_hasSameCenter hSameCenter hd hd' s).symm

theorem isCenter_localizationAt_openUnitBallIdeal_of_isChartLift (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P j τ) (hd : IsDistinguished Vp (j (c.C.definingEquation p))) :
    IsCenter P (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j))) := by
  set q := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c j) with hq
  have hA : ∀ a : c.A, (a : K) ∈ P.R ∧ P.seminorm a ≤ 1 := fun a => hL.1 a a.2
  have hv : ∀ a : c.A, a ∈ q ↔ P.seminorm a < 1 := fun a => by
    obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c a
    rw [hq, mem_openUnitBallIdeal_iff hCy c hd a s hs, seminorm_eq_of_isChartLift hCy hL a s hs]; exact_mod_cast Iff.rfl
  have hb1 : ∀ b : c.A, b ∉ q → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b).2 (not_lt.1 fun h => hb ((hv b).2 h))
  have hsub : localizationAt c.A q ≤ P.R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA ⟨x, hx⟩).1
    · exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.inv_mem_and_valuation_inv_eq_one_of_valuation_eq_one hCy P (hA b).1 (hb1 b hb)).2.1
  have hfr : ∀ f ∈ localizationAt c.A q, ∃ a b : c.A, b ∉ q ∧ f * (b : K) = a ∧ P.seminorm f = P.seminorm a := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationAt c.A q inferInstance f hf
    refine ⟨a, b, hb, e, ?_⟩
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (hsub hf) (hA b).1
    rw [e, hb1 b hb, mul_one] at h
    exact h.symm
  refine ⟨hsub, fun f hf => ?_⟩
  obtain ⟨a, b, hb, e, hva⟩ := hfr f hf
  refine ⟨by rw [hva]; exact (hA a).2, ?_⟩
  constructor
  · rintro hlt ⟨-, hf0, hfi⟩
    obtain ⟨a', b', -, -, hva'⟩ := hfr f⁻¹ hfi
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_mul hCy P (hsub hf) (hsub hfi)
    rw [mul_inv_cancel₀ hf0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_one hCy P] at h
    have h1 : P.seminorm f⁻¹ ≤ 1 := by rw [hva']; exact (hA a').2
    nlinarith [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P f, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg P f⁻¹]
  · intro hn
    by_contra hge
    apply hn
    have ha' : a ∉ q := fun h => hge (by rw [hva]; exact (hv a).1 h)
    have ha0 := coe_ne_zero_of_notMem ha'
    have hb0 := coe_ne_zero_of_notMem hb
    have hx : f = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨hf, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (le_localizationAt _ _ b.2) (inv_mem_localizationAt _ _ ha')

theorem seminorm_eq_untiltFieldNorm_eval (P : UntiltPoint Vp Λ K t) (x : P.R) : P.seminorm (x : K) = untiltFieldNorm Vp P.ξ (P.η x) := by
  unfold UntiltPoint.seminorm; rw [dif_pos x.2]

theorem untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter (hCy : UntiltFieldIsValued Vp) {c : ZariskiChart p π U} {P : UntiltPoint Vp Λ K t} {jP jj : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id Λ K) P jP τ) (hSameCenter : HasSameCenter Vp jP jj)
    (hdd : IsDistinguished Vp (jj (c.C.definingEquation p))) (i : Fin m) :
    untiltFieldNorm Vp (jj (c.C.definingEquation p)) (algebraMap _ (UntiltField Vp (jj (c.C.definingEquation p)))
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj (algebraMap Λ c.A (t i)))) < 1 := by
  have hd : IsDistinguished Vp (jP (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished Vp c.n c.S c.C jP τ hL.2.1
  obtain ⟨s, hs⟩ := exists_toQuotient_eq_mk c (algebraMap Λ c.A (t i))
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart_of_toQuotient_eq Vp c jj _ s hs.symm, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltFieldNorm_algebraMap hCy hdd,
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.untiltNorm_lt_one_iff_of_hasSameCenter hSameCenter hd hdd s]
  have hv := seminorm_eq_of_isChartLift hCy hL _ s hs
  have hP := seminorm_eq_untiltFieldNorm_eval P (algebraMap Λ P.R (t i))
  have he : ((algebraMap Λ P.R (t i) : P.R) : K) = ((algebraMap Λ c.A (t i) : c.A) : K) := by simp
  rw [he, hv] at hP
  have h2 : (untiltFieldNorm Vp P.ξ (P.η (algebraMap Λ P.R (t i))) : ℝ) < 1 := by exact_mod_cast P.adm i
  rw [← hP] at h2
  exact_mod_cast h2

theorem untiltFieldNorm_residueOfChart_algebraMap_le_one (hCy : UntiltFieldIsValued Vp) (c : ZariskiChart p π U) (jj : c.S →+* WittVector p O)
    (hdd : IsDistinguished Vp (jj (c.C.definingEquation p))) (a : Λ) :
    untiltFieldNorm Vp (jj (c.C.definingEquation p)) (algebraMap _ (UntiltField Vp (jj (c.C.definingEquation p)))
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj (algebraMap Λ c.A a))) ≤ 1 := by
  rw [(hCy _ hdd).2.2.2.2.2.1]
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy hdd _

theorem exists_untiltPoint_isChartLift_of_lift (hCy : UntiltFieldIsValued Vp) (c : ZariskiChart p π U) {jj : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hj : IsLift Vp c.C jj τ) (hdd : IsDistinguished Vp (jj (c.C.definingEquation p)))
    (hadm : ∀ i, untiltFieldNorm Vp (jj (c.C.definingEquation p)) (algebraMap _ (UntiltField Vp (jj (c.C.definingEquation p)))
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj (algebraMap Λ c.A (t i)))) < 1) :
    ∃ Q : UntiltPoint Vp Λ K t, Q.ξ = jj (c.C.definingEquation p) ∧ IsChartLift c (AlgHom.id Λ K) Q jj τ ∧
      IsCenter Q (localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hdd c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj))) ∧
      (∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → Q.seminorm (a : K) = untiltNorm Vp (jj (c.C.definingEquation p)) (jj s)) ∧
      Q.R ∈ spec c.A := by
  have : IsDomain (UntiltRing Vp (jj (c.C.definingEquation p))) := (hCy _ hdd).2.1
  set e0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart Vp c jj with he0
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltPointOfLocalization c.A e0 t hdd hadm (untiltFieldNorm_residueOfChart_algebraMap_le_one hCy c jj hdd), rfl, ⟨fun a ha => ?_, hj,
    fun a s hs => ?_⟩, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltPoint_center_mem_spec hCy hdd c.A e0 t hadm (untiltFieldNorm_residueOfChart_algebraMap_le_one hCy c jj hdd)).1,
    fun a s hs => ?_, ⟨_, inferInstance, rfl⟩⟩
  · refine ⟨le_localizationAt _ _ ha, ?_⟩
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltPoint_valuation_coe hCy hdd c.A e0 t hadm (untiltFieldNorm_residueOfChart_algebraMap_le_one hCy c jj hdd) ⟨a, ha⟩
    simp only [AlgHom.id_apply]
    rw [h]
    exact_mod_cast Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltRingNorm_le_one hCy hdd _
  · refine ⟨le_localizationAt _ _ a.2, ?_⟩
    have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.localizationLift_coe c.A e0 a
    rw [he0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart_of_toQuotient_eq Vp c jj a s hs.symm] at h
    exact h.symm
  · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.untiltPoint_valuation_coe hCy hdd c.A e0 t hadm (untiltFieldNorm_residueOfChart_algebraMap_le_one hCy c jj hdd) a, he0,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart_of_toQuotient_eq Vp c jj a s hs.symm, (hCy _ hdd).1]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
