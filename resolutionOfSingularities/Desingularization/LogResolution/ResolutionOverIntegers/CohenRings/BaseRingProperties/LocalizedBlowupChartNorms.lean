import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.ChartPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.NormalizedBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionIdealRefinement
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S]

theorem normAt_eq_of_mk_eq {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) {s s' : S}
    (h : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s = Ideal.Quotient.mk _ s') : normAt V C j s = normAt V C j s' :=
  (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.2.1 _ _ (by rw [← map_sub]; exact map_mem_span_singleton j (Ideal.Quotient.eq.1 h))

theorem normAt_mul {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) (s s' : S) :
    normAt V C j (s * s') = normAt V C j s * normAt V C j s' := by
  rw [normAt, map_mul, (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.1]

theorem normAt_le_one {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) (s : S) : normAt V C j s ≤ 1 :=
  (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.1 _

theorem normAt_eq_one_of_isUnit {C : StrictLogChart p n S} {j : S →+* WittVector p O} (hj : LiesOnChart V C j) {s : S} (hs : IsUnit s) :
    normAt V C j s = 1 :=
  (ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation).2.2.2.2.2.2.2.2.2.1 _ (hs.map j)

theorem iSup_coe_eq_coe_finset_sup {α : Type*} (s : Finset α) (g : α → ℝ≥0) : ⨆ f ∈ s, (g f : ℝ) = (s.sup g : ℝ≥0) := by
  simp only [← NNReal.coe_iSup, NNReal.coe_inj]
  have hb : ∀ f, ⨆ _ : f ∈ s, g f ≤ s.sup g := fun f => ciSup_le' fun h => Finset.le_sup h
  refine le_antisymm (ciSup_le' hb) (Finset.sup_le fun f hf => le_ciSup_of_le ⟨_, Set.forall_mem_range.2 hb⟩ f ?_)
  rw [ciSup_pos hf]

variable {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K] {sd : DoubleChartSide p C κ k K}
  {Rs : Subalgebra k K} {sc sc₁ : LogLiftChart sd Rs} {θ : sc.S' →+* sc₁.S'}

namespace LogLiftChart.IsCompletedLocalizationOf

theorem coord_eq (h : sc.IsCompletedLocalizationOf sc₁ θ) (i : Fin n) : sc₁.C'.coord i = θ (sc.C'.coord i) := by rw [StrictLogChart.coord, h.2.1]; rfl

theorem prod_coord_pow_eq (h : sc.IsCompletedLocalizationOf sc₁ θ) (μ : Fin n → ℕ) : ∏ l, sc₁.C'.coord l ^ μ l = θ (∏ l, sc.C'.coord l ^ μ l) := by
  simp only [map_prod, map_pow, h.coord_eq]

theorem monomial_eq (h : sc.IsCompletedLocalizationOf sc₁ θ) : sc₁.C'.monomial = θ sc.C'.monomial := by rw [StrictLogChart.monomial, h.prod_coord_pow_eq, h.2.2.2.1]; rfl

theorem definingEquation_eq (h : sc.IsCompletedLocalizationOf sc₁ θ) : sc₁.C'.definingEquation p = θ (sc.C'.definingEquation p) := by
  rw [StrictLogChart.definingEquation, StrictLogChart.definingEquation, h.monomial_eq, h.2.2.2.2.1, map_sub, map_mul, map_natCast]

theorem isLift_comp (h : sc.IsCompletedLocalizationOf sc₁ θ) {j : sc₁.S' →+* WittVector p O} {τ : Fin n → O} (hj : IsLift V sc₁.C' j τ) :
    IsLift V sc.C' (j.comp θ) τ :=
  ⟨fun i hi => by simpa only [RingHom.comp_apply, h.coord_eq] using hj.1 i (h.2.2.1 ▸ hi), h.2.2.2.1 ▸ hj.2⟩

theorem normAt_comp (h : sc.IsCompletedLocalizationOf sc₁ θ) (j : sc₁.S' →+* WittVector p O) (s : sc.S') :
    normAt V sc.C' (j.comp θ) s = normAt V sc₁.C' j (θ s) := by
  rw [DoubleChartCorrespondence.normAt, DoubleChartCorrespondence.normAt, h.definingEquation_eq]; rfl

theorem isJacobianDeterminant_map (h : sc.IsCompletedLocalizationOf sc₁ θ) {Del : sc.S'} (hT : IsJacobianDeterminant V sc.L Del) : IsJacobianDeterminant V sc₁.L (θ Del) := by
  intro j' τ' J' E hj hJ hE0 hE
  refine hT (j'.comp θ) τ' (J'.comp θ) E (h.isLift_comp hj) ⟨fun s => hJ.1 _, fun i => ?_⟩ hE0 fun i => ?_
  · have := hJ.2 i
    simp only [StrictLogChart.logFactor, h.coord_eq, h.2.2.1] at this ⊢
    simpa only [RingHom.comp_apply, apply_ite θ, map_one] using this
  · simpa only [h.1, RingHom.comp_apply] using hE i

theorem isUnit_inclusion (h : sc.IsCompletedLocalizationOf sc₁ θ) (hle : sc.A' ≤ sc₁.A') {u : sc.A'} (hu : IsUnit (sc.familyProperties.ι u)) :
    IsUnit (sc₁.familyProperties.ι (Subalgebra.inclusion hle u)) := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι u)
  obtain ⟨_, h'⟩ := h.2.2.2.2.2.2.2.2.2
  rw [← h' u s hs]
  exact ((LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation _ (hs ▸ hu)).map θ).map _

end LogLiftChart.IsCompletedLocalizationOf

theorem isLocalizedBlowupChart_of_isLocalizationAway (h : sc.IsCompletedLocalizationOf sc₁ θ) (h0 : sc₁.f₀ = sc.f₀) (ha : sc.IsLocalizationAway sc₁)
    (hb : ∀ hle : sc.A' ≤ sc₁.A', ∀ a : sc.A', ∃ u : sc.A', IsUnit (sc₁.familyProperties.ι (Subalgebra.inclusion hle u)) ∧
      (u : K) ∈ normalizedBlowupChart sd.R (sd.T : Set K) sc.f₀ ∧ (u : K) * a ∈ normalizedBlowupChart sd.R (sd.T : Set K) sc.f₀) : sc₁.IsLocalizedBlowupChart := by
  obtain ⟨hle, -⟩ := h.2.2.2.2.2.2.2.2.2
  obtain ⟨f, ⟨hf, hfu⟩, hA⟩ := ha
  intro a
  obtain ⟨m, hm⟩ := hA a a.2
  obtain ⟨u₁, a1, a2, a3⟩ := hb hle ⟨_, hm⟩
  obtain ⟨u₂, b1, b2, b3⟩ := hb hle f
  refine ⟨Subalgebra.inclusion hle u₁ * (Subalgebra.inclusion hle u₂ * ⟨f, hf⟩) ^ m, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_mul]; exact a1.mul ((b1.mul (hfu.map _)).pow m)
  · rw [h0]; exact mul_mem a2 (pow_mem b3 m)
  · rw [h0]
    convert mul_mem a3 (pow_mem b2 m) using 1
    show (u₁ : K) * (u₂ * f) ^ m * a = u₁ * (a * f ^ m) * u₂ ^ m
    ring

theorem LogLiftChart.IsLocalizedBlowupChart.of_isCompletedLocalizationOf (hb : sc.IsLocalizedBlowupChart) (h : sc.IsCompletedLocalizationOf sc₁ θ) (h0 : sc₁.f₀ = sc.f₀) (ha : sc.IsLocalizationAway sc₁) :
    sc₁.IsLocalizedBlowupChart :=
  isLocalizedBlowupChart_of_isLocalizationAway h h0 ha fun hle a => let ⟨u, a1, a2⟩ := hb a; ⟨u, h.isUnit_inclusion hle a1, a2⟩

theorem LogLiftChart.principalGenerator_ne_zero (sc : LogLiftChart sd Rs) : sc.f₀ ≠ 0 := fun h0 => by
  obtain ⟨f, hf, hf0⟩ := sd.hT0
  obtain ⟨c, -, e⟩ := sc.gen f hf
  exact hf0 (by rw [e, h0, zero_mul])

theorem LogLiftChart.blowupChart_le_affineRing [FaithfulSMul k K] (sc : LogLiftChart sd Rs) : normalizedBlowupChart sd.R (sd.T : Set K) sc.f₀ ≤ sc.A' := by
  have hb := sd.b0.base
  have h1 : Algebra.adjoin k ((sd.R : Set K) ∪ (fun f => f / sc.f₀) '' (sd.T : Set K)) ≤ sc.A' := by
    refine Algebra.adjoin_le ?_
    rintro _ (h | ⟨f, hf, rfl⟩)
    · exact sc.le h
    · obtain ⟨c, hc, rfl⟩ := sc.gen f hf
      show sc.f₀ * c / sc.f₀ ∈ sc.A'
      rwa [mul_div_cancel_left₀ _ sc.principalGenerator_ne_zero]
  refine Algebra.adjoin_le fun x hx => ?_
  obtain ⟨-, _, _, -⟩ := hb.chart sc.chart
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hb.normal_val.2 fun O' hO h => hb.normal_val.1 hx O' hO (h1.trans h) : IsIntegral sc.A' x)
  exact y.2

theorem exists_isLocalizedBlowupChart [FaithfulSMul k K] (href : HasUnitAwayRefinement sd) (sc : LogLiftChart sd Rs) :
    ∃ sc₁ : LogLiftChart sd Rs, sc₁.IsLocalizedBlowupChart := by
  have hb := sd.b0.base
  have hv := sd.b0.var.spec_var sd.chart
  have hidl : IsCoherentIdeal (spec sd.R) fun R' => spanIn R' (sd.T : Set K) :=
    sd.b0.idls.loc fun R' hR' => ⟨sd.R, sd.T, sd.chart, hR', ⟨sd.hT, fun _ _ => rfl⟩, sd.hT0⟩
  have hN := (sd.b0.normalizedBlowupProperties.blc_chart (s := sc.f₀) sd.chart sd.T.finite_toSet).1
  obtain ⟨hl, hAR, -⟩ := hb.spec_iff.1 sc.mem
  obtain ⟨R₀, ⟨h1, h2⟩, -⟩ := hb.centre hl (sc.blowupChart_le_affineRing.trans hAR)
  have h3 : R₀ ∈ sd.blowupModel :=
    ((sd.b0.normalizedBlowupProperties.charts hv subset_rfl ⟨sd.hT, fun _ _ => rfl⟩).2 ⟨_, sc.hf₀, sc.principalGenerator_ne_zero, h1⟩).1
  obtain rfl : R₀ = Rs :=
    sd.b0.var.dom_eq (sd.b0.normalizedBlowupProperties.var hv hidl).1 h3 (sc.sub sc.mem) hl h2 ⟨le_rfl, fun _ h => h⟩
  obtain ⟨f, hf, g, hg, fu, gu, e⟩ := hb.refine hN sc.chart h1 sc.mem
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι ⟨f, sc.blowupChart_le_affineRing hf⟩)
  obtain ⟨sc₁, θ, hu, h, h0, ha⟩ := href _ sc s fun hz => (sc.hz _ s hs).1 hz fu
  refine ⟨sc₁, isLocalizedBlowupChart_of_isLocalizationAway h h0 ha fun hle a => ?_⟩
  obtain ⟨m, hm⟩ := (hb.mem_away hf fu.2.1).1 (e ▸ Algebra.subset_adjoin (Or.inl a.2) : (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away _ f)
  refine ⟨⟨f, sc.blowupChart_le_affineRing hf⟩ ^ m, ?_, pow_mem hf m, hm⟩
  obtain ⟨_, h'⟩ := h.2.2.2.2.2.2.2.2.2
  rw [map_pow, map_pow, ← h' _ s hs]
  exact (hu.map _).pow m

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
