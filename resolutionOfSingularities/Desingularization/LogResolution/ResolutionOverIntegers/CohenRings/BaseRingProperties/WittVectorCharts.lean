import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalSeminormPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.SeminormPoints
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
variable {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}

theorem LiesOnChart.isDistinguished_definingEquation_wittVector {V : PerfectCompleteValuation p O} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : IsDistinguished V (j (C.definingEquation p)) :=
  h.elim fun τ hτ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C j τ hτ

theorem LiesOnChart.normAt_monomial_ne_zero_wittVector {V : PerfectCompleteValuation p O} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : normAt V C j C.monomial ≠ 0 :=
  h.elim fun _ hτ => untiltNorm_monomial_ne_zero_of_isLift V hτ h.isDistinguished_definingEquation_wittVector

theorem LiesOnChart.normAt_monomial_lt_one_wittVector {V : PerfectCompleteValuation p O} {j : S →+* WittVector p O} (h : LiesOnChart V C j) : normAt V C j C.monomial < 1 :=
  h.elim fun _ hτ => (untiltNorm_monomial_of_isLift V hτ h.isDistinguished_definingEquation_wittVector).trans_lt hτ.2.2

theorem LiesOnChart.comp_logLift_wittVector {V : PerfectCompleteValuation p O} {S' : Type u} [CommRing S'] {C' : StrictLogChart p n S'} (L : LogLift p C C')
    {j : S' →+* WittVector p O} (h : LiesOnChart V C' j) : LiesOnChart V C (j.comp L.Φ) := h.elim fun _ h => exists_isLift_comp_toRingHom V L h

noncomputable def evalChartQuotient (C : StrictLogChart p n S) (j : S →+* WittVector p O) : ChartQuotient C →+* UntiltRing V (j (C.definingEquation p)) :=
  Ideal.quotientMap _ j ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self (j (C.definingEquation p))))

theorem evalChartQuotient_mk (j : S →+* WittVector p O) (s : S) : evalChartQuotient V C j (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (j s) := rfl

variable {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K] (sd : DoubleChartSide p C κ k K)

noncomputable def DoubleChartSide.evalPoint (j : S →+* WittVector p O) : sd.R →+* UntiltRing V (j (C.definingEquation p)) := (evalChartQuotient V C j).comp sd.fch.ι

theorem DoubleChartSide.evalPoint_eq_mk {j : S →+* WittVector p O} {a : sd.R} {s : S} (h : Ideal.Quotient.mk _ s = sd.fch.ι a) :
    sd.evalPoint V j a = Ideal.Quotient.mk _ (j s) := by rw [DoubleChartSide.evalPoint, RingHom.comp_apply, ← h, evalChartQuotient_mk]

theorem DoubleChartSide.hasValuesOf_iff {j : S →+* WittVector p O} (h : LiesOnChart V C j) (w : LocalSeminorm k K) :
    sd.HasValuesOf V w j ↔ sd.R ≤ w.R ∧ ∀ a : sd.R, w.v a = untiltRingNorm V _ (sd.evalPoint V j a) := by
  refine and_congr_right fun _ => ⟨fun H a => ?_, fun H a s hs => ?_⟩
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (sd.fch.ι a)
    rw [H a s hs, sd.evalPoint_eq_mk V hs, untiltRingNorm_mk V h.isDistinguished_definingEquation_wittVector]
  · rw [H a, sd.evalPoint_eq_mk V hs, untiltRingNorm_mk V h.isDistinguished_definingEquation_wittVector]

theorem DoubleChartSide.isExtension_iff {j : S →+* WittVector p O} {R' : Subalgebra k K} (η : R' →+* UntiltRing V (j (C.definingEquation p))) :
    sd.IsExtension V j η ↔ ∀ (a : sd.R) h, η ⟨a, h⟩ = sd.evalPoint V j a := by
  refine ⟨fun H a h => ?_, fun H a h s hs => by rw [H, sd.evalPoint_eq_mk V hs]⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (sd.fch.ι a)
  rw [H a h s hs, sd.evalPoint_eq_mk V hs]

theorem DoubleChartSide.toFun_uniformizer_eq_normAt_monomial {j : S →+* WittVector p O} {w : LocalSeminorm k K} (hw : sd.HasValuesOf V w j) : w.v sd.π = normAt V C j C.monomial :=
  hw.2 _ _ sd.hπ.symm

theorem localSeminorm_toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (m : ℕ) : w.v (x ^ m) = w.v x ^ m := by
  induction m with
  | zero => simp [w.one]
  | succ m ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx m) _ hx, ih, pow_succ]

variable [FaithfulSMul k K]

theorem DoubleChartSide.blowupModel_isNormalVariety : IsNormalVariety sd.blowupModel := (sd.b0.model.var sd.model).1

theorem DoubleChartSide.exists_normalizedBlowupChart_of_mem_blowupModel {R' : Subalgebra k K} (h : R' ∈ sd.blowupModel) :
    sd.R ≤ R' ∧ ∃ s ∈ sd.T, s ≠ 0 ∧ R' ∈ spec (normalizedBlowupChart sd.R sd.T s) := by
  have hle : sd.R ≤ R' := by
    obtain ⟨R₀, h₀, -, -, -, -, -, -, hd⟩ := h
    exact (sd.b0.base.spec_iff.1 h₀).2.1.trans hd.1
  exact ⟨hle, (sd.b0.normalizedBlowupProperties.charts (sd.b0.var.spec_var sd.chart) subset_rfl ⟨sd.hT, fun _ _ => rfl⟩).1 ⟨h, hle⟩⟩

theorem DoubleChartSide.spec_normalizedBlowupChart_subset_blowupModel {s : K} (hs : s ∈ sd.T) (h0 : s ≠ 0) : spec (normalizedBlowupChart sd.R sd.T s) ⊆ sd.blowupModel := fun _ h =>
  ((sd.b0.normalizedBlowupProperties.charts (sd.b0.var.spec_var sd.chart) subset_rfl ⟨sd.hT, fun _ _ => rfl⟩).2 ⟨s, hs, h0, h⟩).1

theorem DoubleChartSide.boundaryIdeal_eq_span_uniformizer {R' : Subalgebra k K} (h : R' ∈ sd.blowupModel) : sd.boundaryIdeal R' = spanIn R' {(sd.π : K)} := by
  have hb := sd.b0.base
  have hl := (hb.pt (let ⟨A, hA, hRA, _⟩ := sd.b0.var.pt sd.blowupModel_isNormalVariety h; ⟨A, hA, hRA⟩)).1
  obtain ⟨R₀, h₀, -, -, -, -, -, -, hd⟩ := h
  rw [DoubleChartSide.boundaryIdeal, sd.b0.idls.pull_at sd.F.var (sd.hFX ▸ h₀) hl hd, sd.hFπ]
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono fun x hx => Submodule.subset_span hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  exact Submodule.mem_span_singleton.2 ⟨⟨c, hd.1 c.2⟩, rfl⟩

theorem DoubleChartSide.le_localizationAt_of_isCenter {j : S →+* WittVector p O} (hj : LiesOnChart V C j) {R' : Subalgebra k K} (h : sd.IsCenter V j R') :
    R' ≤ localizationAt sd.R (RingHom.ker (sd.evalPoint V j)) := by
  obtain ⟨hW, w, hw, hc⟩ := h
  have hb := sd.b0.base
  have hξ := hj.isDistinguished_definingEquation_wittVector
  obtain ⟨hR, hv⟩ := (sd.hasValuesOf_iff V hj w).1 hw
  obtain ⟨hle, s, hs, hs0, hR'⟩ := sd.exists_normalizedBlowupChart_of_mem_blowupModel hW
  obtain ⟨-, hAR, hloc⟩ := hb.spec_iff.1 hR'
  set Rp := localizationAt sd.R (RingHom.ker (sd.evalPoint V j))
  have hRp : sd.R ≤ Rp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartQuotientLift.le_localizationAt _ _
  have hdiv : ∀ f ∈ sd.T, f / s ∈ R' := fun f hf => hAR (Algebra.subset_adjoin
    (isIntegral_algebraMap (x := (⟨f / s, Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)⟩ : Algebra.adjoin k _))))
  have hsu : IsUnitIn Rp s := by
    refine isUnitIn_of_toFun_ne_zero V hξ _ hR hv (hRp (sd.hT s hs)) fun h0 => ?_
    obtain ⟨m, c, hm, hc'⟩ := sd.cosupp
    have hr : ∑ f : sd.T, c f * (f / s) ∈ R' := sum_mem fun f _ => R'.mul_mem (hle (hc' f)) (hdiv f f.2)
    have e : (sd.π : K) ^ m = s * ∑ f : sd.T, c f * (f / s) := by
      rw [hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by field_simp
    have := localSeminorm_toFun_pow w (hR sd.π.2) m
    rw [e, w.mul _ (hR (sd.hT s hs)) _ (hc.1 hr), h0, zero_mul, sd.toFun_uniformizer_eq_normAt_monomial V hw] at this
    exact pow_ne_zero m (NNReal.coe_ne_zero.2 (hj.normAt_monomial_ne_zero_wittVector)) this.symm
  have hA : normalizedBlowupChart sd.R sd.T s ≤ Rp := by
    have h1 : Algebra.adjoin k ((sd.R : Set K) ∪ (fun f => f / s) '' sd.T) ≤ Rp := Algebra.adjoin_le (by
      rintro _ (h | ⟨f, hf, rfl⟩)
      · exact hRp h
      · show f / s ∈ Rp
        rw [div_eq_mul_inv]; exact Rp.mul_mem (hRp (sd.hT f hf)) hsu.2.2)
    refine Algebra.adjoin_le fun x hx => (hb.pt ⟨sd.R, sd.chart, _, ker_isPrime V hξ _, rfl⟩).2.1 x ?_
    let _ := (Subalgebra.inclusion h1).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin k ((sd.R : Set K) ∪ (fun f => f / s) '' sd.T)) Rp K :=
      .of_algebraMap_eq fun _ => rfl
    exact IsIntegral.tower_top (R := Algebra.adjoin k ((sd.R : Set K) ∪ (fun f => f / s) '' sd.T)) hx
  intro x hx
  obtain ⟨a, ha, b, hb', hu, rfl⟩ := hloc x hx
  have h1 : w.v b ≠ 0 := fun h0 => ((hc.2 b hu.1).2.1 (by rw [h0]; exact zero_lt_one)) hu
  rw [div_eq_mul_inv]; exact Rp.mul_mem (hA ha) (isUnitIn_of_toFun_ne_zero V hξ _ hR hv (hA hb') h1).2.2

theorem doubleChartSide_hasCenters : sd.HasCenters V := by
  have hb := sd.b0.base
  have any : ∀ j R' w, LiesOnChart V C j → sd.IsCenter V j R' → sd.HasValuesOf V w j → w.IsCentredAt R' := fun j R' w hj h hw => by
    have hle := sd.le_localizationAt_of_isCenter V hj h
    obtain ⟨-, w', hw', hc⟩ := h
    obtain ⟨hR, hv⟩ := (sd.hasValuesOf_iff V hj w).1 hw
    obtain ⟨hR', hv'⟩ := (sd.hasValuesOf_iff V hj w').1 hw'
    exact ⟨hle.trans (localizationAt_le_point V hj.isDistinguished_definingEquation_wittVector _ hR hv), fun f hf => by
      rw [toFun_eq_of_mem_localizationAt V hj.isDistinguished_definingEquation_wittVector _ hR hv hR' hv' (hle hf)]; exact hc.2 f hf⟩
  have extVal : ∀ (j : S →+* WittVector p O) (R' B : Subalgebra k K) (η : B →+* UntiltRing V (j (C.definingEquation p))), LiesOnChart V C j →
      sd.IsCenter V j R' → sd.R ≤ B → B ≤ R' → sd.IsExtension V j η → ∀ w, sd.HasValuesOf V w j → ∀ a : B, w.v a = untiltRingNorm V _ (η a) :=
    fun j R' B η hj h h1 h2 hη w hw a => by
      obtain ⟨hR, hv⟩ := (sd.hasValuesOf_iff V hj w).1 hw
      exact toFun_eq_untiltRingNorm_extension V hj.isDistinguished_definingEquation_wittVector _ hR hv h1 η ((sd.isExtension_iff V η).1 hη) a (sd.le_localizationAt_of_isCenter V hj h (h2 a.2))
  refine ⟨fun R' h => sd.boundaryIdeal_eq_span_uniformizer h, fun j hj => ?_, fun j hj => ?_, any, fun j R₁ R₂ hj h₁ h₂ => ?_,
    fun j R' w w' hj h hw hw' a ha => ?_, fun j j₂ w hj ho hw => ⟨hw.1, fun a s hs => ?_⟩, fun R' h => (sd.exists_normalizedBlowupChart_of_mem_blowupModel h).1,
    fun j R' hj h => ?_, fun j R' η hj h hη => extVal j R' R' η hj h (sd.exists_normalizedBlowupChart_of_mem_blowupModel h.1).1 le_rfl hη,
    fun j R' η η' hj h hη hη' => RingHom.ext fun x => ?_, fun j A₁ η hj hA hsub hle hη => ?_⟩
  · obtain ⟨w, -, h⟩ := exists_localSeminorm_point_eq_localizationAt V hj.isDistinguished_definingEquation_wittVector (sd.evalPoint V j)
    exact ⟨w, (sd.hasValuesOf_iff V hj w).2 h⟩
  · obtain ⟨w, hwR, hR, hv⟩ := exists_localSeminorm_point_eq_localizationAt V hj.isDistinguished_definingEquation_wittVector (sd.evalPoint V j)
    have hw := (sd.hasValuesOf_iff V hj w).2 ⟨hR, hv⟩
    have hπ := sd.toFun_uniformizer_eq_normAt_monomial V hw
    have ht : w ∈ sd.F.tube sd.F.X := by
      refine ⟨?_, ?_, ?_⟩
      · rw [sd.hFX, hwR]; exact ⟨_, ker_isPrime V hj.isDistinguished_definingEquation_wittVector _, rfl⟩
      · have hu : IsUnitIn w.R sd.π := by
          by_contra h; exact hj.normAt_monomial_ne_zero_wittVector (NNReal.coe_eq_zero.1 (hπ ▸ (w.supp _ (hR sd.π.2)).2 h))
        rw [sd.hFπ]; exact Submodule.mem_span_singleton.2 ⟨⟨_, hu.2.2⟩, inv_mul_cancel₀ hu.2.1⟩
      · rw [sd.hFX]; exact sd.b0.valuation_point.cen_ex hR fun f hf => by
          rw [hv ⟨f, hf⟩]; exact_mod_cast untiltRingNorm_le_one V hj.isDistinguished_definingEquation_wittVector _
    obtain ⟨R', ⟨hW, hc⟩, -⟩ := sd.b0.model.centre sd.model ht
    refine ⟨R', ⟨hW, w, hw, hc⟩, fun h1 => ?_⟩
    rw [sd.boundaryIdeal_eq_span_uniformizer hW] at h1
    obtain ⟨c, hc1⟩ := Submodule.mem_span_singleton.1 h1
    have hm := (sd.exists_normalizedBlowupChart_of_mem_blowupModel hW).1 sd.π.2
    have h0 : (sd.π : K) ≠ 0 := fun h => by rw [h, smul_zero] at hc1; exact zero_ne_one hc1
    refine (hc.2 _ hm).2.1 (by rw [hπ]; exact_mod_cast hj.normAt_monomial_lt_one_wittVector) ⟨hm, h0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left hc1]; exact c.2
  · obtain ⟨w, hw, hc⟩ := h₁.2
    exact sd.b0.valuation_point.cen_uniq sd.blowupModel_isNormalVariety h₁.1 h₂.1 hc (any j R₂ w hj h₂ hw)
  · obtain ⟨hR, hv⟩ := (sd.hasValuesOf_iff V hj w).1 hw
    obtain ⟨hR', hv'⟩ := (sd.hasValuesOf_iff V hj w').1 hw'
    exact toFun_eq_of_mem_localizationAt V hj.isDistinguished_definingEquation_wittVector _ hR hv hR' hv' (sd.le_localizationAt_of_isCenter V hj h ha)
  · rw [hw.2 a s hs, normAt, normAt, untiltNorm_congr V ho.1]
    obtain ⟨-, -, -, -, -, -, hcong, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hj.isDistinguished_definingEquation_wittVector
    exact_mod_cast (hcong _ _ (ho.2 s)).symm
  · obtain ⟨w, hw, hc⟩ := h.2
    obtain ⟨hR, hv⟩ := (sd.hasValuesOf_iff V hj w).1 hw
    obtain ⟨η, hη⟩ := exists_ringHom_untiltRing_of_le_localizationAt V hj.isDistinguished_definingEquation_wittVector _ hR hv (sd.le_localizationAt_of_isCenter V hj h) fun x hx => (hc.2 x hx).1
    exact ⟨η, (sd.isExtension_iff V η).2 hη⟩
  · exact extension_eq_of_mem_localizationAt V hj.isDistinguished_definingEquation_wittVector _ (sd.exists_normalizedBlowupChart_of_mem_blowupModel h.1).1 (sd.exists_normalizedBlowupChart_of_mem_blowupModel h.1).1 η η' ((sd.isExtension_iff V η).1 hη)
      ((sd.isExtension_iff V η').1 hη') x.2 x.2 (sd.le_localizationAt_of_isCenter V hj h x.2)
  · obtain ⟨w, -, hR, hv⟩ := exists_localSeminorm_point_eq_localizationAt V hj.isDistinguished_definingEquation_wittVector η
    have hw : sd.HasValuesOf V w j := (sd.hasValuesOf_iff V hj w).2 ⟨hle.trans hR, fun a => by
      rw [← (sd.isExtension_iff V η).1 hη a (hle a.2)]; exact hv ⟨a, hle a.2⟩⟩
    obtain ⟨R', hR', hc⟩ := sd.b0.valuation_point.cen_ex hR fun f hf => by
      rw [hv ⟨f, hf⟩]; exact_mod_cast untiltRingNorm_le_one V hj.isDistinguished_definingEquation_wittVector _
    have h : sd.IsCenter V j R' := ⟨hsub hR', w, hw, hc⟩
    have hA' := (hb.spec_iff.1 hR').2.1
    exact ⟨R', hR', h, extVal j R' A₁ η hj h hle hA' hη, fun η' hη' a ha =>
      extension_eq_of_mem_localizationAt V hj.isDistinguished_definingEquation_wittVector _ (hle.trans hA') hle η' η ((sd.isExtension_iff V η').1 hη') ((sd.isExtension_iff V η).1 hη) ha a.2
        (sd.le_localizationAt_of_isCenter V hj h ha)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
