import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.LocalizedBlowupChartNorms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BlowupChartAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {n : ℕ} {S : Type u} [CommRing S]
variable {C : StrictLogChart p n S} {κ k K : Type u} [Field κ] [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

open Classical in
noncomputable def DoubleChartSide.liftToChartRing (sd : DoubleChartSide p C κ k K) (f : K) : S :=
  if h : f ∈ sd.R then (Ideal.Quotient.mk_surjective (sd.fch.ι ⟨f, h⟩)).choose else 0

omit [FaithfulSMul k K] in
theorem DoubleChartSide.mk_σ_eq_toQuotient (sd : DoubleChartSide p C κ k K) {f : K} (h : f ∈ sd.R) : Ideal.Quotient.mk _ (sd.liftToChartRing f) = sd.fch.ι ⟨f, h⟩ := by
  rw [DoubleChartSide.liftToChartRing, dif_pos h]; exact (Ideal.Quotient.mk_surjective _).choose_spec

variable {sd : DoubleChartSide p C κ k K}

omit [FaithfulSMul k K] in
theorem iSup_valuation_eq_iSup_normAt {w : LocalSeminorm k K} {j : S →+* WittVector p O} (h : sd.HasValuesOf V w j) [DecidableEq S] :
    ⨆ f ∈ sd.T, w.v f = ⨆ f ∈ sd.T.image sd.liftToChartRing, (normAt V C j f : ℝ) := by
  rw [iSup_coe_eq_coe_finset_sup, Finset.sup_image, ← iSup_coe_eq_coe_finset_sup]
  exact iSup_congr fun f => iSup_congr fun hf => h.2 ⟨f, sd.hT f hf⟩ _ (sd.mk_σ_eq_toQuotient _)

theorem exists_mul_pow_mem_and_valuation_le_of_mem_blowupChart {f₀ : K} (h₀ : f₀ ∈ sd.T) (h0 : f₀ ≠ 0) {x : K} (hx : x ∈ normalizedBlowupChart sd.R (sd.T : Set K) f₀) :
    ∃ E, ∀ E' ≥ E, x * f₀ ^ E' ∈ sd.R ∧ ∀ (w : LocalSeminorm k K) (M : ℝ), sd.R ≤ w.R → (∀ f ∈ sd.R, w.v f ≤ 1) → 0 ≤ M →
      (∀ f ∈ sd.T, w.v f ≤ M) → w.v (x * f₀ ^ E') ≤ M ^ E' := by
  have hb := sd.b0.base
  obtain ⟨E, hE⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion.exists_mul_pow_mem_idealIntegralClosure_of_isIntegral sd.R (sd.T : Set K) h₀ h0 (b := x)
    (Algebra.adjoin_le (S := (integralClosure _ K).restrictScalars k) (fun _ h => h) hx)
  have hsub : ∀ E : ℕ, ∀ g ∈ (Submodule.span sd.R (sd.T : Set K) ^ E : Submodule sd.R K), g ∈ sd.R ∧
      ∀ (w : LocalSeminorm k K) (M : ℝ), sd.R ≤ w.R → (∀ f ∈ sd.R, w.v f ≤ 1) → 0 ≤ M → (∀ f ∈ sd.T, w.v f ≤ M) → w.v g ≤ M ^ E := by
    intro E g hg
    induction hg using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨r.2, fun w M _ h _ _ => by rw [pow_zero]; exact h _ r.2⟩
    | add x y i _ _ hx hy =>
      exact ⟨add_mem hx.1 hy.1, fun w M a b c d => (w.add _ (a hx.1) _ (a hy.1)).trans (max_le (hx.2 w M a b c d) (hy.2 w M a b c d))⟩
    | mem_mul m hm i x _ hx =>
      have hm' : m ∈ sd.R ∧ ∀ (w : LocalSeminorm k K) (M : ℝ), sd.R ≤ w.R → (∀ f ∈ sd.R, w.v f ≤ 1) → 0 ≤ M → (∀ f ∈ sd.T, w.v f ≤ M) →
          w.v m ≤ M := by
        induction hm using Submodule.span_induction with
        | mem f hf => exact ⟨sd.hT f hf, fun w M _ _ _ d => d f hf⟩
        | zero => exact ⟨zero_mem _, fun w M _ _ c _ => by rw [BoundaryTubeSeminorm.localSeminorm_apply_zero]; exact c⟩
        | add x y _ _ hx hy =>
          exact ⟨add_mem hx.1 hy.1, fun w M a b c d =>
            (w.add _ (a hx.1) _ (a hy.1)).trans (max_le (hx.2 w M a b c d) (hy.2 w M a b c d))⟩
        | smul r x _ hx =>
          exact ⟨mul_mem r.2 hx.1, fun w M a b c d => (w.mul _ (a r.2) _ (a hx.1)).trans_le
            ((mul_le_of_le_one_left (w.nonneg _) (b _ r.2)).trans (hx.2 w M a b c d))⟩
      exact ⟨mul_mem hm'.1 hx.1, fun w M a b c d => by
        rw [w.mul _ (a hm'.1) _ (a hx.1), pow_succ']
        exact mul_le_mul (hm'.2 w M a b c d) (hx.2 w M a b c d) (w.nonneg _) c⟩
  have hR : x * f₀ ^ E ∈ sd.R := (sd.b0.icl.sub sd.chart.2.2 (fun g hg => (hsub E g hg).1) hE).1
  refine ⟨E, fun E' hE' => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hE'
  have hd : f₀ ^ d ∈ sd.R := pow_mem (sd.hT _ h₀) d
  rw [pow_add, ← mul_assoc]
  refine ⟨mul_mem hR hd, fun w M a b c e => ?_⟩
  obtain ⟨R₀, hR₀, hc⟩ := sd.b0.valuation_point.cen_ex a b
  rw [w.mul _ (a hR) _ (a hd), pow_add, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion.toFun_pow w (a (sd.hT _ h₀))]
  refine mul_le_mul (sd.b0.icl.norm hc (fun g hg => a (hsub E g hg).1) (a hR) (sd.b0.icl.mono (hb.spec_iff.1 hR₀).2.1
    (fun g hg => sd.b0.icl.span.2.2.1 (Submodule.subset_span hg)) hE) (pow_nonneg c _) fun g hg => (hsub E g hg).2 w M a b c e)
    (pow_le_pow_left₀ (w.nonneg _) (e _ h₀) d) (pow_nonneg (w.nonneg _) _) (pow_nonneg c _)

variable {Rs : Subalgebra k K} {sc : LogLiftChart sd Rs}

omit [FaithfulSMul k K] in
theorem LogLiftChart.mk_logLift_σ_eq_toQuotient (sc : LogLiftChart sd Rs) {f : K} (h : f ∈ sd.R) :
    Ideal.Quotient.mk _ (sc.L.Φ (sd.liftToChartRing f)) = sc.familyProperties.ι ⟨f, sc.le h⟩ := sc.compat ⟨f, h⟩ _ (sd.mk_σ_eq_toQuotient h)

theorem exists_mul_pow_sub_mem_span_of_isLocalizedBlowupChart (po : sd.HasCenters V) (hb : sc.IsLocalizedBlowupChart) [DecidableEq S] (s' : sc.S') (N : ℕ) :
    ∃ (m : ℕ) (u : sc.S') (a a₁ : S) (y : sc.S'), IsUnit (Ideal.Quotient.mk (Ideal.span {sc.C'.definingEquation p}) u) ∧
      sc.L.Φ (sd.liftToChartRing sc.f₀) ^ m * u - sc.L.Φ a₁ ∈ Ideal.span {sc.C'.definingEquation p} ∧
      sc.L.Φ (sd.liftToChartRing sc.f₀) ^ m * u * (s' - sc.C'.monomial ^ N * y) - sc.L.Φ a ∈ Ideal.span {sc.C'.definingEquation p} ∧
      ∀ j, LiesOnChart V C j → (normAt V C j a : ℝ) ≤ (⨆ f ∈ sd.T.image sd.liftToChartRing, (normAt V C j f : ℝ)) ^ m ∧
        (normAt V C j a₁ : ℝ) ≤ (⨆ f ∈ sd.T.image sd.liftToChartRing, (normAt V C j f : ℝ)) ^ m := by
  obtain ⟨a', y, hy⟩ := (sc.familyProperties.modπ N).1 s'
  obtain ⟨u, hu, h1, h2⟩ := hb a'
  obtain ⟨E₁, e1⟩ := exists_mul_pow_mem_and_valuation_le_of_mem_blowupChart sc.hf₀ sc.principalGenerator_ne_zero h1
  obtain ⟨E₂, e2⟩ := exists_mul_pow_mem_and_valuation_le_of_mem_blowupChart sc.hf₀ sc.principalGenerator_ne_zero h2
  obtain ⟨b1, b2⟩ := e1 (E₁ + E₂) (by omega)
  obtain ⟨c1, c2⟩ := e2 (E₁ + E₂) (by omega)
  obtain ⟨u', hu'⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι u)
  have h0 := sc.mk_logLift_σ_eq_toQuotient (sd.hT _ sc.hf₀)
  refine ⟨E₁ + E₂, u', sd.liftToChartRing (u * a' * sc.f₀ ^ (E₁ + E₂)), sd.liftToChartRing (u * sc.f₀ ^ (E₁ + E₂)), y, hu' ▸ hu, ?_, ?_, fun j hj => ?_⟩
  · rw [← Ideal.Quotient.eq, sc.mk_logLift_σ_eq_toQuotient b1, map_mul, map_pow, h0, hu', ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext (mul_comm _ _))
  · rw [← Ideal.Quotient.eq, sc.mk_logLift_σ_eq_toQuotient c1, map_mul, map_mul, map_pow, h0, hu', map_sub, ← hy, sub_sub_cancel, ← map_pow,
      ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (by push_cast; ring))
  · obtain ⟨w, hw⟩ := po.sees j hj
    have hv : ∀ f ∈ sd.R, w.v f = normAt V C j (sd.liftToChartRing f) := fun f hf => hw.2 ⟨f, hf⟩ _ (sd.mk_σ_eq_toQuotient hf)
    have h1 : ∀ f ∈ sd.R, w.v f ≤ 1 := fun f hf => by rw [hv f hf]; exact_mod_cast normAt_le_one hj _
    have h2 : ∀ f ∈ sd.T, w.v f ≤ ((sd.T.image sd.liftToChartRing).sup (normAt V C j) : ℝ≥0) := fun f hf => by
      rw [hv f (sd.hT f hf)]; exact_mod_cast Finset.le_sup (f := normAt V C j) (Finset.mem_image_of_mem _ hf)
    rw [iSup_coe_eq_coe_finset_sup, ← hv _ c1, ← hv _ b1]
    exact ⟨c2 w _ hw.1 h1 (NNReal.coe_nonneg _) h2, b2 w _ hw.1 h1 (NNReal.coe_nonneg _) h2⟩

theorem logLift_of_isLocalizedBlowupChart (po : sd.HasCenters V) (hb : sc.IsLocalizedBlowupChart) : IsWeaklyBirational sc.L := by
  classical
  intro s' N
  obtain ⟨m, u, a, a₁, y, hu, h1, h2, -⟩ := exists_mul_pow_sub_mem_span_of_isLocalizedBlowupChart po hb s' N
  obtain ⟨M, c, e, hc⟩ := sd.cosupp
  choose d hd ed using sc.gen
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
    (sc.familyProperties.ι ⟨∑ f : sd.T, c f * d f f.2, sum_mem fun f _ => mul_mem (sc.le (hc f)) (hd f f.2)⟩)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨sc.L.Φ (sd.liftToChartRing sc.f₀) ^ m * u, a, a₁, 0, M * m, g ^ m * v, y, ?_, by simpa using h1,
    by rw [pow_zero, one_mul]; exact h2⟩
  have e1 : Ideal.Quotient.mk (Ideal.span {sc.C'.definingEquation p}) (sc.L.Φ (sd.liftToChartRing sc.f₀) * g) = Ideal.Quotient.mk _ (sc.L.Φ C.monomial ^ M) := by
    rw [map_mul, sc.mk_logLift_σ_eq_toQuotient (sd.hT _ sc.hf₀), hg, map_pow, sc.compat sd.π _ sd.hπ.symm, ← map_mul, ← map_pow]
    refine congrArg _ (Subtype.ext ?_)
    show sc.f₀ * ∑ f : sd.T, c f * d f f.2 = (sd.π : K) ^ M
    rw [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [mul_left_comm, ← ed f f.2]
  rw [← Ideal.Quotient.eq, pow_mul, map_pow _ (_ ^ M), show (∏ l, C.coord l ^ C.α l) = C.monomial from rfl, ← e1]
  simp only [map_mul, map_pow]
  linear_combination (Ideal.Quotient.mk _ (sc.L.Φ (sd.liftToChartRing sc.f₀)) * Ideal.Quotient.mk _ g) ^ m * hv

omit [FaithfulSMul k K] in
theorem finset_sup_normAt_eq_normAt_prod_coord_pow [DecidableEq S] {j' : sc.S' →+* WittVector p O} (hj : LiesOnChart V sc.C' j') :
    (sd.T.image sd.liftToChartRing).sup (fun f => normAt V sc.C' j' (sc.L.Φ f)) = normAt V sc.C' j' (∏ l, sc.C'.coord l ^ sc.δ l) := by
  have h0 : normAt V sc.C' j' (sc.L.Φ (sd.liftToChartRing sc.f₀)) = normAt V sc.C' j' (∏ l, sc.C'.coord l ^ sc.δ l) := by
    obtain ⟨w, hw, e⟩ := sc.mono
    obtain ⟨w', hw'⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι w)
    rw [normAt_eq_of_mk_eq hj (s' := (∏ l, sc.C'.coord l ^ sc.δ l) * w'), normAt_mul hj,
      normAt_eq_one_of_isUnit hj (s := w') (LogLiftAtBoundaryPoint.isUnit_of_isUnit_mk_definingEquation _ (hw' ▸ hw.map _)), mul_one]
    rw [sc.mk_logLift_σ_eq_toQuotient (sd.hT _ sc.hf₀), map_mul, hw', map_prod]
    simp only [map_pow, ← sc.hx]
    rw [show (⟨sc.f₀, _⟩ : sc.A') = _ from Subtype.ext e, map_mul, map_prod]
    simp only [map_pow]
  refine le_antisymm (Finset.sup_le fun s hs => ?_)
    (h0 ▸ Finset.le_sup (f := fun f => normAt V sc.C' j' (sc.L.Φ f)) (Finset.mem_image_of_mem _ sc.hf₀))
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hs
  obtain ⟨c, hc, e⟩ := sc.gen f hf
  obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (sc.familyProperties.ι ⟨c, hc⟩)
  rw [normAt_eq_of_mk_eq hj (s' := sc.L.Φ (sd.liftToChartRing sc.f₀) * c'), normAt_mul hj, h0]
  · exact mul_le_of_le_one_right' (normAt_le_one hj _)
  · rw [map_mul, sc.mk_logLift_σ_eq_toQuotient (sd.hT _ hf), sc.mk_logLift_σ_eq_toQuotient (sd.hT _ sc.hf₀), hc', ← map_mul]
    exact congrArg _ (Subtype.ext e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
