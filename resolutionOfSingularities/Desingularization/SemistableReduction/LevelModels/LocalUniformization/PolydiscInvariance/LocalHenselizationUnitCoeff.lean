import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EvaluationInSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormOfAlgebraMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffsInSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

theorem exists_hasUnitCoeff_mul_eq_of_mem_localHenselization {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
    {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] {N : ℕ}
    (η : SeminormPoint vk K) (P : K →ₐ[k] Ω) (L : IntermediateField k Ω) (a : Fin N → Ω) (R₀ S : Subalgebra vk.integer K)
    (p : LocalPresentation vk K) (e : Fin p.N ↪ Fin N) (C : FramedSemistableRing η) (C' : ValuationChart (normValuation Ω) L) (hML : NormBoundOfNonunitsAtLocalization vk) (hB : IsLargeExtension k Ω)
    (hiso : IsIsometricEmbedding η P) (himg : IsImageField P L) (hG : IsGaussTuple (normValuation Ω) L.val a 1) (hcen : η.HasCenter R₀)
    (hM : NonunitsBoundedAwayFromOne η R₀) (hfam : IsFamilyAt η R₀ S p) (hle : R₀ ≤ C.R) (hrel : IsImageChart P C C')
    (ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω) (hι : IsIsometricEvaluation η P a ι) (f c : K)
    (hF : rename e (p.τ f) * MvPowerSeries.C c ∈ boundedAlgebraicSeriesAlgebra η (Fin N))
    (hl : ι ⟨_, hF⟩ ∈ localHenselization (normValuation Ω) (C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a))) :
    ∃ H G : MvPowerSeries (Fin N) K, HasCoeffsIn (C.R : Set K) H ∧ HasUnitCoeff C.R H ∧ HasCoeffsIn (C.R : Set K) G ∧
      H * (rename e (p.τ f) * MvPowerSeries.C c) = G := by
  classical
  have hR : η.R = ⊤ := hiso.1
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c := hiso.norm_algebraMap
  obtain ⟨hSR, -, θ, n₀, d₀, Gp, hθS, hGm, hGc, hGθ, hGd, hn₀, hd₀, hd₀U, hclose, hfrac, hθL⟩ := hfam.car
  have hex : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ := hθL.imp fun _ h => h.1
  have hpolyL : ∀ F ∈ polynomialSubalgebra S (Fin p.N), HasCoeffsInFieldOfDefinition vk F := fun F hF =>
    CoeffsInSubfield.coeffsInSubfield_of_mem_adjoin hex (by
      rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩)
      · exact CoeffsInSubfield.coeffsInSubfield_C hex c
      · exact CoeffsInSubfield.coeffsInSubfield_X hex j) hF
  have hθNL : HasCoeffsInFieldOfDefinition vk (rename e θ) := by
    obtain ⟨K₁, h₁, h⟩ := hθL
    exact ⟨K₁, h₁, hasCoeffsIn_rename (S := (K₁ : Set K)) e K₁.zero_mem h⟩
  have hgensL : ∀ F ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)), HasCoeffsInFieldOfDefinition vk F := fun F hF =>
    CoeffsInSubfield.coeffsInSubfield_of_mem_adjoin hex (by
      rintro _ ((⟨c, -, rfl⟩ | ⟨j, rfl⟩) | rfl)
      · exact CoeffsInSubfield.coeffsInSubfield_C hex c
      · exact CoeffsInSubfield.coeffsInSubfield_X hex j
      · exact hθNL) hF
  have hSC : S ≤ C.R := hSR.trans hle
  have hθR₀ : HasCoeffsIn (R₀ : Set K) θ := fun d => hSR (hθS d)
  have hθB : θ ∈ boundedAlgebraicSeries η (Fin p.N) :=
    mem_boundedAlgebraicSeries_of_eval_eq_zero hR 1 (apply_coeff_le_one_of_hasCoeffsIn hcen hθR₀) Gp hGm.ne_zero (fun i => polynomialSubalgebra_mono le_top (hGc i)) hGθ
  have hθNE : rename e θ ∈ boundedAlgebraicSeriesAlgebra η (Fin N) := rename_mem_boundedAlgebraicSeriesAlgebra e hR (Algebra.subset_adjoin hθB)
  have hAdjoinLeBoundedSeries := adjoin_polyAdjoinGenerators_le_boundedAlgebraicSeriesAlgebra hR C.R hθNE
  have hAC : Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)) ≤ coeffSubalgebra C.R (Fin N) :=
    adjoin_polyAdjoinGenerators_le_coeffSubalgebra C.R (hasCoeffsIn_rename e C.R.zero_mem fun d => hSC (hθS d))
  obtain ⟨himA, hpre⟩ := evaluation_adjoin_polyAdjoinGenerators_eq_sup hcomp P a ι hι C.R C'.R hrel.1 hθNE hAdjoinLeBoundedSeries
  have hrenA : ∀ F ∈ polynomialSubalgebra S (Fin p.N) ⊔ Algebra.adjoin vk.integer {θ},
      rename e F ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)) := fun F hF => rename_mem_adjoin_polyAdjoinGenerators e hSC hF
  have hSsub : ∀ F ∈ polynomialSubalgebra S (Fin p.N), HasCoeffsIn (R₀ : Set K) F := fun F hF d =>
    hSR (polynomialSubalgebra_le_coeffSubalgebra S hF d)
  have hnorm : ∀ Y (hY : Y ∈ boundedAlgebraicSeriesAlgebra η (Fin N)), ‖ι ⟨Y, hY⟩‖ = gaussNorm η Y := fun Y hY => hι.2.2 ⟨Y, hY⟩
  set xθ : boundedAlgebraicSeriesAlgebra η (Fin N) := ⟨rename e θ, hθNE⟩ with hxθ
  set Θ := ι xθ with hΘ
  have hevA : ∀ (T : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin N))) (x : boundedAlgebraicSeriesAlgebra η (Fin N)), (T.map ι.toRingHom).eval (ι x) = ι (T.eval x) :=
    fun T x => eval_map_apply ι.toRingHom T x
  obtain ⟨D, hD, -⟩ := ValuationAtlases.existsProductChartOfGaussTuple Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartExtendsTranscendentalResidue (ratRankResTrdegOfGaussExtension_of_isGround hw) Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.residueTranscendentalOrMinpoly
    L C' N a hG
  have hBD : C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ≤ D.R := by rw [hD]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _
  have hpB : ∀ F (hF : F ∈ polynomialSubalgebra S (Fin p.N)), ι ⟨rename e F, rename_mem_boundedAlgebraicSeriesAlgebra e hR (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S hF)⟩ ∈
      C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) := fun F hF =>
    evaluation_mem_sup_adjoin_of_mem_polynomialSubalgebra hcomp hR P a ι hι C.R C'.R hrel.1 _ (polynomialSubalgebra_mono hSC (rename_mem_polynomialSubalgebra e S hF))
  set GN := Gp.map (rename (R := K) e).toRingHom with hGN
  have hGNc : ∀ i, GN.coeff i ∈ boundedAlgebraicSeriesAlgebra η (Fin N) := fun i => by
    rw [hGN, Polynomial.coeff_map]; exact rename_mem_boundedAlgebraicSeriesAlgebra e hR (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S (hGc i))
  have hlift : GN ∈ Polynomial.lifts (boundedAlgebraicSeriesAlgebra η (Fin N)).val.toRingHom :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hGNc i⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hGm.map _)
  have hQc : ∀ i, (Q.coeff i : MvPowerSeries (Fin N) K) = rename e (Gp.coeff i) := fun i => by
    have := congrArg (fun q => Polynomial.coeff q i) hQ
    simp only [Polynomial.coeff_map] at this
    exact this.trans (by rw [hGN, Polynomial.coeff_map]; rfl)
  have hQev : ∀ (T : Polynomial (boundedAlgebraicSeriesAlgebra η (Fin N))) (x : boundedAlgebraicSeriesAlgebra η (Fin N)),
      ((T.eval x : boundedAlgebraicSeriesAlgebra η (Fin N)) : MvPowerSeries (Fin N) K) = (T.map (boundedAlgebraicSeriesAlgebra η (Fin N)).val.toRingHom).eval x.1 :=
    fun T x => (eval_map_apply (boundedAlgebraicSeriesAlgebra η (Fin N)).val.toRingHom T x).symm
  set GΩ := Q.map ι.toRingHom with hGΩ
  have hQci : ∀ i, Q.coeff i = ⟨rename e (Gp.coeff i), rename_mem_boundedAlgebraicSeriesAlgebra e hR (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S (hGc i))⟩ :=
    fun i => Subtype.ext (hQc i)
  have hGΩc : ∀ i, GΩ.coeff i ∈ D.R := fun i => by
    rw [hGΩ, Polynomial.coeff_map, hQci i]
    exact hBD (hpB _ (hGc i))
  have hn₀E := rename_mem_boundedAlgebraicSeriesAlgebra e hR (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S hn₀)
  have hd₀E := rename_mem_boundedAlgebraicSeriesAlgebra e hR (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S hd₀)
  have hd₀n : ‖ι ⟨rename e d₀, hd₀E⟩‖ = 1 := by
    rw [hnorm, gaussNorm_rename e hR, gaussNorm_eq_one_of_hasUnitCoeff hcen (hSsub d₀ hd₀) hd₀U]
  have hd₀0 : ι ⟨rename e d₀, hd₀E⟩ ≠ 0 := by
    intro h; rw [h, norm_zero] at hd₀n; exact zero_ne_one hd₀n
  set θ₀ := ι ⟨rename e n₀, hn₀E⟩ / ι ⟨rename e d₀, hd₀E⟩ with hθ₀
  have hθ₀D : θ₀ ∈ D.R := by
    rw [hD]; exact ⟨_, hpB n₀ hn₀, _, hpB d₀ hd₀, LocalHenselianPoints.normValuation_eq_one_iff.2 hd₀n, rfl⟩
  have hQ0 : Q.eval xθ = 0 := by
    apply Subtype.ext
    rw [hQev, hQ, hGN]
    have := eval_map_apply (rename (R := K) e).toRingHom Gp θ
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    rw [this, hGθ, map_zero]; rfl
  have hev : GΩ.eval Θ = 0 := by
    rw [hGΩ, hΘ, hevA, hQ0, map_zero]
  have hDer : (((Polynomial.derivative Q).eval xθ : boundedAlgebraicSeriesAlgebra η (Fin N)) : MvPowerSeries (Fin N) K) =
      rename e ((Polynomial.derivative Gp).eval θ) := by
    rw [hQev, ← Polynomial.derivative_map, hQ, hGN, Polynomial.derivative_map]
    have := eval_map_apply (rename (R := K) e).toRingHom (Polynomial.derivative Gp) θ
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this ⊢
    exact this
  have hGdS : HasCoeffsIn (R₀ : Set K) ((Polynomial.derivative Gp).eval θ) := by
    have : (Polynomial.derivative Gp).eval θ ∈ coeffSubalgebra S (Fin p.N) := by
      rw [Polynomial.eval_eq_sum_range]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_
        (Subalgebra.pow_mem _ (show θ ∈ coeffSubalgebra S (Fin p.N) from hθS) _)
      rw [Polynomial.coeff_derivative]
      exact mul_mem (polynomialSubalgebra_le_coeffSubalgebra S (hGc _)) (add_mem (Subalgebra.natCast_mem _ i) (one_mem _))
    exact fun d => hSR (this d)
  have hder : normValuation Ω ((Polynomial.derivative GΩ).eval Θ) = 1 := by
    rw [LocalHenselianPoints.normValuation_eq_one_iff, hGΩ, Polynomial.derivative_map, hΘ, hevA, hι.2.2, hDer, gaussNorm_rename e hR,
      gaussNorm_eq_one_of_hasUnitCoeff hcen hGdS hGd]
  have hθ0E : d₀ * θ - n₀ ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
    sub_mem (mul_mem (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S hd₀) (Algebra.subset_adjoin hθB)) (polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR S hn₀)
  have hcl : normValuation Ω (Θ - θ₀) < 1 := by
    rw [LocalHenselianPoints.normValuation_lt_one_iff]
    have h1 : ι ⟨rename e (d₀ * θ - n₀), rename_mem_boundedAlgebraicSeriesAlgebra e hR hθ0E⟩ =
        ι ⟨rename e d₀, hd₀E⟩ * Θ - ι ⟨rename e n₀, hn₀E⟩ := by
      rw [hΘ, ← map_mul, ← map_sub]
      congr 1; apply Subtype.ext
      simp [hxθ, map_sub, map_mul]
    have h2 : Θ - θ₀ = ι ⟨rename e (d₀ * θ - n₀), rename_mem_boundedAlgebraicSeriesAlgebra e hR hθ0E⟩ / ι ⟨rename e d₀, hd₀E⟩ := by
      rw [h1, hθ₀]; field_simp
    rw [h2, norm_div, hd₀n, div_one, hnorm, gaussNorm_rename e hR]
    obtain ⟨K₁, hK₁, hcl1⟩ := CoeffsInSubfield.coeffsInSubfield_sub (CoeffsInSubfield.coeffsInSubfield_mul (hpolyL d₀ hd₀) hθL) (hpolyL n₀ hn₀)
    obtain ⟨cc, hcc, hcb⟩ := hM K₁ hK₁
    exact (gaussNorm_le_of_forall_le fun d => hcb _ (hclose d) (hcl1 d)).trans_lt hcc
  have hHR : IsHenselRoot (normValuation Ω) D.R GΩ θ₀ Θ := ⟨hQm.map _, hGΩc, hθ₀D, hev, hder, hcl⟩
  obtain ⟨Ech, hEch, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartExtendsAlongHenselRoot hw _ _ D GΩ θ₀ Θ rfl hHR
  have hAdjoinSupLe : C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) {Θ} ≤
      ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ}).toSubalgebra.restrictScalars (groundValuationRing k (normValuation Ω)) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · intro z hz
      exact (le_sup_left.trans le_sup_left : L ≤ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ})) (ValuationChart.mem_field_of_mem_ring C' hz)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      exact (le_sup_right.trans le_sup_left : IntermediateField.adjoin k (Set.range a) ≤ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ}))
        (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    · refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
      exact (le_sup_right : IntermediateField.adjoin k {Θ} ≤ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ})) (IntermediateField.mem_adjoin_simple_self k Θ)
  obtain ⟨nf, hnf, bf, hbf, hbf0, hfq⟩ := hfam.frac f
  obtain ⟨nc, hnc, bc, hbc, hbc0, hcq⟩ := hfam.frac c
  obtain ⟨P₁, hP₁, P₂, hP₂, hP₂U, hE₂⟩ := hfrac nf hnf
  obtain ⟨P₁', hP₁', P₂', hP₂', hP₂U', hE₂'⟩ := hfrac bf hbf
  have hfb : p.τ f * p.τ bf = p.τ nf := by rw [← map_mul, hfq, div_mul_cancel₀ _ hbf0]
  have hcb : (MvPowerSeries.C bc : MvPowerSeries (Fin N) K) * MvPowerSeries.C c = MvPowerSeries.C nc := by
    rw [← map_mul, hcq, mul_div_cancel₀ _ hbc0]
  set Qs := rename e (P₁' * P₂) * (MvPowerSeries.C bc : MvPowerSeries (Fin N) K) with hQs
  set QFs := rename e (P₂' * P₁) * (MvPowerSeries.C nc : MvPowerSeries (Fin N) K) with hQFs
  have hQF : Qs * (rename e (p.τ f) * MvPowerSeries.C c) = QFs := by
    rw [hQs, hQFs, ← hE₂', ← hE₂, ← hcb, ← hfb]
    simp only [map_mul]; ring
  have hCA : ∀ x ∈ S, (MvPowerSeries.C x : MvPowerSeries (Fin N) K) ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)) :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hSC hx, rfl⟩))
  have hQA : Qs ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)) := mul_mem (hrenA _ (mul_mem hP₁' hP₂)) (hCA _ hbc)
  have hQFA : QFs ∈ Algebra.adjoin vk.integer (polyAdjoinGenerators C.R (Fin N) (rename e θ)) := mul_mem (hrenA _ (mul_mem hP₂' hP₁)) (hCA _ hnc)
  have hU0 : ∀ {X : MvPowerSeries (Fin p.N) K}, HasUnitCoeff R₀ X → X ≠ 0 := fun {X} hX h => by
    obtain ⟨d, hd⟩ := hX; rw [h, map_zero] at hd; exact hd.2.1 rfl
  have hτb0 : p.τ bf ≠ 0 := fun h => by
    have := p.id0 bf; rw [h, map_zero] at this; exact hbf0 this.symm
  have hQs0 : Qs ≠ 0 := by
    rw [hQs, ← hE₂']
    refine mul_ne_zero ?_ ?_
    · rw [Ne, ← map_zero (rename (R := K) e)]
      exact fun h => mul_ne_zero (mul_ne_zero (hU0 hP₂U') hτb0) (hU0 hP₂U) (rename_injective e h)
    · intro h
      have := congrArg constantCoeff h
      rw [constantCoeff_C, map_zero] at this
      exact hbc0 this
  have hιQ0 : ι ⟨Qs, hAdjoinLeBoundedSeries hQA⟩ ≠ 0 := by
    intro h
    have h1 := hnorm Qs (hAdjoinLeBoundedSeries hQA)
    rw [h, norm_zero] at h1
    exact (gaussNorm_pos hR (apply_coeff_le_one_of_hasCoeffsIn C.cen (hAC hQA)) hQs0).ne h1
  have hιQF : ι ⟨QFs, hAdjoinLeBoundedSeries hQFA⟩ = ι ⟨Qs, hAdjoinLeBoundedSeries hQA⟩ * ι ⟨_, hF⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext; exact hQF.symm
  have hMemCompositum : ι ⟨_, hF⟩ ∈ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ}) := by
    have h1 : ι ⟨_, hF⟩ = ι ⟨QFs, hAdjoinLeBoundedSeries hQFA⟩ / ι ⟨Qs, hAdjoinLeBoundedSeries hQA⟩ := by
      rw [hιQF, mul_div_cancel_left₀ _ hιQ0]
    rw [h1]
    exact div_mem (show _ ∈ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ}) from hAdjoinSupLe (himA _ hQFA))
      (show _ ∈ ((L ⊔ IntermediateField.adjoin k (Set.range a)) ⊔ IntermediateField.adjoin k {Θ}) from hAdjoinSupLe (himA _ hQA))
  have hBE : C'.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ≤ Ech.R := by
    rw [hEch]; exact (hBD.trans le_sup_left).trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra _)
  have hlE := PrimitiveHenselRoot.localHenselization_mono hBE hl
  have hER := PrimitiveHenselRoot.mem_ring_of_mem_localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw) Ech hMemCompositum hlE
  rw [hEch, hD, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_sup_centerSubalgebra] at hER
  obtain ⟨y, hy, z, hz, hz1, hyz⟩ := hER
  obtain ⟨Y, hY, hYy⟩ := hpre y hy
  obtain ⟨Z, hZ, hZz⟩ := hpre z hz
  have hz0 : z ≠ 0 := by intro h; rw [h, map_zero] at hz1; exact zero_ne_one hz1
  have hZ1 : gaussNorm η Z = 1 := by rw [← hnorm Z (hAdjoinLeBoundedSeries hZ), hZz]; exact LocalHenselianPoints.normValuation_eq_one_iff.1 hz1
  have hU : HasUnitCoeff C.R Z := hasUnitCoeff_of_gaussNorm_eq_one (nonunitsBoundedAwayFromOne_ring hML C) (hAC hZ) (hgensL Z hZ) hZ1
  set Fs := rename e (p.τ f) * (MvPowerSeries.C c : MvPowerSeries (Fin N) K) with hFs
  have hFb : ∀ d, η.v (coeff d Fs) ≤ η.v f * η.v c :=
    apply_coeff_mul_le_mul hR (η.nonneg f) (η.nonneg c) (toFun_coeff_rename_le e hR ((isBoundedOnPolydisc_one_iff hR).1 (hfam.isInvariantUnderUnitPolydisc f (mem_support_of_eq_top hR f))))
      (toFun_coeff_C_le hR c)
  set t := max (η.v f * η.v c) 1
  have hZFb : ∀ d, η.v (coeff d (Z * Fs)) ≤ t := fun d =>
    (apply_coeff_mul_le_mul hR zero_le_one (mul_nonneg (η.nonneg f) (η.nonneg c)) (apply_coeff_le_one_of_hasCoeffsIn C.cen (hAC hZ)) hFb d).trans
      (by rw [one_mul]; exact le_max_left _ _)
  have hYb : ∀ d, η.v (coeff d Y) ≤ t := fun d => (apply_coeff_le_one_of_hasCoeffsIn C.cen (hAC hY) d).trans (le_max_right _ _)
  have hdiffE : Z * Fs - Y ∈ boundedAlgebraicSeriesAlgebra η (Fin N) := sub_mem (mul_mem (hAdjoinLeBoundedSeries hZ) hF) (hAdjoinLeBoundedSeries hY)
  have hdiff : ι ⟨Z * Fs - Y, hdiffE⟩ = 0 := by
    have : (⟨Z * Fs - Y, hdiffE⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) = ⟨Z, hAdjoinLeBoundedSeries hZ⟩ * ⟨Fs, hF⟩ - ⟨Y, hAdjoinLeBoundedSeries hY⟩ := rfl
    rw [this, map_sub, map_mul, hZz, hYy, hyz]
    field_simp
    ring
  have hgn0 : gaussNorm η (Z * Fs - Y) = 0 := by rw [← hnorm _ hdiffE, hdiff, norm_zero]
  have h0 := eq_zero_of_gaussNorm_eq_zero hR (apply_coeff_sub_le hR hZFb hYb) hgn0
  exact ⟨Z, Y, hAC hZ, hU, hAC hY, sub_eq_zero.1 h0⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
