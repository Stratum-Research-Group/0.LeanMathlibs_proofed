import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharHahnEmbedding
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CharacteristicSplitting
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.PAdicHahnSeriesField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace MixedCharHahnEmbedding
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries

theorem coe_normValuation_apply {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (z : Ω) : ((Desingularization.SemistableReduction.LevelSubrings.normValuation Ω z : ℝ≥0) : ℝ) = ‖z‖ := rfl

theorem isCompleteV_normValuation (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ]
    [IsUltrametricDist (TeichmullerSeries p e κ)] : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation (Desingularization.SemistableReduction.LevelSubrings.normValuation (TeichmullerSeries p e κ)) := by
  have : CompleteSpace (TeichmullerSeries p e κ) := pAdicHahnSeriesFieldProperties.completeSpaceOfField p e he κ
  intro a ha
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ha ⟨ε, hε.le⟩ hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact NNReal.coe_lt_coe.2 (hN m hm n hn)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hb (ε : ℝ) (NNReal.coe_pos.2 hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at h1
  exact NNReal.coe_lt_coe.1 h1

def ratSubgroup : AddSubgroup ℝ where
  carrier := {γ | ∃ q : ℚ, γ = q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨q, rfl⟩ ⟨r, rfl⟩
    exact ⟨q + r, by push_cast; ring⟩
  neg_mem' := by
    rintro a ⟨q, rfl⟩
    exact ⟨-q, by push_cast; ring⟩

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] (g : RankOneBase kk) (p : ℕ) [Fact p.Prime] (e : ℝ)
  (κ : Type u) [Field κ] [Algebra kk κ] [IsAlgClosed κ] [CharP κ p] [PerfectRing κ p] [NormedFieldModel p e κ] [IsUltrametricDist (TeichmullerSeries p e κ)]
  [Algebra g.Eb (TeichmullerSeries p e κ)]

theorem valuation_natCast_eq_exp_neg (he : 0 < e) (hW : IsMixedCharHahnEmbedding g p e κ) : ((g.vE (p : g.Eb) : ℝ≥0) : ℝ) = Real.exp (-e) := by
  rw [← hW.compat, map_natCast]; exact pAdicHahnSeriesFieldProperties.s_norm_p p e he κ

theorem mem_sub_ratGrp_of_mem_fieldRange (hW : IsMixedCharHahnEmbedding g p e κ) : ∀ x ∈ (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange,
    x ∈ coeffSupportSet ratSubgroup (algebraMap kk κ).fieldRange.toSubring := by
  rintro _ ⟨c, rfl⟩ γ
  refine ⟨?_, fun hne => hW.supp c γ hne⟩
  obtain ⟨a, ha⟩ := hW.coef c γ
  exact RingHom.mem_fieldRange.2 ⟨a, ha.symm⟩

theorem exists_mem_fieldRange_ord_eq (he : 0 < e) (hW : IsMixedCharHahnEmbedding g p e κ) : ∀ γ ∈ ratSubgroup, ∃ x ∈ (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange, x ≠ 0 ∧ x.order = γ := by
  rintro γ ⟨q, rfl⟩
  obtain ⟨y, hy0, hy⟩ := exists_valuation_eq_exp_neg_ratCast g q
  have hx0 : algebraMap g.Eb (TeichmullerSeries p e κ) y ≠ 0 := (map_ne_zero _).2 hy0
  refine ⟨_, ⟨y, rfl⟩, hx0, ?_⟩
  have h1 := normEqExpNegOrd p e he κ _ hx0
  rw [hW.compat, hy] at h1
  have := Real.exp_injective h1
  linarith

theorem exists_mem_fieldRange_coeff_zero_eq (hW : IsMixedCharHahnEmbedding g p e κ) : ∀ a ∈ (algebraMap kk κ).fieldRange, ∃ x ∈ (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange,
    ‖x‖ ≤ 1 ∧ x.coeff 0 = a := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨u, hu⟩ := g.ρ_surj c
  refine ⟨_, ⟨(u : g.Eb), rfl⟩, ?_, ?_⟩
  · rw [hW.compat]
    have : g.vE (u : g.Eb) ≤ 1 := u.2
    exact_mod_cast this
  · rw [hW.res u, hu]

theorem exists_mem_ratGrp_natCast_mul_eq : ∀ γ ∈ ratSubgroup, ∀ n : ℕ, 0 < n → ∃ h ∈ ratSubgroup, (n : ℝ) * h = γ := by
  rintro γ ⟨q, rfl⟩ n hn
  refine ⟨(q / n : ℚ), ⟨q / n, rfl⟩, ?_⟩
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

theorem fieldRange_le_toSubfield (L : IntermediateField g.Eb (TeichmullerSeries p e κ)) : (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange ≤ L.toSubfield := by
  rintro _ ⟨c, rfl⟩
  exact L.algebraMap_mem c

theorem exists_finset_isAlgebraic_over_fieldRange (L : IntermediateField g.Eb (TeichmullerSeries p e κ)) (hL : Algebra.trdeg g.Eb L < Cardinal.aleph0) :
    ∃ t : Finset (TeichmullerSeries p e κ), ∀ x ∈ L.toSubfield,
      IsAlgebraic (IntermediateField.adjoin (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange (t : Set (TeichmullerSeries p e κ))) x :=
  exists_finset_isAlgebraic_adjoin_subfield_of_trdeg_lt (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange (fun c => RingHom.mem_fieldRange.2 ⟨c, rfl⟩) L hL

end

theorem embedsIntoMixedCharAmbientFields_of_section (hS : ExistsSectionOfIsometricEmbedding.{u}) (hB : ExistsIsometricEmbeddingOfFiniteTranscendence.{u}) : EmbedsIntoMixedCharAmbientFields.{u} := by
  intro kk _ _ g p _ _ _ e κ _ _ _ _ _ _ _ _ he hrk hW
  show Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (TeichmullerSeries p e κ)
  have hv := valuation_natCast_eq_exp_neg g p e κ he hW
  have : IsAlgClosed (toValuedField g p e hv).F := g.ground.1
  obtain ⟨s, hM⟩ := hS p e he kk κ (toValuedField g p e hv) (algebraMap kk κ) (algebraMap g.Eb (TeichmullerSeries p e κ))
    (fun x => hW.compat x) (fun u => hW.res u) (fun x => by
      obtain ⟨a, ha⟩ := hW.coef x (algebraMap g.Eb (TeichmullerSeries p e κ) x).order
      exact ⟨a, ha.symm⟩)
  intro K _ _ htr w hw
  obtain ⟨J, hJ1, hJ2⟩ := hB p e he kk κ (toValuedField g p e hv) s (algebraMap g.Eb (TeichmullerSeries p e κ)) (exists_algebraicIndependent_fin_of_not_isRkFinite hrk) hM K w hw
    (exists_finset_isAlgebraic_adjoin_of_finite_trdeg htr)
  refine ⟨{ J with commutes' := hJ1 }, fun f => NNReal.eq ?_⟩
  rw [coe_nnnorm]
  exact hJ2 f

theorem mixedCharAmbientFields_satisfyAxioms_of_isometricEquiv (h2a : ExistsIsometricRingEquivExtending.{u}) (hLc : LeadingCoeffsAlgebraicOverFinite.{u}) (hIO : ExistsAlgebraicIndependentOver.{u}) (hGI : GaussNormLeOfAlgebraicIndependent.{u}) : MixedCharAmbientFieldsSatisfyAxioms.{u} := by
  intro kk _ _ g p _ _ _ e κ _ _ _ _ _ _ _ _ he hrk hW
  show IsAmbientField g.vE (TeichmullerSeries p e κ)
  have hk₁ : IsAlgClosed (algebraMap kk κ).fieldRange := isAlgClosed_fieldRange _
  have hF₁ : IsAlgClosed (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange := isAlgClosed_fieldRange _
  have hind : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent (algebraMap kk κ).fieldRange a := fun n => by
    obtain ⟨a, ha⟩ := exists_algebraicIndependent_fin_of_not_isRkFinite hrk n
    exact ⟨a, algebraicIndependent_fieldRange a ha⟩
  refine ⟨hW.compat, pAdicHahnSeriesFieldProperties.f3 p e he κ, isCompleteV_normValuation p e he κ, ?_, ?_⟩
  · intro L hL σ hσ
    let eL : L.toSubfield →+* L :=
      { toFun := fun z => ⟨z.1, z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let σ' : L.toSubfield →+* TeichmullerSeries p e κ := (σ : L →+* TeichmullerSeries p e κ).comp eL
    have hfix : ∀ x : L.toSubfield, (x : TeichmullerSeries p e κ) ∈ (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange → σ' x = x := by
      rintro ⟨x, hx⟩ ⟨c, rfl⟩
      show σ ⟨algebraMap g.Eb (TeichmullerSeries p e κ) c, hx⟩ = algebraMap g.Eb (TeichmullerSeries p e κ) c
      have : (⟨algebraMap g.Eb (TeichmullerSeries p e κ) c, hx⟩ : L) = algebraMap g.Eb L c := Subtype.ext rfl
      rw [this, σ.commutes]
    obtain ⟨T, hT1, hT2⟩ := h2a p e he κ (algebraMap kk κ).fieldRange ratSubgroup (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange L.toSubfield
      hk₁ hF₁ hind (mem_sub_ratGrp_of_mem_fieldRange g p e κ hW) (exists_mem_fieldRange_ord_eq g p e κ he hW) (exists_mem_fieldRange_coeff_zero_eq g p e κ hW) (fieldRange_le_toSubfield g p e κ L) (exists_finset_isAlgebraic_over_fieldRange g p e κ L hL)
      σ' (fun x => hσ ⟨x.1, x.2⟩) hfix
    have hTc : ∀ c : g.Eb, T (algebraMap g.Eb (TeichmullerSeries p e κ) c) = algebraMap g.Eb (TeichmullerSeries p e κ) c := fun c => by
      have h1 := hT2 ⟨algebraMap g.Eb (TeichmullerSeries p e κ) c, L.algebraMap_mem c⟩
      rw [h1]
      exact hfix _ ⟨c, rfl⟩
    exact ⟨AlgEquiv.ofRingEquiv (f := T) hTc, fun z => hT1 z, fun z => hT2 ⟨z.1, z.2⟩⟩
  · intro L hL n r hr
    obtain ⟨κ₁, t, hk, -, hlc, halg⟩ := hLc p e he κ (algebraMap kk κ).fieldRange ratSubgroup (algebraMap g.Eb (TeichmullerSeries p e κ)).fieldRange
      L.toSubfield (mem_sub_ratGrp_of_mem_fieldRange g p e κ hW) (exists_mem_fieldRange_ord_eq g p e κ he hW) exists_mem_ratGrp_natCast_mul_eq (fieldRange_le_toSubfield g p e κ L) (exists_finset_isAlgebraic_over_fieldRange g p e κ L hL)
    obtain ⟨a, ha⟩ := hIO κ (algebraMap kk κ).fieldRange κ₁ t hk halg hind n
    let gg : Fin n → ℝ := fun i => -Real.log (r i)
    refine ⟨fun i => single (gg i) (a i), fun i => NNReal.eq ?_, fun P d => ?_⟩
    · rw [coe_normValuation_apply, normSingle_of_zeroAndOneEqSingle zero_and_one_eq_single p e he κ _ _ (ha.ne_zero i)]
      simp only [gg, neg_neg]
      exact Real.exp_log (NNReal.coe_pos.2 (hr i))
    · let eL' : L →+* L.toSubfield :=
        { toFun := fun z => ⟨z.1, z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have h := hGI p e he κ L.toSubfield κ₁ hlc n a gg ha (MvPolynomial.map eL' P) d
      rw [MvPolynomial.coeff_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
      have hprod : ∏ i, ((r i : ℝ) ^ d i) = Real.exp (-(∑ i, (d i : ℝ) * gg i)) := by
        simp only [gg, mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.exp_nat_mul, Real.exp_log (NNReal.coe_pos.2 (hr i))]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_prod, coe_normValuation_apply, coe_normValuation_apply]
      simp only [NNReal.coe_pow]
      rw [hprod]
      exact h

end MixedCharHahnEmbedding
end Desingularization.SemistableReduction.LevelIdeals
