import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.IsometricEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.MixedCharAmbientFields
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.GroundProperties
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianValues
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
namespace EqualCharHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

@[reducible] noncomputable def valuedFieldOfGround {kk : Type u} [Field kk] (g : RankOneBase kk) : IsometricHahnEmbedding.ValuedFieldWithResidue kk where
  F := g.Eb
  v := g.vE
  ρ := g.ρ
  ρ_surj := g.ρ_surj
  ρ_ker := g.ρ_ker

def valuedFieldCoefficientField {kk : Type u} [Field kk] {g : RankOneBase kk} (s : CoefficientField g) : (valuedFieldOfGround g).CoefficientField := ⟨s.s, s.le, s.sec⟩

def valueAddSubgroup {kF : Type u} [Field kF] (D : IsometricHahnEmbedding.ValuedFieldWithResidue kF) : AddSubgroup ℝ where
  carrier := {γ | D.IsValue γ}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x * y, ?_⟩
    rw [map_mul, NNReal.coe_mul, hx, hy, ← Real.exp_add]
    congr 1; ring
  neg_mem' := by
    rintro a ⟨x, hx⟩
    refine ⟨x⁻¹, ?_⟩
    rw [map_inv₀, NNReal.coe_inv, hx, ← Real.exp_neg]

theorem hahnEmbeddingExists_of_existsMatchedIsometricEmbedding (hE : IsometricHahnEmbedding.ExistsMatchedIsometricEmbedding.{u}) : HahnEmbeddingExists.{u} := by
  intro kk _ _ g p _ _ _ s κ _ _ _
  have : IsAlgClosed (valuedFieldOfGround g).F := g.ground.1
  obtain ⟨_, j, -, hiso, -, hc, hsub⟩ := hE kk κ (valuedFieldOfGround g) (algebraMap kk κ) (valueAddSubgroup (valuedFieldOfGround g)) (valuedFieldCoefficientField s) (fun _ => Iff.rfl)
  let inst : Algebra g.Eb (RealHahnSeriesField κ) := j.toAlgebra
  have hW : IsHahnEmbedding g s κ :=
    { compat := fun c => hiso c
      const := fun c => hc c
      coef := fun c γ => by
        have hs : ∀ γ, (j c).coeff γ ∈ (algebraMap kk κ).fieldRange.toSubring ∧ ((j c).coeff γ ≠ 0 → γ ∈ valueAddSubgroup (valuedFieldOfGround g)) := hsub c
        obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (hs γ).1
        exact ⟨a, ha.symm⟩
      supp := fun c γ hne => by
        have hs : ∀ γ, (j c).coeff γ ∈ (algebraMap kk κ).fieldRange.toSubring ∧ ((j c).coeff γ ≠ 0 → γ ∈ valueAddSubgroup (valuedFieldOfGround g)) := hsub c
        obtain ⟨x, hx⟩ := (hs γ).2 hne
        have hx0 : x ≠ 0 := by
          rintro rfl
          have : ((g.vE (0 : g.Eb) : ℝ≥0) : ℝ) = Real.exp (-γ) := hx
          rw [map_zero, NNReal.coe_zero] at this
          exact (Real.exp_pos _).ne' this.symm
        obtain ⟨q, hq⟩ := MixedCharHahnEmbedding.exists_rat_valuation_eq_exp_neg g x hx0
        have : ((g.vE x : ℝ≥0) : ℝ) = Real.exp (-γ) := hx
        rw [hq] at this
        exact ⟨q, by linarith [Real.exp_injective this]⟩ }
  exact ⟨inst, hW⟩

section
variable {kk : Type u} [Field kk] (g : RankOneBase kk) (s : CoefficientField g) (κ : Type u) [Field κ] [Algebra kk κ] [Algebra g.Eb (RealHahnSeriesField κ)]

theorem coeff_zero_algebraMap_eq_residueMap (hW : IsHahnEmbedding g s κ) (u : g.vE.integer) :
    (algebraMap g.Eb (RealHahnSeriesField κ) (u : g.Eb)).coeff 0 = algebraMap kk κ (g.ρ u) := by
  have hm : g.vE ((u : g.Eb) - s.s (g.ρ u)) < 1 := by
    have h := (g.ρ_ker (u - ⟨s.s (g.ρ u), s.le (g.ρ u)⟩)).1 (by rw [map_sub, s.sec, sub_self])
    simpa using h
  have h1 : ‖algebraMap g.Eb (RealHahnSeriesField κ) ((u : g.Eb) - s.s (g.ρ u))‖ < 1 := by
    rw [hW.compat]; exact_mod_cast hm
  have h0 := (RealHahnSeriesField.norm_lt_one_iff.1 h1) 0 le_rfl
  have hsplit : algebraMap g.Eb (RealHahnSeriesField κ) (u : g.Eb) =
      algebraMap g.Eb (RealHahnSeriesField κ) ((u : g.Eb) - s.s (g.ρ u)) + RealHahnSeriesField.C (algebraMap kk κ (g.ρ u)) := by
    rw [← hW.const, ← map_add, sub_add_cancel]
  rw [hsplit, RealHahnSeriesField.coeff_add, h0, RealHahnSeriesField.coeff_C_zero, zero_add]

theorem mem_restrictedSeries_of_mem_fieldRange (hW : IsHahnEmbedding g s κ) : ∀ x ∈ (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange,
    x ∈ IsometricHahnEmbedding.restrictedSeries MixedCharHahnEmbedding.ratSubgroup (algebraMap kk κ).fieldRange.toSubring := by
  rintro _ ⟨c, rfl⟩ γ
  refine ⟨?_, fun hne => hW.supp c γ hne⟩
  obtain ⟨a, ha⟩ := hW.coef c γ
  exact RingHom.mem_fieldRange.2 ⟨a, ha.symm⟩

theorem exists_mem_fieldRange_order_eq (hW : IsHahnEmbedding g s κ) : ∀ γ ∈ MixedCharHahnEmbedding.ratSubgroup, ∃ x ∈ (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange, x ≠ 0 ∧ x.order = γ := by
  rintro γ ⟨q, rfl⟩
  obtain ⟨y, hy0, hy⟩ := MixedCharHahnEmbedding.exists_valuation_eq_exp_neg_ratCast g q
  have hx0 : algebraMap g.Eb (RealHahnSeriesField κ) y ≠ 0 := (map_ne_zero _).2 hy0
  refine ⟨_, ⟨y, rfl⟩, hx0, ?_⟩
  have h1 := RealHahnSeriesField.norm_of_ne_zero hx0
  rw [hW.compat, hy] at h1
  have := Real.exp_injective h1
  linarith

theorem exists_mem_fieldRange_norm_le_one_coeff_zero_eq (hW : IsHahnEmbedding g s κ) : ∀ a ∈ (algebraMap kk κ).fieldRange, ∃ x ∈ (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange,
    ‖x‖ ≤ 1 ∧ x.coeff 0 = a := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨u, hu⟩ := g.ρ_surj c
  refine ⟨_, ⟨(u : g.Eb), rfl⟩, ?_, ?_⟩
  · rw [hW.compat]
    have : g.vE (u : g.Eb) ≤ 1 := u.2
    exact_mod_cast this
  · rw [coeff_zero_algebraMap_eq_residueMap g s κ hW u, hu]

theorem fieldRange_algebraMap_le_toSubfield (L : IntermediateField g.Eb (RealHahnSeriesField κ)) : (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange ≤ L.toSubfield := by
  rintro _ ⟨c, rfl⟩
  exact L.algebraMap_mem c

theorem exists_finset_isAlgebraic_adjoin_of_trdeg_finite (L : IntermediateField g.Eb (RealHahnSeriesField κ)) (hL : Algebra.trdeg g.Eb L < Cardinal.aleph0) :
    ∃ t : Finset (RealHahnSeriesField κ), ∀ x ∈ L.toSubfield,
      IsAlgebraic (IntermediateField.adjoin (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange (t : Set (RealHahnSeriesField κ))) x :=
  MixedCharHahnEmbedding.exists_finset_isAlgebraic_adjoin_subfield_of_trdeg_lt (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange (fun c => RingHom.mem_fieldRange.2 ⟨c, rfl⟩) L hL

end

theorem isCompleteValuation_normValuation_hahnSeries (κ : Type u) [Field κ] : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation (Desingularization.SemistableReduction.LevelSubrings.normValuation (RealHahnSeriesField κ)) := by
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

theorem embedsIntoEqualCharAmbientFields_of_existsSection (hS : IsometricHahnEmbedding.ExistsSectionOfIsometry.{u}) (hB : IsometricHahnEmbedding.ExtendsIsometricToFinitelyGenerated.{u}) : EmbedsIntoEqualCharAmbientFields.{u} := by
  intro kk _ _ g p _ _ _ s κ _ _ _ _ hrk hW
  show Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (RealHahnSeriesField κ)
  have : IsAlgClosed (valuedFieldOfGround g).F := g.ground.1
  obtain ⟨sec, hM⟩ := hS kk κ (valuedFieldOfGround g) (algebraMap kk κ) (algebraMap g.Eb (RealHahnSeriesField κ))
    (fun x => hW.compat x) (fun u => coeff_zero_algebraMap_eq_residueMap g s κ hW u) (fun x => by
      obtain ⟨a, ha⟩ := hW.coef x (algebraMap g.Eb (RealHahnSeriesField κ) x).order
      exact ⟨a, ha.symm⟩)
  intro K _ _ htr w hw
  obtain ⟨J, hJ1, hJ2⟩ := hB kk κ (valuedFieldOfGround g) sec (algebraMap g.Eb (RealHahnSeriesField κ)) (MixedCharHahnEmbedding.exists_algebraicIndependent_fin_of_not_isRkFinite hrk) hM K w hw
    (MixedCharHahnEmbedding.exists_finset_isAlgebraic_adjoin_of_finite_trdeg htr)
  refine ⟨{ J with commutes' := hJ1 }, fun f => NNReal.eq ?_⟩
  rw [coe_nnnorm]
  exact hJ2 f

theorem equalCharAmbientFieldsSatisfyAxioms_of_isometryExtends (h2a : IsometricHahnEmbedding.IsometryExtendsToRingEquiv.{u}) (hLc : IsometricHahnEmbedding.LeadingCoeffsAlgebraicOverFiniteAdjoin.{u}) (hIO : TeichmullerExpansion.TeichmullerSeries.ExistsAlgebraicIndependentOver.{u}) (hGI : IsometricHahnEmbedding.GaussNormBoundOfAlgebraicIndependent.{u}) : EqualCharAmbientFieldsSatisfyAxioms.{u} := by
  intro kk _ _ g p _ _ _ s κ _ _ _ _ hrk hW
  show IsAmbientField g.vE (RealHahnSeriesField κ)
  have hk₁ : IsAlgClosed (algebraMap kk κ).fieldRange := MixedCharHahnEmbedding.isAlgClosed_fieldRange _
  have hF₁ : IsAlgClosed (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange := MixedCharHahnEmbedding.isAlgClosed_fieldRange _
  have hind : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent (algebraMap kk κ).fieldRange a := fun n => by
    obtain ⟨a, ha⟩ := MixedCharHahnEmbedding.exists_algebraicIndependent_fin_of_not_isRkFinite hrk n
    exact ⟨a, MixedCharHahnEmbedding.algebraicIndependent_fieldRange a ha⟩
  refine ⟨hW.compat, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ, isCompleteValuation_normValuation_hahnSeries κ, ?_, ?_⟩
  · intro L hL σ hσ
    let eL : L.toSubfield →+* L :=
      { toFun := fun z => ⟨z.1, z.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let σ' : L.toSubfield →+* RealHahnSeriesField κ := (σ : L →+* RealHahnSeriesField κ).comp eL
    have hfix : ∀ x : L.toSubfield, (x : RealHahnSeriesField κ) ∈ (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange → σ' x = x := by
      rintro ⟨x, hx⟩ ⟨c, rfl⟩
      show σ ⟨algebraMap g.Eb (RealHahnSeriesField κ) c, hx⟩ = algebraMap g.Eb (RealHahnSeriesField κ) c
      have : (⟨algebraMap g.Eb (RealHahnSeriesField κ) c, hx⟩ : L) = algebraMap g.Eb L c := Subtype.ext rfl
      rw [this, σ.commutes]
    obtain ⟨T, hT1, hT2⟩ := h2a κ (algebraMap kk κ).fieldRange MixedCharHahnEmbedding.ratSubgroup (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange L.toSubfield
      hk₁ hF₁ hind (mem_restrictedSeries_of_mem_fieldRange g s κ hW) (exists_mem_fieldRange_order_eq g s κ hW) (exists_mem_fieldRange_norm_le_one_coeff_zero_eq g s κ hW) (fieldRange_algebraMap_le_toSubfield g κ L) (exists_finset_isAlgebraic_adjoin_of_trdeg_finite g κ L hL)
      σ' (fun x => hσ ⟨x.1, x.2⟩) hfix
    have hTc : ∀ c : g.Eb, T (algebraMap g.Eb (RealHahnSeriesField κ) c) = algebraMap g.Eb (RealHahnSeriesField κ) c := fun c => by
      have h1 := hT2 ⟨algebraMap g.Eb (RealHahnSeriesField κ) c, L.algebraMap_mem c⟩
      rw [h1]
      exact hfix _ ⟨c, rfl⟩
    exact ⟨AlgEquiv.ofRingEquiv (f := T) hTc, fun z => hT1 z, fun z => hT2 ⟨z.1, z.2⟩⟩
  · intro L hL n r hr
    obtain ⟨κ₁, t, hk, -, hlc, halg⟩ := hLc κ (algebraMap kk κ).fieldRange MixedCharHahnEmbedding.ratSubgroup (algebraMap g.Eb (RealHahnSeriesField κ)).fieldRange
      L.toSubfield (mem_restrictedSeries_of_mem_fieldRange g s κ hW) (exists_mem_fieldRange_order_eq g s κ hW) MixedCharHahnEmbedding.exists_mem_ratGrp_natCast_mul_eq (fieldRange_algebraMap_le_toSubfield g κ L) (exists_finset_isAlgebraic_adjoin_of_trdeg_finite g κ L hL)
    obtain ⟨a, ha⟩ := hIO κ (algebraMap kk κ).fieldRange κ₁ t hk halg hind n
    let gg : Fin n → ℝ := fun i => -Real.log (r i)
    refine ⟨fun i => RealHahnSeriesField.single (gg i) (a i), fun i => NNReal.eq ?_, fun P d => ?_⟩
    · rw [MixedCharHahnEmbedding.coe_normValuation_apply, RealHahnSeriesField.norm_single _ (ha.ne_zero i)]
      simp only [gg, neg_neg]
      exact Real.exp_log (NNReal.coe_pos.2 (hr i))
    · let eL' : L →+* L.toSubfield :=
        { toFun := fun z => ⟨z.1, z.2⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have h := hGI κ L.toSubfield κ₁ hlc n a gg ha (MvPolynomial.map eL' P) d
      rw [MvPolynomial.coeff_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
      have hprod : ∏ i, ((r i : ℝ) ^ d i) = Real.exp (-(∑ i, (d i : ℝ) * gg i)) := by
        simp only [gg, mul_neg, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.exp_nat_mul, Real.exp_log (NNReal.coe_pos.2 (hr i))]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_prod, MixedCharHahnEmbedding.coe_normValuation_apply, MixedCharHahnEmbedding.coe_normValuation_apply]
      simp only [NNReal.coe_pow]
      rw [hprod]
      exact h

theorem equalCharResolutionImpliesGroundChartTheorem_of_embeddings (hC : CoefficientFieldExists.{u}) (hH : HahnEmbeddingExists.{u}) (hBig : EqualCharAmbientFieldsSatisfyAxioms.{u}) (hE : EmbedsIntoEqualCharAmbientFields.{u}) (hs : CorankInductionStepOnCharPGroundsWithMonoidFamily.{u}) (hLv : EqualCharacteristicGroundProperty.{u}) :
    EqualCharResolutionImpliesGroundChartTheorem.{u} := by
  intro hR p _ kk _ _ _ g _
  obtain ⟨s, κ, _, _, _, _, hrk, hA⟩ := equalCharAmbientFields_exist_of_hahnEmbedding hC infiniteTrdegAlgClosedExtension_exists hH kk g p
  have hO : IsAmbientFieldOfGround g (RealHahnSeriesField κ) := hBig kk g p s κ hrk hA
  have hc : CharP (RealHahnSeriesField κ) p := charP_of_injective_algebraMap (algebraMap g.Eb (RealHahnSeriesField κ)).injective p
  have hEL := Desingularization.SemistableReduction.LevelSubrings.embeddedLocalUniformizationOfResolution hR p Fact.out g.Eb (RealHahnSeriesField κ) (Desingularization.SemistableReduction.LevelSubrings.normValuation _) hc hO.algc hO.cpl
  intro rft
  have hEo : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE := algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (hLv p kk g rft)
  have hDiv := divisorOfMonomialIsMonomial_of_isAmbientFieldOfGround g (RealHahnSeriesField κ) hO hEo
  have : IsCharPGroundWithMonoidFamily g p := ⟨inferInstance, hEo⟩
  exact hasChartsAfterGaussExtensionOfHypotheses_of_isAmbientFieldOfGround g (RealHahnSeriesField κ) p hEL hO (hE kk g p s κ hrk hA) (corankInductionBase_of_isAmbientFieldOfGround g (RealHahnSeriesField κ) hO hDiv)
    (hs kk g p s κ hrk hA) (hLv p kk g rft).levEx hDiv rft

end EqualCharHahnEmbedding
end Desingularization.SemistableReduction.LevelIdeals
