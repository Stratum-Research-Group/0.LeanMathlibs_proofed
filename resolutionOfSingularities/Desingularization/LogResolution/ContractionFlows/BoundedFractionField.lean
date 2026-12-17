import Desingularization.LogResolution.ContractionFlows.VisibleFlows
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def boundedSeries : Subring (PowerSeries Ω) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

noncomputable def supNormValuation : Valuation (boundedSeries Ω) ℝ≥0 where
  toFun f := (⟨Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((0 : boundedSeries Ω) : PowerSeries Ω) = 0; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero])
  map_one' := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((1 : boundedSeries Ω) : PowerSeries Ω) = 1; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one])
  map_mul' f g := NNReal.eq (by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((f * g : boundedSeries Ω) : PowerSeries Ω) =
      Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) * Desingularization.NonarchimedeanAnalysis.supNorm (g : PowerSeries Ω)
    simp only [Subring.coe_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le f.2 g.2

lemma coe_supNormValuation_apply (f : boundedSeries Ω) : (supNormValuation Ω f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) := rfl

lemma nonZeroDivisors_le_supp_primeCompl : nonZeroDivisors (boundedSeries Ω) ≤ (supNormValuation Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (supNormValuation Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (s : PowerSeries Ω) = 0 := by
    rw [← coe_supNormValuation_apply, h]; rfl
  exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev BoundedFractionField := FractionRing (boundedSeries Ω)

noncomputable def fractionValuation : Valuation (BoundedFractionField Ω) ℝ≥0 := (supNormValuation Ω).extendToLocalization (nonZeroDivisors_le_supp_primeCompl Ω) (BoundedFractionField Ω)

noncomputable def absBoundedFraction : AbsoluteValue (BoundedFractionField Ω) ℝ where
  toFun x := (fractionValuation Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((fractionValuation Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev NormedBoundedFractionField := WithAbs (absBoundedFraction Ω)

lemma norm_eq_fractionValuation (x : NormedBoundedFractionField Ω) : ‖x‖ = (fractionValuation Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistNormedBoundedFractionField : IsUltrametricDist (NormedBoundedFractionField Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_eq_fractionValuation, norm_eq_fractionValuation, norm_eq_fractionValuation, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionValuation Ω).map_add _ _

noncomputable def toNormedFractionField : boundedSeries Ω →+* NormedBoundedFractionField Ω :=
  (WithAbs.equiv (absBoundedFraction Ω)).symm.toRingHom.comp (algebraMap (boundedSeries Ω) (BoundedFractionField Ω))

lemma norm_toNormedFractionField (f : boundedSeries Ω) : ‖toNormedFractionField Ω f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries Ω) := by
  rw [norm_eq_fractionValuation]
  show (fractionValuation Ω (algebraMap _ _ f) : ℝ) = _
  rw [fractionValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

lemma exists_eq_toNormedFractionField_div (x : NormedBoundedFractionField Ω) : ∃ a b : boundedSeries Ω, x = toNormedFractionField Ω a / toNormedFractionField Ω b := by
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := boundedSeries Ω) (WithAbs.ofAbs x)
  refine ⟨a, b, ?_⟩
  rw [← WithAbs.toAbs_ofAbs (absBoundedFraction Ω) x, ← hab]; rfl

noncomputable def boundedConst : Ω →+* boundedSeries Ω :=
  (PowerSeries.C : Ω →+* PowerSeries Ω).codRestrict (boundedSeries Ω) (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)

lemma norm_toNormedFractionField_boundedConst (a : Ω) : ‖toNormedFractionField Ω (boundedConst Ω a)‖ = ‖a‖ := by
  rw [norm_toNormedFractionField]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

end

section

lemma mk_closure_le_mk_pow_alephZero {X : Type u} [MetricSpace X] (s : Set X) :
    Cardinal.mk (closure s) ≤ Cardinal.mk s ^ Cardinal.aleph0 := by
  have h : ∀ x : closure s, ∃ u : ℕ → s,
      Filter.Tendsto (fun n => (u n : X)) Filter.atTop (nhds (x : X)) :=
    fun x => by
      obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.1 x.2
      exact ⟨fun n => ⟨u n, hu n⟩, ht⟩
  choose u hu using h
  have hinj : Function.Injective u := fun x y hxy => by
    apply Subtype.ext
    have := hu y
    rw [← hxy] at this
    exact tendsto_nhds_unique (hu x) this
  calc Cardinal.mk (closure s) ≤ Cardinal.mk (ℕ → s) := Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk s ^ Cardinal.aleph0 := by
      rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.BoundedSeriesFractionField
