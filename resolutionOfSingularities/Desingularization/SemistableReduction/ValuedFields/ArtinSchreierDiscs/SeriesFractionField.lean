import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def IsBoundedSeries : Subring (PowerSeries Ω) where
  carrier := {f | IsBounded f}
  mul_mem' := hasBoundedCoeffs_mul
  one_mem' := hasBoundedCoeffs_one
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  neg_mem' := hasBoundedCoeffs_neg

noncomputable def valuationBound : Valuation (IsBoundedSeries Ω) ℝ≥0 where
  toFun f := (⟨supNorm (f : PowerSeries Ω), supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show supNorm ((0 : IsBoundedSeries Ω) : PowerSeries Ω) = 0; simp [supNorm_zero])
  map_one' := NNReal.eq (by
    show supNorm ((1 : IsBoundedSeries Ω) : PowerSeries Ω) = 1; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    show supNorm ((f * g : IsBoundedSeries Ω) : PowerSeries Ω) =
      supNorm (f : PowerSeries Ω) * supNorm (g : PowerSeries Ω)
    simp only [Subring.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact supNorm_add_le f.2 g.2

lemma boundValue_coe (f : IsBoundedSeries Ω) : (valuationBound Ω f : ℝ) = supNorm (f : PowerSeries Ω) := rfl

lemma support_spec : nonZeroDivisors (IsBoundedSeries Ω) ≤ (valuationBound Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (valuationBound Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : supNorm (s : PowerSeries Ω) = 0 := by
    rw [← boundValue_coe, h]; rfl
  exact Subtype.ext (eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev fractionFieldOfSeries := FractionRing (IsBoundedSeries Ω)

noncomputable def valuationFunction : Valuation (fractionFieldOfSeries Ω) ℝ≥0 := (valuationBound Ω).extendToLocalization (support_spec Ω) (fractionFieldOfSeries Ω)

noncomputable def absValue : AbsoluteValue (fractionFieldOfSeries Ω) ℝ where
  toFun x := (valuationFunction Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((valuationFunction Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev seriesFunction := WithAbs (absValue Ω)

lemma norm_series (x : seriesFunction Ω) : ‖x‖ = (valuationFunction Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistSeriesFunction : IsUltrametricDist (seriesFunction Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_series, norm_series, norm_series, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (valuationFunction Ω).map_add _ _

noncomputable def substitutionMap : IsBoundedSeries Ω →+* seriesFunction Ω :=
  (WithAbs.equiv (absValue Ω)).symm.toRingHom.comp (algebraMap (IsBoundedSeries Ω) (fractionFieldOfSeries Ω))

lemma norm_inverseMap (f : IsBoundedSeries Ω) : ‖substitutionMap Ω f‖ = supNorm (f : PowerSeries Ω) := by
  rw [norm_series]
  show (valuationFunction Ω (algebraMap _ _ f) : ℝ) = _
  rw [valuationFunction, Valuation.extendToLocalization_apply_map_apply]; rfl

lemma exists_eq_substitutionMap_div (x : seriesFunction Ω) : ∃ a b : IsBoundedSeries Ω, x = substitutionMap Ω a / substitutionMap Ω b := by
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := IsBoundedSeries Ω) (WithAbs.ofAbs x)
  refine ⟨a, b, ?_⟩
  rw [← WithAbs.toAbs_ofAbs (absValue Ω) x, ← hab]; rfl

noncomputable def seriesCoeff : Ω →+* IsBoundedSeries Ω :=
  (PowerSeries.C : Ω →+* PowerSeries Ω).codRestrict (IsBoundedSeries Ω) (fun a => hasBoundedCoeffs_C a)

lemma norm_psi_constant (a : Ω) : ‖substitutionMap Ω (seriesCoeff Ω a)‖ = ‖a‖ := by
  rw [norm_inverseMap]; exact supNorm_C a

end

section

lemma mk_closure_le {X : Type u} [MetricSpace X] (s : Set X) :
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

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
