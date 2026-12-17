import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse
import Foliation.AllRanks.Resolution.ChartRingTransformLemmas

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

namespace ChartOverLowerInvariant

variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)

lemma coe_radicalInChart : ((ci.radicalInChart : ci.chartRing) : ci.AdjoinRadicalAway) = ci.radical := rfl

lemma coe_algebraMap_chartRing (f : M) : ((algebraMap M ci.chartRing f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.toAdjoinRadicalAway f := rfl

lemma radical_pow_w_mul_transform (f : M) : ci.radical ^ ci.denominator * (ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ))) = ci.toAdjoinRadicalAway f := by
  rw [← BlowupChartTransforms.radicalZpow_natCast, mul_left_comm, BlowupChartTransforms.radicalZpow_mul_radicalZpow_neg, mul_one]

lemma transform_mem_chartRing_of_mem_Jr_one (hw : 1 ≤ ci.denominator) {f : M} (hf : f ∈ ci.reesIdeal 1) :
    ci.toAdjoinRadicalAway f * ci.radicalZpow (-(ci.denominator : ℤ)) ∈ ci.chartRing :=
  BlowupChartTransforms.ι_mul_radicalZpow_neg_mem_of_mem_Jr_of_eq_mul ci hw (by simp) hf

lemma algebraMap_eq_radicalInChart_pow_mul_transform (hw : 1 ≤ ci.denominator) {f : M} (hf : f ∈ ci.reesIdeal 1) :
    algebraMap M ci.chartRing f = ci.radicalInChart ^ ci.denominator * ⟨_, transform_mem_chartRing_of_mem_Jr_one ci hw hf⟩ := by
  apply Subtype.ext
  simp only [coe_algebraMap_chartRing, Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_radicalInChart]
  rw [radical_pow_w_mul_transform]

variable (Δ : DerivationDatum M)

lemma ideal_map_le_R1 (hw : 1 ≤ ci.denominator) (hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) :
    Δ.ideal.map (algebraMap M ci.chartRing) ≤ ci.chartIdeal Δ := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, algebraMap_eq_radicalInChart_pow_mul_transform ci hw (hRJ f hf)]
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨f, hf, rfl⟩

lemma radicalInChart_pow_mul_mem_map_of_mem_R1 (y : ci.chartRing) (hy : y ∈ ci.chartIdeal Δ) :
    ci.radicalInChart ^ ci.denominator * y ∈ Δ.ideal.map (algebraMap M ci.chartRing) := by
  unfold BlowupChartData.chartIdeal at hy
  induction hy using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨f, hf, hmf⟩ := hm
    have : ci.radicalInChart ^ ci.denominator * m = algebraMap M ci.chartRing f := by
      apply Subtype.ext
      simp only [coe_algebraMap_chartRing, Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_radicalInChart, hmf]
      rw [radical_pow_w_mul_transform]
    rw [this]
    exact Ideal.mem_map_of_mem _ hf
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hx

lemma single_one_eq_fieldToLocal_single (i : Fin r) : (Pi.single i (1 : ci.AdjoinRadicalAway) : Fin r → ci.AdjoinRadicalAway) = ci.fieldToLocal (Pi.single i (1 : M)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [BlowupChartData.fieldToLocal]
  · simp [BlowupChartData.fieldToLocal, h]

lemma fieldToLocal_add (η ζ : Fin r → M) : ci.fieldToLocal (η + ζ) = ci.fieldToLocal η + ci.fieldToLocal ζ := by
  funext j; simp [BlowupChartData.fieldToLocal]

lemma fieldToLocal_smul (c : M) (η : Fin r → M) : ci.fieldToLocal (c • η) = ci.toAdjoinRadicalAway c • ci.fieldToLocal η := by
  funext j; simp [BlowupChartData.fieldToLocal]

lemma fieldToLocal_sum {ι : Type*} (s : Finset ι) (η : ι → Fin r → M) :
    ci.fieldToLocal (∑ t ∈ s, η t) = ∑ t ∈ s, ci.fieldToLocal (η t) := by
  funext j; simp [BlowupChartData.fieldToLocal, Finset.sum_apply, _root_.map_sum]

lemma smul_mem_chartFields_of_mem_chartRing (m : ci.AdjoinRadicalAway) (hm : m ∈ ci.chartRing) {v : Fin r → ci.AdjoinRadicalAway} (hv : v ∈ ci.chartFields) : m • v ∈ ci.chartFields := by
  have := ci.chartFields.smul_mem (⟨m, hm⟩ : ci.chartRing) hv
  exact this

lemma scaled_Y_mem_chartFields (l : Fin ci.numContacts) : (fun i => ci.radical ^ ci.scaledWeight l * ci.toAdjoinRadicalAway (ci.transversalField l i)) ∈ ci.chartFields := by
  have : ci.chartBasis (Fin.castAdd ci.complementRank l) ∈ ci.chartFields := Submodule.subset_span ⟨_, rfl⟩
  simpa [BlowupChartData.chartBasis] using this

lemma fieldToLocal_β_mem_chartFields (t : Fin ci.complementRank) : ci.fieldToLocal (ci.β t) ∈ ci.chartFields := by
  have : ci.chartBasis (Fin.natAdd ci.numContacts t) ∈ ci.chartFields := Submodule.subset_span ⟨_, rfl⟩
  simp only [BlowupChartData.chartBasis, Fin.addCases_right] at this
  exact this

lemma radical_pow_sum_wa_smul_fieldToLocal_mem_chartFields (hdec : ∀ η : Fin r → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t) (η : Fin r → M) :
    ci.radical ^ (∑ l, ci.scaledWeight l) • ci.fieldToLocal η ∈ ci.chartFields := by
  obtain ⟨⟨c, d⟩, hcd, -⟩ := hdec η
  simp only at hcd
  rw [hcd, fieldToLocal_add, fieldToLocal_sum, fieldToLocal_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  apply add_mem
  · apply Submodule.sum_mem
    intro l _
    rw [fieldToLocal_smul, smul_comm]
    apply smul_mem_chartFields_of_mem_chartRing ci _ (BlowupChartTransforms.ι_mem ci (c l))
    have hle : ci.scaledWeight l ≤ ∑ l, ci.scaledWeight l :=
      Finset.single_le_sum (f := ci.scaledWeight) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have e : ci.radical ^ (∑ l, ci.scaledWeight l) • ci.fieldToLocal (ci.transversalField l)
        = ci.radical ^ (∑ l, ci.scaledWeight l - ci.scaledWeight l) • (fun i => ci.radical ^ ci.scaledWeight l * ci.toAdjoinRadicalAway (ci.transversalField l i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, BlowupChartData.fieldToLocal]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e]
    exact smul_mem_chartFields_of_mem_chartRing ci _ (pow_mem ci.radical_mem_chartRing _) (scaled_Y_mem_chartFields ci l)
  · apply Submodule.sum_mem
    intro t _
    rw [fieldToLocal_smul, smul_comm]
    apply smul_mem_chartFields_of_mem_chartRing ci _ (BlowupChartTransforms.ι_mem ci (d t))
    exact smul_mem_chartFields_of_mem_chartRing ci _ (pow_mem ci.radical_mem_chartRing _) (fieldToLocal_β_mem_chartFields ci t)

theorem chart_eq_base_near_of_invariantLexLt : AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} := by
  intro M _ Δ r hr ci v hyp q1 hq1 hR1 hinv
  obtain ⟨hD, hw, hN, hv, hpk, hYx, hβx, hdec, hwa, hSJ, hF, hx, hRJ, hdeg, hdeg0, hP⟩ := hyp
  have hRM := ideal_map_le_R1 ci Δ hw hRJ
  have hRq : Δ.ideal ≤ q1.comap (algebraMap M ci.chartRing) := by
    intro f hf
    exact hR1 (hRM (Ideal.mem_map_of_mem _ hf))
  have htriv : FiltrationTrivialAt (q1.comap (algebraMap M ci.chartRing)) ci.reesIdeal :=
    (hP _ (Ideal.comap_isPrime _ q1) hRq).2.2 hinv

  have hs : ci.radicalInChart ∉ q1 := by
    intro hs
    apply htriv 1
    intro y hy
    rw [Ideal.mem_comap, algebraMap_eq_radicalInChart_pow_mul_transform ci hw hy]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem q1 hs _ (by omega))
  have hsp : ∀ n : ℕ, ci.radicalInChart ^ n ∉ q1 := fun n h => hs (hq1.mem_of_pow_mem n h)
  refine ⟨fun _ => hs, ⟨ci.radicalInChart, hs, 1, ?_⟩, fun i => ⟨ci.radicalInChart ^ (∑ l, ci.scaledWeight l), hsp _, ?_⟩, hRM,
    fun y hy => ⟨ci.radicalInChart ^ ci.denominator, hsp _, radicalInChart_pow_mul_mem_map_of_mem_R1 ci Δ y hy⟩⟩
  · rw [coe_radicalInChart, BlowupChartTransforms.radical_mul_radicalInv]; simp
  · rw [SubmonoidClass.coe_pow, coe_radicalInChart, single_one_eq_fieldToLocal_single]
    exact radical_pow_sum_wa_smul_fieldToLocal_mem_chartFields ci hdec _

end ChartOverLowerInvariant

theorem chart_eq_base_near_of_invariantLexLt : AnyUniverse.BlowupChartLocalizationWhereInvariantLess.{u} := ChartOverLowerInvariant.chart_eq_base_near_of_invariantLexLt

end Foliation.AllRanks.Resolution

end
