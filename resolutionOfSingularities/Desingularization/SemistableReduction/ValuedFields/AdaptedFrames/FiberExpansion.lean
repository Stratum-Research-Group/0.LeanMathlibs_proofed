import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ApproximationDerivative
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma coeff_fiberAtZero (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) :
    coeff I (fiberAt hj 0 F) = coeff (Finsupp.mapDomain Subtype.val I) F := by
  show evalAt 0 (coordinateValuation hj F I) = _
  rw [evalAt_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_varChange, Finsupp.mapDomain_zero, zero_add]

lemma fiberAtZero_sum (hj : j ≤ n) {ι : Type*} (s : Finset ι) (F : ι → series n P) :
    fiberAt hj 0 (∑ i ∈ s, F i) = ∑ i ∈ s, fiberAt hj 0 (F i) := by
  ext I; rw [map_sum, coeff_fiberAtZero, map_sum]; simp only [coeff_fiberAtZero]

lemma coeff_mul_of_support_subset {F G : series n P} (hF : SupportedIn {m : Fin n | (m : ℕ) < j} F) (I : valuationVector n j →₀ ℕ) :
    coeff (Finsupp.mapDomain Subtype.val I) (F * G) =
      constantCoeff F * coeff (Finsupp.mapDomain Subtype.val I) G := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, Finsupp.mapDomain Subtype.val I)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨A, B⟩ hAB hne
    have hAB : A + B = Finsupp.mapDomain Subtype.val I := Finset.HasAntidiagonal.mem_antidiagonal.1 hAB
    by_cases hA : A = 0
    · exfalso; apply hne; subst hA; simp only [zero_add] at hAB; rw [hAB]
    · obtain ⟨m, hm⟩ : ∃ m, m ∈ A.support := by
        by_contra h; push Not at h; exact hA (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
      by_cases hc : coeff A F = 0
      · simp [hc]
      · exfalso
        have hlt : (m : ℕ) < j := hF A hc m hm
        have hm' : m ∈ (Finsupp.mapDomain Subtype.val I).support := by
          rw [Finsupp.mem_support_iff] at hm ⊢
          rw [← hAB]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
        have := Finsupp.mapDomain_support hm'
        simp only [Finset.mem_image] at this
        obtain ⟨i, _, rfl⟩ := this
        exact absurd i.2 (by omega)
  · intro h; exfalso; exact h (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add _))
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

noncomputable def EffectiveSet (z : Y.KKj) : MvPowerSeries (valuationVector n j) P := fiberAt hj 0 (Y.tayj z)

lemma coeff_expansion (z : Y.KKj) (I : valuationVector n j →₀ ℕ) : coeff I (EffectiveSet Y z) = coeff (Finsupp.mapDomain Subtype.val I) (Y.tayj z) :=
  coeff_fiberAtZero hj _ I

lemma expansion_sum {ι : Type*} (s : Finset ι) (z : ι → Y.KKj) : EffectiveSet Y (∑ i ∈ s, z i) = ∑ i ∈ s, EffectiveSet Y (z i) := by
  rw [EffectiveSet, map_sum, fiberAtZero_sum]; rfl

lemma expansion_mul (hT : TaylorData Y) (κ z : Y.KKj) (hκ : (κ : P) ∈ Y.Kj) : EffectiveSet Y (κ * z) = (κ : P) • EffectiveSet Y z := by
  ext I
  rw [coeff_expansion, map_mul, coeff_mul_of_support_subset (hT.only κ hκ), Y.tayj_c, MvPowerSeries.coeff_smul, coeff_expansion]

lemma norm_coeff_expansion_le (z : Y.KKj) (I : valuationVector n j →₀ ℕ) : ‖coeff I (EffectiveSet Y z)‖ ≤ ‖(z : P)‖ := by
  rw [coeff_expansion]; exact Y.tayj_le z _

lemma expansion_eta (hT : TaylorData Y) (h : Y.S.M) : EffectiveSet Y ⟨η h, hT.memK h⟩ = fiberAt hj 0 (Y.S.Φ h) := by
  rw [EffectiveSet, hT.hasTaylorExpansion h _ rfl]
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
