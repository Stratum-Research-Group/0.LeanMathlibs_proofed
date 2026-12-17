import Desingularization.SemistableReduction.LevelSubgroups.IndependentReductions
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : RestrictedExpansionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.IsSmallSubfield A)
  {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)

noncomputable def differenceTerm (lm : Desingularization.NonarchimedeanAnalysis.NormResidueField P) (ρ σ : S.CoeffFieldCombination) : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  lm • (reduction ρ.expansion * (reduction (σ.mapCoeffs hδ).expansion - reduction σ.expansion))

def differenceSums : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
  {q | ∃ (d : ℕ) (lm : Fin d → Desingularization.NonarchimedeanAnalysis.NormResidueField P) (ρ σ : Fin d → S.CoeffFieldCombination), (∀ i, ‖(ρ i).value‖ ≤ 1 ∧ ‖(σ i).value‖ ≤ 1) ∧
    q = ∑ i, differenceTerm hδ (lm i) (ρ i) (σ i)}

lemma zero_mem_differenceSums : (0 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ differenceSums hδ :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

lemma add_mem_differenceSums {a b : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ differenceSums hδ) (hb : b ∈ differenceSums hδ) :
    a + b ∈ differenceSums hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  obtain ⟨d', lm', ρ', σ', h1', rfl⟩ := hb
  refine ⟨d + d', Fin.append lm lm', Fin.append ρ ρ', Fin.append σ σ', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact h1 i
    · simp only [Fin.append_right]; exact h1' i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

lemma smul_mem_differenceSums (c : Desingularization.NonarchimedeanAnalysis.NormResidueField P) {a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ differenceSums hδ) : c • a ∈ differenceSums hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, fun i => c * lm i, ρ, σ, h1, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [differenceTerm, smul_smul]

include hA in
lemma mul_mem_differenceSums_of_mem_unitBallReductions {E a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (hE : E ∈ unitBallReductions S) (ha : a ∈ differenceSums hδ) :
    E * a ∈ differenceSums hδ := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := hE
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, lm, fun i => ρ₀.mul (ρ i), σ, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · rw [CoeffFieldCombination.mul_value, norm_mul]; nlinarith [norm_nonneg ρ₀.value, norm_nonneg (ρ i).value, (h1 i).1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [differenceTerm]
    rw [reduction_mul_expansion hA ρ₀ (ρ i) hρ₀ (h1 i).1, mul_smul_comm, mul_assoc]

include hA in
lemma mul_mem_differenceSums (B : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) {a : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)} (ha : a ∈ differenceSums hδ) :
    B * a ∈ differenceSums hδ := by
  have hB := mem_span_unitBallReductions hA B
  induction hB using Submodule.span_induction with
  | mem E hE => exact mul_mem_differenceSums_of_mem_unitBallReductions hA hδ hE ha
  | zero => rw [zero_mul]; exact zero_mem_differenceSums hδ
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem_differenceSums hδ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact smul_mem_differenceSums hδ c hx

noncomputable def differenceIdeal : Ideal (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) where
  carrier := differenceSums hδ
  zero_mem' := zero_mem_differenceSums hδ
  add_mem' := add_mem_differenceSums hδ
  smul_mem' := fun B _ ha => mul_mem_differenceSums hA hδ B ha

include hA in
theorem one_mem_differenceSums
    (hnf : ∀ u : Fin m → Desingularization.NonarchimedeanAnalysis.NormResidueField P, ∃ σ : S.CoeffFieldCombination, ‖σ.value‖ ≤ 1 ∧
      MvPolynomial.eval u (reduction (σ.mapCoeffs hδ).expansion) ≠ MvPolynomial.eval u (reduction σ.expansion)) :
    (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ differenceSums hδ := by
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := isAlgClosed_residueField
  set T : Set (MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :=
    {t | ∃ σ : S.CoeffFieldCombination, ‖σ.value‖ ≤ 1 ∧ t = reduction (σ.mapCoeffs hδ).expansion - reduction σ.expansion}
  have hTW : Ideal.span T ≤ differenceIdeal hA hδ := by
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨1, fun _ => 1, fun _ => CoeffFieldCombination.one S, fun _ => σ, fun _ => ⟨by rw [CoeffFieldCombination.one_value, norm_one], hσ⟩, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [differenceTerm, CoeffFieldCombination.one_expansion, one_smul]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, reduction_C, residue_one, map_one, one_mul]
  have hz : MvPolynomial.zeroLocus (Desingularization.NonarchimedeanAnalysis.NormResidueField P) (Ideal.span T) = ∅ := by
    ext u
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨σ, hσ, hne⟩ := hnf u
    refine ⟨_, Ideal.subset_span ⟨σ, hσ, rfl⟩, ?_⟩
    change MvPolynomial.eval u (reduction (σ.mapCoeffs hδ).expansion - reduction σ.expansion) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.2 hne
  have h1 : (1 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ∈ (Ideal.span T).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Desingularization.NonarchimedeanAnalysis.NormResidueField P), hz,
      MvPolynomial.vanishingIdeal_empty]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  exact hTW hn

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
