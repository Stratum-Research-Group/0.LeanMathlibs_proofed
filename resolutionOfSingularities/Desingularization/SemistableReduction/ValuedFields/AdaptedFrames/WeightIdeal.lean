import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionLinearIndependence
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExtensionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.Smallness A)
  {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)

noncomputable def term (lm : residue P) (ρ σ : S.Representation) : MvPolynomial (Fin m) (residue P) :=
  lm • (reducedSeries ρ.basisElement * (reducedSeries (σ.map hδ).basisElement - reducedSeries σ.basisElement))

def weightSubmodule : Set (MvPolynomial (Fin m) (residue P)) :=
  {q | ∃ (d : ℕ) (lm : Fin d → residue P) (ρ σ : Fin d → S.Representation), (∀ i, ‖(ρ i).coordinate‖ ≤ 1 ∧ ‖(σ i).coordinate‖ ≤ 1) ∧
    q = ∑ i, term hδ (lm i) (ρ i) (σ i)}

lemma zero_mem : (0 : MvPolynomial (Fin m) (residue P)) ∈ weightSubmodule hδ :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

lemma add_mem {a b : MvPolynomial (Fin m) (residue P)} (ha : a ∈ weightSubmodule hδ) (hb : b ∈ weightSubmodule hδ) :
    a + b ∈ weightSubmodule hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  obtain ⟨d', lm', ρ', σ', h1', rfl⟩ := hb
  refine ⟨d + d', Fin.append lm lm', Fin.append ρ ρ', Fin.append σ σ', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact h1 i
    · simp only [Fin.append_right]; exact h1' i
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]

lemma smul_mem (c : residue P) {a : MvPolynomial (Fin m) (residue P)} (ha : a ∈ weightSubmodule hδ) : c • a ∈ weightSubmodule hδ := by
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, fun i => c * lm i, ρ, σ, h1, ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [term, smul_smul]

include hA in
lemma mul_mem_of_mem_span {E a : MvPolynomial (Fin m) (residue P)} (hE : E ∈ ExtensionStructure S) (ha : a ∈ weightSubmodule hδ) :
    E * a ∈ weightSubmodule hδ := by
  obtain ⟨ρ₀, hρ₀, rfl⟩ := hE
  obtain ⟨d, lm, ρ, σ, h1, rfl⟩ := ha
  refine ⟨d, lm, fun i => ρ₀.mul (ρ i), σ, fun i => ⟨?_, (h1 i).2⟩, ?_⟩
  · rw [Representation.mul_y, norm_mul]; nlinarith [norm_nonneg ρ₀.coordinate, norm_nonneg (ρ i).coordinate, (h1 i).1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [term]
    rw [reduction_mul hA ρ₀ (ρ i) hρ₀ (h1 i).1, mul_smul_comm, mul_assoc]

include hA in
lemma mul_mem (B : MvPolynomial (Fin m) (residue P)) {a : MvPolynomial (Fin m) (residue P)} (ha : a ∈ weightSubmodule hδ) :
    B * a ∈ weightSubmodule hδ := by
  have hB := span_eq hA B
  induction hB using Submodule.span_induction with
  | mem E hE => exact mul_mem_of_mem_span hA hδ hE ha
  | zero => rw [zero_mul]; exact zero_mem hδ
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hδ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact smul_mem hδ c hx

noncomputable def weightIdeal : Ideal (MvPolynomial (Fin m) (residue P)) where
  carrier := weightSubmodule hδ
  zero_mem' := zero_mem hδ
  add_mem' := add_mem hδ
  smul_mem' := fun B _ ha => mul_mem hA hδ B ha

include hA in
theorem one_mem
    (hnf : ∀ u : Fin m → residue P, ∃ σ : S.Representation, ‖σ.coordinate‖ ≤ 1 ∧
      MvPolynomial.eval u (reducedSeries (σ.map hδ).basisElement) ≠ MvPolynomial.eval u (reducedSeries σ.basisElement)) :
    (1 : MvPolynomial (Fin m) (residue P)) ∈ weightSubmodule hδ := by
  haveI : IsAlgClosed P := S.ac
  haveI : IsAlgClosed (residue P) := isAlgClosed_residueField
  set T : Set (MvPolynomial (Fin m) (residue P)) :=
    {t | ∃ σ : S.Representation, ‖σ.coordinate‖ ≤ 1 ∧ t = reducedSeries (σ.map hδ).basisElement - reducedSeries σ.basisElement}
  have hTW : Ideal.span T ≤ weightIdeal hA hδ := by
    rw [Ideal.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨1, fun _ => 1, fun _ => Representation.one S, fun _ => σ, fun _ => ⟨by rw [Representation.one_y, norm_one], hσ⟩, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [term, Representation.one_e, one_smul]
    rw [show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, seriesReduction_C, reduction_one, map_one, one_mul]
  have hz : MvPolynomial.zeroLocus (residue P) (Ideal.span T) = ∅ := by
    ext u
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨σ, hσ, hne⟩ := hnf u
    refine ⟨_, Ideal.subset_span ⟨σ, hσ, rfl⟩, ?_⟩
    change MvPolynomial.eval u (reducedSeries (σ.map hδ).basisElement - reducedSeries σ.basisElement) ≠ 0
    rw [map_sub]
    exact sub_ne_zero.2 hne
  have h1 : (1 : MvPolynomial (Fin m) (residue P)) ∈ (Ideal.span T).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := residue P), hz,
      MvPolynomial.vanishingIdeal_empty]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  exact hTW hn

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
