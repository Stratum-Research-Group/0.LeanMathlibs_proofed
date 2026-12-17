import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BasisRepresentation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

lemma reduction_sub_eq {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hf1 : IsIntegralElement f) (hg1 : IsIntegralElement g) :
    reducedSeries (f - g) = reducedSeries f - reducedSeries g := by
  ext I
  rw [MvPolynomial.coeff_sub, coeff_seriesReduction (isRestricted_sub hf hg), coeff_seriesReduction hf, coeff_seriesReduction hg, map_sub,
    reduction_sub (hf1 I) (hg1 I)]

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExtensionData k P η M m} [CompleteSpace P] {A : Subfield P} (hA : S.Smallness A)
include hA

lemma reduction_mul (ρ σ : S.Representation) (hρ : ‖ρ.coordinate‖ ≤ 1) (hσ : ‖σ.coordinate‖ ≤ 1) :
    reducedSeries (ρ.mul σ).basisElement = reducedSeries ρ.basisElement * reducedSeries σ.basisElement := by
  have := (ρ.mul σ).restrict
  rw [Representation.mul_e] at this ⊢
  exact seriesReduction_mul ρ.restrict σ.restrict (ρ.isIntegral hA hρ) (σ.isIntegral hA hσ) this

lemma reduction_sub (ρ σ : S.Representation) (hρ : ‖ρ.coordinate‖ ≤ 1) (hσ : ‖σ.coordinate‖ ≤ 1) :
    reducedSeries (ρ.sub σ).basisElement = reducedSeries ρ.basisElement - reducedSeries σ.basisElement := by
  rw [Representation.sub_e]
  exact reduction_sub_eq ρ.restrict σ.restrict (ρ.isIntegral hA hρ) (σ.isIntegral hA hσ)

lemma reduction_linear {d : ℕ} (x : Fin d → P) (hx : ∀ i, x i ∈ S.K') (hx1 : ∀ i, ‖x i‖ ≤ 1)
    (ρ : Fin d → S.Representation) (hρ : ∀ i, ‖(ρ i).coordinate‖ ≤ 1) :
    reducedSeries (Representation.linearMap x hx ρ).basisElement = ∑ i, MvPolynomial.C (residueElement (x i)) * reducedSeries (ρ i).basisElement := by
  rw [Representation.linear_e, seriesReduction_sum _ _ (fun i _ => isRestricted_smul _ (ρ i).restrict)
    (fun i _ => isIntegral_smul (hx1 i) ((ρ i).isIntegral hA (hρ i)))]
  exact Finset.sum_congr rfl fun i _ => seriesReduction_smul (hx1 i) (ρ i).restrict ((ρ i).isIntegral hA (hρ i))

def ExtensionStructure (S : ExtensionData k P η M m) : Set (MvPolynomial (Fin m) (residue P)) :=
  {q | ∃ ρ : S.Representation, ‖ρ.coordinate‖ ≤ 1 ∧ reducedSeries ρ.basisElement = q}

omit hA in
lemma one_mem_span : (1 : MvPolynomial (Fin m) (residue P)) ∈ ExtensionStructure S := by
  refine ⟨Representation.one S, by rw [Representation.one_y, norm_one], ?_⟩
  rw [Representation.one_e, show (1 : MvPowerSeries (Fin m) P) = C 1 from rfl, seriesReduction_C, reduction_one, map_one]

lemma mul_mem_span {a b : MvPolynomial (Fin m) (residue P)} (ha : a ∈ ExtensionStructure S) (hb : b ∈ ExtensionStructure S) : a * b ∈ ExtensionStructure S := by
  obtain ⟨ρ, hρ, rfl⟩ := ha
  obtain ⟨σ, hσ, rfl⟩ := hb
  refine ⟨ρ.mul σ, ?_, reduction_mul hA ρ σ hρ hσ⟩
  rw [Representation.mul_y, norm_mul]
  nlinarith [norm_nonneg ρ.coordinate, norm_nonneg σ.coordinate]

lemma span_mul {a b : MvPolynomial (Fin m) (residue P)} (ha : a ∈ Submodule.span (residue P) (ExtensionStructure S))
    (hb : b ∈ Submodule.span (residue P) (ExtensionStructure S)) : a * b ∈ Submodule.span (residue P) (ExtensionStructure S) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact mul_mem_span hA hx hy

theorem span_eq (q : MvPolynomial (Fin m) (residue P)) : q ∈ Submodule.span (residue P) (ExtensionStructure S) := by
  set B := (Submodule.span (residue P) (ExtensionStructure S)).toSubalgebra (Submodule.subset_span one_mem_span)
    fun a b ha hb => span_mul hA ha hb
  have hX : ∀ l, (MvPolynomial.X l : MvPolynomial (Fin m) (residue P)) ∈ B := by
    intro l
    obtain ⟨r, h, F, q, hq, hXl⟩ := S.frame_coord hA l
    show _ ∈ Submodule.span (residue P) (ExtensionStructure S)
    have hit : ∀ t, IsIntegralElement (S.etaleMap F.h' F.A t) := fun t =>
      (⟨F.D, F.A t, F.h', F.hA t⟩ : S.Representation).isIntegral hA (F.orth.1 t)
    have hred : (MvPolynomial.X l : MvPolynomial (Fin m) (residue P)) =
        ∑ t, MvPolynomial.C (residueElement (q t)) * reducedSeries (S.etaleMap F.h' F.A t) := by
      rw [← seriesReduction_X (P := P), hXl]
      rw [seriesReduction_sum _ _ (fun t _ => isRestricted_smul _ (S.isRestriction _ _ t)) (fun t _ => isIntegral_smul (hq t) (hit t))]
      exact Finset.sum_congr rfl fun t _ => seriesReduction_smul (hq t) (S.isRestriction _ _ t) (hit t)
    rw [hred]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨F.D, F.A t, F.h', F.hA t⟩, F.orth.1 t, rfl⟩)
  have : Algebra.adjoin (residue P) (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) (residue P))) ≤ B :=
    Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact hX l)
  rw [MvPolynomial.adjoin_range_X] at this
  exact this (Algebra.mem_top)

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
