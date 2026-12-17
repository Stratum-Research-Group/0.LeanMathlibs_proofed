import Desingularization.WeakFactorization.Cobordism.DegreeCharts.DegreeLocusInSpectrum
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.CentersAndAdjoinedElements
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem spec_subset_degreeLocus (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d) (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) :
    _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.WeakFactorization.BirationalCobordism.chartAlgebra F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))) ⊆
      _root_.Desingularization.WeakFactorization.BirationalCobordism.basicOpen F.embedding F.gradingElement Y (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.WeakFactorization.BirationalCobordism.productWithProjectiveLine F.embedding F.gradingElement Y) (_root_.Desingularization.WeakFactorization.BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) V d
        (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) := by
  intro R' hR'
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨hloc, hCR', -⟩ := hB.spec_iff.1 hR'
  have hA0R' : degreeChart F.embedding F.gradingElement V (BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d
      (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≤ R' := le_trans (le_normalize _) hCR'
  have hVR' : V.map F.embedding ≤ R' := le_trans (map_le_degreeChart _ _ _ _ _ _ _) hA0R'
  obtain ⟨R, hR, oR⟩ := CobordismExistence.ProductWithProjectiveLine.exists_center_over F.embedding hloc hVR'
  have hRY : R ∈ Y := hVY hR
  have hRmapR' : R.map F.embedding ≤ R' := oR.1
  have hVR : V ≤ R := (hB.spec_iff.1 hR).2.1
  have hgE : ∀ l, g l ∈ BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l) R := fun l => (hg l).2 R hR
  have hz0 : F.gradingElement ≠ 0 := CobordismExistence.ProductWithProjectiveLine.parameter_ne_zero F
  have hq : ∀ l, F.embedding (g l) * F.gradingElement ^ a l ≠ 0 := fun l =>
    mul_ne_zero ((map_ne_zero F.embedding).2 (hg0 l)) (pow_ne_zero _ hz0)
  refine ⟨?_, ⟨R, hR, oR⟩, pow_ideal_eq_spanIn_singleton H hV hVY hd a ha g hg hg0 hloc hA0R' hR oR⟩
  
  obtain ⟨w, hw, hwR'⟩ : ∃ w : L, (w = F.gradingElement ∨ w = F.gradingElement⁻¹) ∧ w ∈ R' := by
    rcases parameter_or_inv_mem_degreeChart H hVY hd a ha g hg hg0 with h1 | h1
    · exact ⟨_, Or.inl rfl, hA0R' h1⟩
    · exact ⟨_, Or.inr rfl, hA0R' h1⟩
  have hT2R' : Algebra.adjoin k ((R.map F.embedding : Set L) ∪ {w}) ≤ R' :=
    Algebra.adjoin_le (Set.union_subset (fun x hx => hRmapR' hx) (Set.singleton_subset_iff.2 hwR'))
  obtain ⟨R₂, ⟨hR₂T2, hdom⟩, -⟩ := hB.centre hloc hT2R'
  obtain ⟨hloc₂, hT2R₂, -⟩ := hB.spec_iff.1 hR₂T2
  have hR₂R' : R₂ ≤ R' := hdom.1
  have hwR₂ : w ∈ R₂ := hT2R₂ (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton w)))
  have hRmapR₂ : R.map F.embedding ≤ R₂ := fun x hx => hT2R₂ (Algebra.subset_adjoin (Set.mem_union_left _ hx))
  have oR₂ : BirationalCobordism.LiesOver F.embedding R₂ R :=
    ⟨hRmapR₂, fun x hx => ⟨hRmapR₂ hx.1, fun hu => (oR.2 hx).2 ⟨hR₂R' hu.1, hu.2.1, hR₂R' hu.2.2⟩⟩⟩
  have uniq2 : ∀ R₀ ∈ Y, BirationalCobordism.LiesOver F.embedding R₂ R₀ → R₀ = R := fun R₀ hR₀ o₀ =>
    CobordismExistence.ProductWithProjectiveLine.eq_of_over_of_over F.embedding H.is_variety hloc₂ hR₀ hRY o₀ oR₂
  have hwz : F.gradingElement ∈ R₂ ∨ F.gradingElement⁻¹ ∈ R₂ := by
    rcases hw with rfl | rfl
    · exact Or.inl hwR₂
    · exact Or.inr hwR₂
  have hP2 : R₂ ∈ BirationalCobordism.productWithProjectiveLine F.embedding F.gradingElement Y := by
    refine ⟨R, hRY, ?_, oR₂⟩
    rcases hw with rfl | rfl
    · exact Or.inl hR₂T2
    · exact Or.inr hR₂T2
  obtain ⟨σ, hσ, hgen, hrat⟩ := exists_twisting_factor H hV hVY hd a ha g hg hg0 hR oR₂ uniq2 hwz
  have hj0 : F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ ≠ 0 := mul_ne_zero (hq _) hσ
  have hjG := hgen (a ⟨0, hd⟩) (ha _) (g ⟨0, hd⟩) (hgE _)
  
  have hXR' : Algebra.adjoin k ((R₂ : Set L) ∪ (fun f => f / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩ * σ)) ''
      BirationalCobordism.gradedIdeal F.embedding F.gradingElement Y J0 Jinf R₂) ≤ R' := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hR₂R' hx) ?_)
    rintro _ ⟨f, hf, rfl⟩
    exact hrat R' hR₂R' hA0R' f hf
  have hCnormal : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal
      (BirationalCobordism.chartAlgebra F.embedding F.gradingElement V (BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d
        (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))) := fun x hx =>
    Desingularization.SemistableReduction.SchemeModels.Normalization.mem_normalize_of_isIntegral _ x hx
  have hR'normal := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec hCnormal hR'
  have hNR' := normalize_le hXR' hR'normal
  obtain ⟨W, ⟨hWN, hdomW⟩, -⟩ := hB.centre hloc hNR'
  have hWR' : W ≤ R' := hdomW.1
  obtain ⟨-, hNW, -⟩ := hB.spec_iff.1 hWN
  have hWnormal := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormal_of_mem_spec
    (fun x hx => Desingularization.SemistableReduction.SchemeModels.Normalization.mem_normalize_of_isIntegral _ x hx) hWN
  have hXW := le_trans (le_normalize _) hNW
  have hR₂W : R₂ ≤ W := fun x hx => hXW (Algebra.subset_adjoin (Set.mem_union_left _ hx))
  have hRmapW : R.map F.embedding ≤ W := le_trans hRmapR₂ hR₂W
  have hratW : ∀ c ≤ a₀ + b₀ + 1, ∀ x ∈ BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c R,
      F.embedding x * F.gradingElement ^ c / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩) ∈ W := by
    intro c hc x hx
    have hmem := hXW (Algebra.subset_adjoin (Set.mem_union_right _ ⟨_, hgen c hc x hx, rfl⟩))
    beta_reduce at hmem
    rwa [mul_div_mul_right _ _ hσ] at hmem
  have hu : ∀ l, Desingularization.LogRegularModels.IsUnitIn W
      (F.embedding (g l) * F.gradingElement ^ a l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩)) := by
    intro l
    have hmem := hratW (a l) (ha l) (g l) (hgE l)
    have hinv : (F.embedding (g l) * F.gradingElement ^ a l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩))⁻¹ ∈ R' := by
      rw [inv_div]
      exact ratio_mem_of_degreeChart_le H hV hVY a ha g hg hg0 l hR hA0R' hRmapR' (ha _) (hgE _)
    by_contra hn
    exact (hdomW.2 ⟨hmem, hn⟩).2 ⟨hWR' hmem, div_ne_zero (hq l) (hq _), hinv⟩
  have hA0W : degreeChart F.embedding F.gradingElement V (BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d
      (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) ≤ W := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hRmapW (Subalgebra.map_mono hVR hx)) ?_)
    rintro _ ⟨f, ⟨e, -, gg, hgg, rfl⟩, rfl⟩
    have hspan := CobordismExistence.ProductWithProjectiveLine.map_mem_spanIn_image F.embedding hRmapW (hgg.2 R hR)
    beta_reduce
    rw [← div_div_eq_mul_div]
    refine div_mem_of_mem_spanIn le_rfl ?_ hspan
    rintro _ ⟨t, ⟨a', ha', hsum, g', hg', rfl⟩, rfl⟩
    have key : ∀ l, F.embedding (g' l) * F.gradingElement ^ a' l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩) *
        (F.embedding (g l) * F.gradingElement ^ a l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩))⁻¹ =
        F.embedding (g' l) * F.gradingElement ^ a' l / (F.embedding (g l) * F.gradingElement ^ a l) := by
      intro l
      rw [inv_div, div_mul_div_comm, mul_comm (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩), mul_div_mul_right _ _ (hq _)]
    have hprod : F.embedding (∏ l, g' l) / ((∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) / F.gradingElement ^ e) =
        ∏ l, (F.embedding (g' l) * F.gradingElement ^ a' l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩) *
          (F.embedding (g l) * F.gradingElement ^ a l / (F.embedding (g ⟨0, hd⟩) * F.gradingElement ^ a ⟨0, hd⟩))⁻¹) := by
      have hnum : ∏ l, (F.embedding (g' l) * F.gradingElement ^ a' l) = F.embedding (∏ l, g' l) * F.gradingElement ^ e := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum, map_prod]
      rw [Finset.prod_congr rfl (fun l _ => key l), Finset.prod_div_distrib, hnum, div_div_eq_mul_div]
    rw [hprod]
    exact Subalgebra.prod_mem _ fun l _ => Subalgebra.mul_mem _ (hratW _ (ha' l) _ (hg' l)) (hu l).2.2
  have hCW := normalize_le hA0W hWnormal
  have hR'N := hB.trans hWN (hB.mid hR' hCW hWR')
  exact ⟨R₂, hP2, _, hjG, hj0, _, rfl, hR'N, hdom⟩

end Desingularization.WeakFactorization.Cobordism.DegreeCharts
