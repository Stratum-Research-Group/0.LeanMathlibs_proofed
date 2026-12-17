import Desingularization.LogResolution.OrthonormalFrames.UltrametricNormEstimates
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame (baseToAll_mul baseToAll_add baseToAll_sum baseToAll_one hasBoundedCoeffs_baseToAll supNorm_baseToAll coeff_mapDomain_castLE_baseToAll)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind}

noncomputable def boundedEvalExt (Y : DescentLevel p η t j hj κ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) : P := by
  classical exact if h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f then Y.ξ ⟨f, (Y.O_eq f).2 h⟩ else 0

variable (Y : DescentLevel p η t j hj κ)

lemma boundedEvalExt_coe (f : Y.O) : boundedEvalExt Y f = Y.ξ f := by
  classical
  rw [boundedEvalExt, dif_pos ((Y.O_eq f).1 f.2)]

lemma boundedEvalExt_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f + g) = boundedEvalExt Y f + boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_add]; rfl

lemma boundedEvalExt_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f - g) = boundedEvalExt Y f - boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg), dif_pos hf, dif_pos hg, ← RingHom.map_sub]; rfl

lemma boundedEvalExt_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : boundedEvalExt Y (f * g) = boundedEvalExt Y f * boundedEvalExt Y g := by
  classical
  rw [boundedEvalExt, boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hf hg), dif_pos hf, dif_pos hg, ← map_mul]; rfl

lemma boundedEvalExt_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : ℕ) : boundedEvalExt Y (f ^ m) = boundedEvalExt Y f ^ m := by
  classical
  rw [boundedEvalExt, boundedEvalExt, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf m), dif_pos hf, ← map_pow]; rfl

lemma boundedEvalExt_one : boundedEvalExt Y 1 = 1 := by
  classical
  rw [boundedEvalExt, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one, ← map_one Y.ξ]; rfl

lemma boundedEvalExt_zero : boundedEvalExt Y 0 = 0 := by
  classical
  rw [boundedEvalExt, dif_pos Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero, ← map_zero Y.ξ]; rfl

lemma norm_boundedEvalExt {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ‖boundedEvalExt Y f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  rw [boundedEvalExt, dif_pos hf, Y.ξ_iso]

lemma boundedEvalExt_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) (h : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) :
    boundedEvalExt Y (∑ i ∈ s, f i) = ∑ i ∈ s, boundedEvalExt Y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundedEvalExt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, boundedEvalExt_add Y (h a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => h i), ih]

lemma hasBoundedCoeffs_of_norm_coeff_le_one {σ : Type} {E : Type u} [NormedField E] {f : MvPowerSeries σ E}
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, h⟩

structure BaseQuotientData where
  d : ℕ
  bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀
  hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w₀ m) ∧ constantCoeff (Y.w₀ m) = 0
  hint : ∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)
  hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    f = ∑ i, subst Y.w₀ (c i) * bas i
  horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
    Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst Y.w₀ (c i') * bas i')
  e : ℕ
  c : ℝ
  hc : c < 1
  hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst Y.w₀ g) ≤ c
  hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = Desingularization.NonarchimedeanAnalysis.supNorm g

variable {Y} (D : BaseQuotientData Y)
include D

noncomputable def evalBaseSubst (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : P := boundedEvalExt Y (baseToAll hj (subst Y.w₀ g))

noncomputable def basisElem (i : Fin D.d) : P := boundedEvalExt Y (baseToAll hj (D.bas i))

lemma hasSubst_baseCoordChange : HasSubst Y.w₀ := hasSubst_of_constantCoeff_zero fun m => (D.hw m).2

lemma subst_baseCoordChange_mul (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f * g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f * subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_mul]

lemma subst_baseCoordChange_add (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : (subst Y.w₀ (f + g) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = subst Y.w₀ f + subst Y.w₀ g := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_add]

lemma subst_baseCoordChange_one : (subst Y.w₀ (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) = 1 := by
  rw [← coe_substAlgHom (hasSubst_baseCoordChange D), map_one]

lemma hasBoundedCoeffs_baseToAll_subst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj (subst Y.w₀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀)) :=
  hasBoundedCoeffs_baseToAll hj (D.hsub g hg).1

lemma evalBaseSubst_mem_coeffField {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst g ∈ Y.T.K' := by
  have h := Y.K'_O ⟨_, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll_subst D hg)⟩ g hg rfl
  rwa [← boundedEvalExt_coe] at h

lemma norm_evalBaseSubst {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : ‖evalBaseSubst g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  rw [evalBaseSubst, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll_subst D hg), supNorm_baseToAll hj (D.hsub g hg).1, (D.hsub g hg).2]

lemma evalBaseSubst_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst (f * g) = evalBaseSubst f * evalBaseSubst g := by
  rw [evalBaseSubst, evalBaseSubst, evalBaseSubst, subst_baseCoordChange_mul D, baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll_subst D hf) (hasBoundedCoeffs_baseToAll_subst D hg)]

lemma evalBaseSubst_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : evalBaseSubst (f + g) = evalBaseSubst f + evalBaseSubst g := by
  rw [evalBaseSubst, evalBaseSubst, evalBaseSubst, subst_baseCoordChange_add D, baseToAll_add, boundedEvalExt_add Y (hasBoundedCoeffs_baseToAll_subst D hf) (hasBoundedCoeffs_baseToAll_subst D hg)]

lemma evalBaseSubst_zero : evalBaseSubst (Y := Y) (hj := hj) 0 = 0 := by
  rw [evalBaseSubst, ← coe_substAlgHom (hasSubst_baseCoordChange D), map_zero, Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame.baseToAll_zero, boundedEvalExt_zero]

lemma evalBaseSubst_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : evalBaseSubst (-f) = -evalBaseSubst f := by
  have h := evalBaseSubst_add D (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg hf) hf
  rw [neg_add_cancel, evalBaseSubst_zero D] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma evalBaseSubst_one : evalBaseSubst (Y := Y) (hj := hj) 1 = 1 := by
  rw [evalBaseSubst, subst_baseCoordChange_one D, baseToAll_one, boundedEvalExt_one]

lemma norm_basisElem_le_one (i : Fin D.d) : ‖basisElem D i‖ ≤ 1 := by
  rw [basisElem, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))), supNorm_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (D.hint i)

lemma sum_evalBaseSubst_mul_basisElem (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) :
    ∑ i, evalBaseSubst (c i) * basisElem D i = boundedEvalExt Y (baseToAll hj (∑ i, subst Y.w₀ (c i) * D.bas i)) := by
  rw [baseToAll_sum, boundedEvalExt_sum Y _ _ fun i => hasBoundedCoeffs_baseToAll hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [baseToAll_mul, boundedEvalExt_mul Y (hasBoundedCoeffs_baseToAll_subst D (hc i)) (hasBoundedCoeffs_baseToAll hj (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i)))]; rfl

lemma boundedEvalExt_baseToAll_eq_sum {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
    boundedEvalExt Y (baseToAll hj f) = ∑ i, evalBaseSubst (c i) * basisElem D i := by
  obtain ⟨c, hc, rfl⟩ := D.hspan f hf
  exact ⟨c, hc, (sum_evalBaseSubst_mul_basisElem D c hc).symm⟩

lemma norm_evalBaseSubst_le_norm_sum_mul_basisElem (c : Fin D.d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hc : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) (i : Fin D.d) :
    ‖evalBaseSubst (c i)‖ ≤ ‖∑ i', evalBaseSubst (c i') * basisElem D i'‖ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', subst Y.w₀ (c i') * D.bas i') :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (D.hsub _ (hc i)).1 (hasBoundedCoeffs_of_norm_coeff_le_one (D.hint i))
  rw [sum_evalBaseSubst_mul_basisElem D c hc, norm_boundedEvalExt Y (hasBoundedCoeffs_baseToAll hj hb), supNorm_baseToAll hj hb, norm_evalBaseSubst D (hc i)]
  exact D.horth c hc i

end
end Desingularization.LogResolution.DeckTransformations.BasisSpanApproximation
