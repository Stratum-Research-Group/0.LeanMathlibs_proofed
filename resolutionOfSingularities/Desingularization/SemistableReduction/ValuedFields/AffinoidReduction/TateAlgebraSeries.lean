import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IdempotentRelation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedPowerSeries
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable (σ : Type) (F : Type u) [NormedField F] [IsUltrametricDist F]

def tateAlgebra : Subring (bounded σ F) where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f : MvPowerSeries σ F)}
  mul_mem' {a b} ha hb := by simpa using isRestricted_mul ha hb
  one_mem' := by simpa using Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C (σ := σ) (1 : F)
  add_mem' ha hb := by simpa using isRestricted_add ha hb
  zero_mem' := by simpa using (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries σ F))
  neg_mem' ha := by simpa using isRestricted_neg ha

abbrev TateCarrier := ↥(_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.tateAlgebra σ F)

variable {σ F}

lemma isClosed_restrictedSeries : IsClosed (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.tateAlgebra σ F : Set (bounded σ F)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hN' := hN N le_rfl
  rw [dist_eq_norm] at hN'
  apply ((hu N) (ε / 2) (half_pos hε)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 := coeff_le_boundedNorm (u N - f) I
  rw [show ((u N - f : bounded σ F) : MvPowerSeries σ F) = (u N : MvPowerSeries σ F) - f from rfl,
    _root_.map_sub] at h1
  have h2 := norm_sub_norm_le (coeff I (f : MvPowerSeries σ F)) (coeff I (u N : MvPowerSeries σ F))
  rw [norm_sub_rev] at h2
  linarith

instance instCompleteSpaceTateCarrier [CompleteSpace F] : CompleteSpace (TateCarrier σ F) :=
  (isClosed_restrictedSeries (σ := σ) (F := F)).completeSpace_coe

instance instIsUltrametricDistTateCarrier : IsUltrametricDist (TateCarrier σ F) := IsUltrametricDist.subtype _

abbrev series (f : TateCarrier σ F) : MvPowerSeries σ F := ((f : bounded σ F) : MvPowerSeries σ F)

lemma isRestricted_series (f : TateCarrier σ F) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (series f) := f.2

lemma norm_restrictedSeries (f : TateCarrier σ F) : ‖f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (series f) := rfl

lemma coeff_le_norm (f : TateCarrier σ F) (I : σ →₀ ℕ) : ‖coeff I (series f)‖ ≤ ‖f‖ := coeff_le_boundedNorm f.1 I

def mkExtension (f : MvPowerSeries σ F) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : TateCarrier σ F := ⟨⟨f, isBounded_of_isRestricted hf⟩, hf⟩

@[simp] lemma series_mk (f : MvPowerSeries σ F) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : series (mkExtension f hf) = f := rfl

lemma series_injective : Function.Injective (series (σ := σ) (F := F)) := fun a b h =>
  Subtype.ext (Subtype.ext h)

@[simp] lemma series_add (a b : TateCarrier σ F) : series (a + b) = series a + series b := rfl
@[simp] lemma series_mul (a b : TateCarrier σ F) : series (a * b) = series a * series b := rfl
@[simp] lemma series_sub (a b : TateCarrier σ F) : series (a - b) = series a - series b := rfl
@[simp] lemma series_neg (a : TateCarrier σ F) : series (-a) = -series a := rfl
@[simp] lemma series_zero : series (0 : TateCarrier σ F) = 0 := rfl
@[simp] lemma series_one : series (1 : TateCarrier σ F) = 1 := rfl

noncomputable def seriesHom : TateCarrier σ F →+* MvPowerSeries σ F :=
  ((bounded σ F).val.toRingHom).comp (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.tateAlgebra σ F).subtype

@[simp] lemma seriesHom_apply (f : TateCarrier σ F) : seriesHom f = series f := rfl

lemma algebraMap_C (c : F) : (algebraMap F (MvPowerSeries σ F)) c = C c := by
  rw [MvPowerSeries.algebraMap_apply]; simp

noncomputable def tateCoeff : F →+* TateCarrier σ F :=
  RingHom.codRestrict (algebraMap F (bounded σ F)) (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.tateAlgebra σ F) fun c => by
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (((algebraMap F (bounded σ F)) c : bounded σ F) : MvPowerSeries σ F)
    rw [Subalgebra.coe_algebraMap, algebraMap_C]; exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C (σ := σ) c

@[simp] lemma series_C (c : F) : series (tateCoeff (σ := σ) c) = C c := by
  simp [series, tateCoeff, algebraMap_C]

noncomputable def tateVariable (a : σ) : TateCarrier σ F := mkExtension (X a) (by
  simpa using isRestricted_coe (MvPolynomial.X a : MvPolynomial σ F))

@[simp] lemma series_X (a : σ) : series (tateVariable (F := F) a) = X a := rfl

noncomputable def tatePolynomial : MvPolynomial σ F →+* TateCarrier σ F := MvPolynomial.eval₂Hom tateCoeff tateVariable

lemma series_polynomial (Q : MvPolynomial σ F) : series (tatePolynomial Q) = (Q : MvPowerSeries σ F) := by
  have : seriesHom.comp (tatePolynomial (σ := σ) (F := F)) = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [tatePolynomial]
    · intro a; simp [tatePolynomial]
  exact congrArg (fun g => g Q) this

lemma norm_C (c : F) : ‖tateCoeff (σ := σ) c‖ = ‖c‖ := by rw [norm_restrictedSeries, series_C, supNorm_C]
lemma norm_X (a : σ) : ‖tateVariable (F := F) a‖ = 1 := by rw [norm_restrictedSeries, series_X, supNorm_X]
lemma norm_one_restrictedSeries : ‖(1 : TateCarrier σ F)‖ ≤ 1 := by rw [norm_restrictedSeries, series_one, supNorm_one]

lemma exists_polynomial_near (f : TateCarrier σ F) {ε : ℝ} (hε : 0 < ε) : ∃ Q : MvPolynomial σ F, ‖f - tatePolynomial Q‖ ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_truncation (isRestricted_series f) hε
  refine ⟨Q, ?_⟩
  rw [norm_restrictedSeries]
  refine supNorm_le hε.le fun I => ?_
  rw [series_sub, series_polynomial, _root_.map_sub]; exact hQ I

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F]
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def tateEval (φ : F →+* R) (w : σ → R) (f : TateCarrier σ F) : R := evalRing φ w (series f)

variable {φ : F →+* R} {w : σ → R}

lemma eval_polynomial (Q : MvPolynomial σ F) : tateEval φ w (tatePolynomial Q) = MvPolynomial.eval₂ φ w Q := by
  rw [tateEval, series_polynomial, evalRestricted_coe]

variable [CompleteSpace R] (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
include hφ h1 hw

noncomputable def tateEvalHom : TateCarrier σ F →+* R where
  toFun := tateEval φ w
  map_one' := by
    have := eval_polynomial (φ := φ) (w := w) (1 : MvPolynomial σ F)
    rwa [map_one, MvPolynomial.eval₂_one] at this
  map_mul' a b := by simp only [tateEval, series_mul]; exact evalRestricted_mul hφ h1 hw (isRestricted_series a) (isRestricted_series b)
  map_zero' := by simp only [tateEval, series_zero]; exact evalRestricted_zero
  map_add' a b := by simp only [tateEval, series_add]; exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.eval_add hφ h1 hw (isRestricted_series a) (isRestricted_series b)

@[simp] lemma evalHom_apply (f : TateCarrier σ F) : tateEvalHom hφ h1 hw f = tateEval φ w f := rfl

lemma norm_eval_le (f : TateCarrier σ F) : ‖tateEval φ w f‖ ≤ ‖f‖ :=
  norm_evalRestricted_le hφ h1 hw (norm_nonneg _) fun I => coeff_le_norm f I

lemma continuous_eval : Continuous (tateEval (σ := σ) φ w) :=
  AddMonoidHomClass.continuous_of_bound (tateEvalHom hφ h1 hw) 1 fun f => by
    rw [one_mul]; exact _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.norm_eval_le hφ h1 hw f

lemma hasSum_eval (f : TateCarrier σ F) : HasSum (fun I => φ (coeff I (series f)) * monomialRing w I) (tateEval φ w f) :=
  hasSum_evalRestricted hφ h1 hw (isRestricted_series f)

omit [CompleteSpace R] in
lemma map_eval [CompleteSpace R] {R2 : Type u} [NormedCommRing R2] [IsUltrametricDist R2] (ψ : R →+* R2)
    (hψ : Continuous ψ) (f : TateCarrier σ F) : ψ (tateEval φ w f) = tateEval (ψ.comp φ) (ψ ∘ w) f := by
  have := (hasSum_eval hφ h1 hw f).map ψ hψ
  rw [← this.tsum_eq]
  simp only [tateEval, evalRing]
  congr 1; funext I
  simp only [RingHom.coe_comp, Function.comp_apply, _root_.map_mul, monomialRing, Finsupp.prod, map_prod, map_pow]

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma eq_of_polynomial {R : Type u} [NormedCommRing R] (A B : TateCarrier σ F →+ R) (hA : ∀ f, ‖A f‖ ≤ ‖f‖)
    (hB : ∀ f, ‖B f‖ ≤ ‖f‖) (h : ∀ Q, A (tatePolynomial Q) = B (tatePolynomial Q)) (f : TateCarrier σ F) : A f = B f := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Q, hQ⟩ := exists_polynomial_near f (half_pos hε)
  rw [dist_eq_norm]
  have e : A f - B f = A (f - tatePolynomial Q) - B (f - tatePolynomial Q) := by
    rw [_root_.map_sub, _root_.map_sub, h Q]; ring
  rw [e]
  calc ‖A (f - tatePolynomial Q) - B (f - tatePolynomial Q)‖ ≤ ‖A (f - tatePolynomial Q)‖ + ‖B (f - tatePolynomial Q)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((hA _).trans hQ) ((hB _).trans hQ)
    _ = ε := by ring

lemma eval_id (f : TateCarrier σ F) : tateEval tateCoeff tateVariable f = f := by
  have hφ : ∀ c : F, ‖tateCoeff (σ := σ) c‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have hw : ∀ a : σ, ‖tateVariable (F := F) a‖ ≤ 1 := fun a => (norm_X a).le
  have := eq_of_polynomial (tateEvalHom hφ norm_one_restrictedSeries hw).toAddMonoidHom (AddMonoidHom.id _)
    (fun f => _root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals.norm_eval_le hφ norm_one_restrictedSeries hw f) (fun f => le_rfl) (fun Q => by
      show tateEval tateCoeff tateVariable (tatePolynomial Q) = tatePolynomial Q
      rw [eval_polynomial]; rfl) f
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RelationIdeals
