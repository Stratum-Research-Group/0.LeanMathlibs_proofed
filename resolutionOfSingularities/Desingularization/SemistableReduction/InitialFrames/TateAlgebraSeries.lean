import Desingularization.SemistableReduction.OrthonormalFrames.KernelIdempotentRelation
import Desingularization.BoundedPowerSeries.BoundedSeriesSupNorm
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable (σ : Type) (F : Type u) [NormedField F] [IsUltrametricDist F]

def tateSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) where
  carrier := {f | Desingularization.NonarchimedeanAnalysis.IsRestricted (f : MvPowerSeries σ F)}
  mul_mem' {a b} ha hb := by simpa using isRestricted_mul ha hb
  one_mem' := by simpa using Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := σ) (1 : F)
  add_mem' ha hb := by simpa using isRestricted_add ha hb
  zero_mem' := by simpa using (isRestr_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ F))
  neg_mem' ha := by simpa using isRestricted_neg ha

abbrev TateAlgebra := ↥(tateSubring σ F)

variable {σ F}

lemma isClosed_tateSubring : IsClosed (tateSubring σ F : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  have hN' := hN N le_rfl
  rw [dist_eq_norm] at hN'
  apply ((hu N) (ε / 2) (half_pos hε)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  have h1 := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_le_norm (u N - f) I
  rw [show ((u N - f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) : MvPowerSeries σ F) = (u N : MvPowerSeries σ F) - f from rfl,
    map_sub] at h1
  have h2 := norm_sub_norm_le (coeff I (f : MvPowerSeries σ F)) (coeff I (u N : MvPowerSeries σ F))
  rw [norm_sub_rev] at h2
  linarith

instance instCompleteSpaceTateAlgebra [CompleteSpace F] : CompleteSpace (TateAlgebra σ F) :=
  (isClosed_tateSubring (σ := σ) (F := F)).completeSpace_coe

instance instIsUltrametricDistTateAlgebra : IsUltrametricDist (TateAlgebra σ F) := IsUltrametricDist.subtype _

abbrev toSeries (f : TateAlgebra σ F) : MvPowerSeries σ F := ((f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) : MvPowerSeries σ F)

lemma isRestr_toSeries (f : TateAlgebra σ F) : Desingularization.NonarchimedeanAnalysis.IsRestricted (toSeries f) := f.2

lemma norm_eq_supNorm_toSeries (f : TateAlgebra σ F) : ‖f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (toSeries f) := rfl

lemma norm_coeff_toSeries_le (f : TateAlgebra σ F) (I : σ →₀ ℕ) : ‖coeff I (toSeries f)‖ ≤ ‖f‖ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_le_norm f.1 I

def mkOfIsRestr (f : MvPowerSeries σ F) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : TateAlgebra σ F := ⟨⟨f, isBdd_of_isRestr hf⟩, hf⟩

@[simp] lemma toSeries_mkOfIsRestr (f : MvPowerSeries σ F) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : toSeries (mkOfIsRestr f hf) = f := rfl

lemma toSeries_injective : Function.Injective (toSeries (σ := σ) (F := F)) := fun a b h =>
  Subtype.ext (Subtype.ext h)

@[simp] lemma toSeries_add (a b : TateAlgebra σ F) : toSeries (a + b) = toSeries a + toSeries b := rfl
@[simp] lemma toSeries_mul (a b : TateAlgebra σ F) : toSeries (a * b) = toSeries a * toSeries b := rfl
@[simp] lemma toSeries_sub (a b : TateAlgebra σ F) : toSeries (a - b) = toSeries a - toSeries b := rfl
@[simp] lemma toSeries_neg (a : TateAlgebra σ F) : toSeries (-a) = -toSeries a := rfl
@[simp] lemma toSeries_zero : toSeries (0 : TateAlgebra σ F) = 0 := rfl
@[simp] lemma toSeries_one : toSeries (1 : TateAlgebra σ F) = 1 := rfl

noncomputable def toSeriesRingHom : TateAlgebra σ F →+* MvPowerSeries σ F :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F).val.toRingHom).comp (tateSubring σ F).subtype

@[simp] lemma toSeriesRingHom_apply (f : TateAlgebra σ F) : toSeriesRingHom f = toSeries f := rfl

lemma algebraMap_eq_C (c : F) : (algebraMap F (MvPowerSeries σ F)) c = C c := by
  rw [MvPowerSeries.algebraMap_apply]; simp

noncomputable def tateConst : F →+* TateAlgebra σ F :=
  RingHom.codRestrict (algebraMap F (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F)) (tateSubring σ F) fun c => by
    show Desingularization.NonarchimedeanAnalysis.IsRestricted (((algebraMap F (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F)) c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) : MvPowerSeries σ F)
    rw [Subalgebra.coe_algebraMap, algebraMap_eq_C]; exact Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := σ) c

@[simp] lemma toSeries_tateConst (c : F) : toSeries (tateConst (σ := σ) c) = C c := by
  simp [toSeries, tateConst, algebraMap_eq_C]

noncomputable def tateX (a : σ) : TateAlgebra σ F := mkOfIsRestr (X a) (by
  simpa using isRestricted_coe (MvPolynomial.X a : MvPolynomial σ F))

@[simp] lemma toSeries_tateX (a : σ) : toSeries (tateX (F := F) a) = X a := rfl

noncomputable def ofPolynomial : MvPolynomial σ F →+* TateAlgebra σ F := MvPolynomial.eval₂Hom tateConst tateX

lemma toSeries_ofPolynomial (Q : MvPolynomial σ F) : toSeries (ofPolynomial Q) = (Q : MvPowerSeries σ F) := by
  have : toSeriesRingHom.comp (ofPolynomial (σ := σ) (F := F)) = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ofPolynomial]
    · intro a; simp [ofPolynomial]
  exact congrArg (fun g => g Q) this

lemma norm_tateConst (c : F) : ‖tateConst (σ := σ) c‖ = ‖c‖ := by rw [norm_eq_supNorm_toSeries, toSeries_tateConst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
lemma norm_tateX (a : σ) : ‖tateX (F := F) a‖ = 1 := by rw [norm_eq_supNorm_toSeries, toSeries_tateX, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]
lemma norm_one_le : ‖(1 : TateAlgebra σ F)‖ ≤ 1 := by rw [norm_eq_supNorm_toSeries, toSeries_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]

lemma exists_ofPolynomial_near (f : TateAlgebra σ F) {ε : ℝ} (hε : 0 < ε) : ∃ Q : MvPolynomial σ F, ‖f - ofPolynomial Q‖ ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_norm_coeff_sub_le (isRestr_toSeries f) hε
  refine ⟨Q, ?_⟩
  rw [norm_eq_supNorm_toSeries]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => ?_
  rw [toSeries_sub, toSeries_ofPolynomial, map_sub]; exact hQ I

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F]
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def tateEval (φ : F →+* R) (w : σ → R) (f : TateAlgebra σ F) : R := evalSeries φ w (toSeries f)

variable {φ : F →+* R} {w : σ → R}

lemma tateEval_ofPolynomial (Q : MvPolynomial σ F) : tateEval φ w (ofPolynomial Q) = MvPolynomial.eval₂ φ w Q := by
  rw [tateEval, toSeries_ofPolynomial, evalSeries_coe]

variable [CompleteSpace R] (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
include hφ h1 hw

noncomputable def tateEvalRingHom : TateAlgebra σ F →+* R where
  toFun := tateEval φ w
  map_one' := by
    have := tateEval_ofPolynomial (φ := φ) (w := w) (1 : MvPolynomial σ F)
    rwa [map_one, MvPolynomial.eval₂_one] at this
  map_mul' a b := by simp only [tateEval, toSeries_mul]; exact evalSeries_mul hφ h1 hw (isRestr_toSeries a) (isRestr_toSeries b)
  map_zero' := by simp only [tateEval, toSeries_zero]; exact evalSeries_zero
  map_add' a b := by simp only [tateEval, toSeries_add]; exact evalSeries_add hφ h1 hw (isRestr_toSeries a) (isRestr_toSeries b)

@[simp] lemma tateEvalRingHom_apply (f : TateAlgebra σ F) : tateEvalRingHom hφ h1 hw f = tateEval φ w f := rfl

lemma norm_tateEval_le (f : TateAlgebra σ F) : ‖tateEval φ w f‖ ≤ ‖f‖ :=
  norm_evalSeries_le hφ h1 hw (norm_nonneg _) fun I => norm_coeff_toSeries_le f I

lemma continuous_tateEval : Continuous (tateEval (σ := σ) φ w) :=
  AddMonoidHomClass.continuous_of_bound (tateEvalRingHom hφ h1 hw) 1 fun f => by
    rw [one_mul]; exact norm_tateEval_le hφ h1 hw f

lemma hasSum_tateEval (f : TateAlgebra σ F) : HasSum (fun I => φ (coeff I (toSeries f)) * monomialValue w I) (tateEval φ w f) :=
  hasSum_evalSeries hφ h1 hw (isRestr_toSeries f)

omit [CompleteSpace R] in
lemma map_tateEval [CompleteSpace R] {R2 : Type u} [NormedCommRing R2] [IsUltrametricDist R2] (ψ : R →+* R2)
    (hψ : Continuous ψ) (f : TateAlgebra σ F) : ψ (tateEval φ w f) = tateEval (ψ.comp φ) (ψ ∘ w) f := by
  have := (hasSum_tateEval hφ h1 hw f).map ψ hψ
  rw [← this.tsum_eq]
  simp only [tateEval, evalSeries]
  congr 1; funext I
  simp only [RingHom.coe_comp, Function.comp_apply, map_mul, monomialValue, Finsupp.prod, map_prod, map_pow]

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma addMonoidHom_eq_of_eq_on_polynomial {R : Type u} [NormedCommRing R] (A B : TateAlgebra σ F →+ R) (hA : ∀ f, ‖A f‖ ≤ ‖f‖)
    (hB : ∀ f, ‖B f‖ ≤ ‖f‖) (h : ∀ Q, A (ofPolynomial Q) = B (ofPolynomial Q)) (f : TateAlgebra σ F) : A f = B f := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Q, hQ⟩ := exists_ofPolynomial_near f (half_pos hε)
  rw [dist_eq_norm]
  have e : A f - B f = A (f - ofPolynomial Q) - B (f - ofPolynomial Q) := by
    rw [map_sub, map_sub, h Q]; ring
  rw [e]
  calc ‖A (f - ofPolynomial Q) - B (f - ofPolynomial Q)‖ ≤ ‖A (f - ofPolynomial Q)‖ + ‖B (f - ofPolynomial Q)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((hA _).trans hQ) ((hB _).trans hQ)
    _ = ε := by ring

lemma tateEval_tateConst_tateX (f : TateAlgebra σ F) : tateEval tateConst tateX f = f := by
  have hφ : ∀ c : F, ‖tateConst (σ := σ) c‖ ≤ ‖c‖ := fun c => (norm_tateConst c).le
  have hw : ∀ a : σ, ‖tateX (F := F) a‖ ≤ 1 := fun a => (norm_tateX a).le
  have := addMonoidHom_eq_of_eq_on_polynomial (tateEvalRingHom hφ norm_one_le hw).toAddMonoidHom (AddMonoidHom.id _)
    (fun f => norm_tateEval_le hφ norm_one_le hw f) (fun _ => le_rfl) (fun Q => by
      show tateEval tateConst tateX (ofPolynomial Q) = ofPolynomial Q
      rw [tateEval_ofPolynomial]; rfl) f
  exact this

end
end Desingularization.SemistableReduction.AffinoidFrames.FrameExtension
