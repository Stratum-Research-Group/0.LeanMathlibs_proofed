import Desingularization.LogResolution.PurelyInseparableApproximation.KernelSquarePolynomialRelations
import Desingularization.BoundedPowerSeries.BoundedSeriesSupNorm
open MvPowerSeries Filter Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan Desingularization.PolydiscAutomorphisms.SubstitutionInverse Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable (σ : Type) (F : Type u) [NormedField F] [IsUltrametricDist F]

def tateSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) where
  carrier := {f | Desingularization.NonarchimedeanAnalysis.IsRestricted (f : MvPowerSeries σ F)}
  mul_mem' {a b} ha hb := by simpa using isRestricted_mul ha hb
  one_mem' := by simpa using Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) (1 : F)
  add_mem' ha hb := by simpa using isRestricted_add ha hb
  zero_mem' := by simpa using (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ F))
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

lemma isRestricted_toSeries (f : TateAlgebra σ F) : Desingularization.NonarchimedeanAnalysis.IsRestricted (toSeries f) := f.2

lemma norm_eq_supNorm (f : TateAlgebra σ F) : ‖f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (toSeries f) := rfl

lemma norm_coeff_toSeries_le (f : TateAlgebra σ F) (I : σ →₀ ℕ) : ‖coeff I (toSeries f)‖ ≤ ‖f‖ := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_le_norm f.1 I

def mk (f : MvPowerSeries σ F) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : TateAlgebra σ F := ⟨⟨f, hasBoundedCoeffs_of_isRestricted hf⟩, hf⟩

@[simp] lemma toSeries_mk (f : MvPowerSeries σ F) (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : toSeries (mk f hf) = f := rfl

lemma toSeries_injective : Function.Injective (toSeries (σ := σ) (F := F)) := fun a b h =>
  Subtype.ext (Subtype.ext h)

@[simp] lemma toSeries_add (a b : TateAlgebra σ F) : toSeries (a + b) = toSeries a + toSeries b := rfl
@[simp] lemma toSeries_mul (a b : TateAlgebra σ F) : toSeries (a * b) = toSeries a * toSeries b := rfl
@[simp] lemma toSeries_sub (a b : TateAlgebra σ F) : toSeries (a - b) = toSeries a - toSeries b := rfl
@[simp] lemma toSeries_neg (a : TateAlgebra σ F) : toSeries (-a) = -toSeries a := rfl
@[simp] lemma toSeries_zero : toSeries (0 : TateAlgebra σ F) = 0 := rfl
@[simp] lemma toSeries_one : toSeries (1 : TateAlgebra σ F) = 1 := rfl

noncomputable def toSeriesHom : TateAlgebra σ F →+* MvPowerSeries σ F :=
  ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F).val.toRingHom).comp (tateSubring σ F).subtype

@[simp] lemma toSeriesHom_apply (f : TateAlgebra σ F) : toSeriesHom f = toSeries f := rfl

lemma algebraMap_eq_C (c : F) : (algebraMap F (MvPowerSeries σ F)) c = C c := by
  rw [MvPowerSeries.algebraMap_apply]; simp

noncomputable def C : F →+* TateAlgebra σ F :=
  RingHom.codRestrict (algebraMap F (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F)) (tateSubring σ F) fun c => by
    show Desingularization.NonarchimedeanAnalysis.IsRestricted (((algebraMap F (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F)) c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ F) : MvPowerSeries σ F)
    rw [Subalgebra.coe_algebraMap, algebraMap_eq_C]; exact Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C (σ := σ) c

@[simp] lemma toSeries_C (c : F) : toSeries (C (σ := σ) c) = MvPowerSeries.C c := by
  simp [toSeries, C, algebraMap_eq_C]

noncomputable def tateAlgebraX (a : σ) : TateAlgebra σ F := mk (X a) (by
  simpa using isRestricted_coe (MvPolynomial.X a : MvPolynomial σ F))

@[simp] lemma toSeries_X (a : σ) : toSeries (tateAlgebraX (F := F) a) = X a := rfl

noncomputable def ofPolynomial : MvPolynomial σ F →+* TateAlgebra σ F := MvPolynomial.eval₂Hom C tateAlgebraX

lemma toSeries_ofPolynomial (Q : MvPolynomial σ F) : toSeries (ofPolynomial Q) = (Q : MvPowerSeries σ F) := by
  have : toSeriesHom.comp (ofPolynomial (σ := σ) (F := F)) = MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ofPolynomial]
    · intro a; simp [ofPolynomial]
  exact congrArg (fun g => g Q) this

lemma norm_C (c : F) : ‖C (σ := σ) c‖ = ‖c‖ := by rw [norm_eq_supNorm, toSeries_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
lemma norm_X (a : σ) : ‖tateAlgebraX (F := F) a‖ = 1 := by rw [norm_eq_supNorm, toSeries_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X]
lemma norm_one_le : ‖(1 : TateAlgebra σ F)‖ ≤ 1 := by rw [norm_eq_supNorm, toSeries_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]

lemma exists_norm_sub_ofPolynomial_le (f : TateAlgebra σ F) {ε : ℝ} (hε : 0 < ε) : ∃ Q : MvPolynomial σ F, ‖f - ofPolynomial Q‖ ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_norm_coeff_sub_le (isRestricted_toSeries f) hε
  refine ⟨Q, ?_⟩
  rw [norm_eq_supNorm]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => ?_
  rw [toSeries_sub, toSeries_ofPolynomial, map_sub]; exact hQ I

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F]
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R]

noncomputable def eval (φ : F →+* R) (w : σ → R) (f : TateAlgebra σ F) : R := evalSeriesVia φ w (toSeries f)

variable {φ : F →+* R} {w : σ → R}

lemma eval_ofPolynomial (Q : MvPolynomial σ F) : eval φ w (ofPolynomial Q) = MvPolynomial.eval₂ φ w Q := by
  rw [eval, toSeries_ofPolynomial, evalSeriesVia_coe]

variable [CompleteSpace R] (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
include hφ h1 hw

noncomputable def evalHom : TateAlgebra σ F →+* R where
  toFun := eval φ w
  map_one' := by
    have := eval_ofPolynomial (φ := φ) (w := w) (1 : MvPolynomial σ F)
    rwa [map_one, MvPolynomial.eval₂_one] at this
  map_mul' a b := by simp only [eval, toSeries_mul]; exact evalSeriesVia_mul hφ h1 hw (isRestricted_toSeries a) (isRestricted_toSeries b)
  map_zero' := by simp only [eval, toSeries_zero]; exact evalSeriesVia_zero
  map_add' a b := by simp only [eval, toSeries_add]; exact evalSeriesVia_add hφ h1 hw (isRestricted_toSeries a) (isRestricted_toSeries b)

@[simp] lemma evalHom_apply (f : TateAlgebra σ F) : evalHom hφ h1 hw f = eval φ w f := rfl

lemma norm_eval_le (f : TateAlgebra σ F) : ‖eval φ w f‖ ≤ ‖f‖ :=
  norm_evalSeriesVia_le hφ h1 hw (norm_nonneg _) fun I => norm_coeff_toSeries_le f I

lemma continuous_eval : Continuous (eval (σ := σ) φ w) :=
  AddMonoidHomClass.continuous_of_bound (evalHom hφ h1 hw) 1 fun f => by
    rw [one_mul]; exact norm_eval_le hφ h1 hw f

lemma hasSum_eval (f : TateAlgebra σ F) : HasSum (fun I => φ (coeff I (toSeries f)) * monomialValue w I) (eval φ w f) :=
  hasSum_evalSeriesVia hφ h1 hw (isRestricted_toSeries f)

omit [CompleteSpace R] in
lemma map_eval [CompleteSpace R] {R2 : Type u} [NormedCommRing R2] [IsUltrametricDist R2] (ψ : R →+* R2)
    (hψ : Continuous ψ) (f : TateAlgebra σ F) : ψ (eval φ w f) = eval (ψ.comp φ) (ψ ∘ w) f := by
  have := (hasSum_eval hφ h1 hw f).map ψ hψ
  rw [← this.tsum_eq]
  simp only [eval, evalSeriesVia]
  congr 1; funext I
  simp only [RingHom.coe_comp, Function.comp_apply, map_mul, monomialValue, Finsupp.prod, map_prod, map_pow]

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma eq_of_eq_on_ofPolynomial {R : Type u} [NormedCommRing R] (A B : TateAlgebra σ F →+ R) (hA : ∀ f, ‖A f‖ ≤ ‖f‖)
    (hB : ∀ f, ‖B f‖ ≤ ‖f‖) (h : ∀ Q, A (ofPolynomial Q) = B (ofPolynomial Q)) (f : TateAlgebra σ F) : A f = B f := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨Q, hQ⟩ := exists_norm_sub_ofPolynomial_le f (half_pos hε)
  rw [dist_eq_norm]
  have e : A f - B f = A (f - ofPolynomial Q) - B (f - ofPolynomial Q) := by
    rw [map_sub, map_sub, h Q]; ring
  rw [e]
  calc ‖A (f - ofPolynomial Q) - B (f - ofPolynomial Q)‖ ≤ ‖A (f - ofPolynomial Q)‖ + ‖B (f - ofPolynomial Q)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((hA _).trans hQ) ((hB _).trans hQ)
    _ = ε := by ring

lemma eval_C_X (f : TateAlgebra σ F) : eval C tateAlgebraX f = f := by
  have hφ : ∀ c : F, ‖C (σ := σ) c‖ ≤ ‖c‖ := fun c => (norm_C c).le
  have hw : ∀ a : σ, ‖tateAlgebraX (F := F) a‖ ≤ 1 := fun a => (norm_X a).le
  have := eq_of_eq_on_ofPolynomial (evalHom hφ norm_one_le hw).toAddMonoidHom (AddMonoidHom.id _)
    (fun f => norm_eval_le hφ norm_one_le hw f) (fun _ => le_rfl) (fun Q => by
      show eval C tateAlgebraX (ofPolynomial Q) = ofPolynomial Q
      rw [eval_ofPolynomial]; rfl) f
  exact this

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
