import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def IndependentOfVar (a : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ I : Fin j →₀ ℕ, I a ≠ 0 → coeff I f = 0

noncomputable def restrictVarAt (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0

noncomputable def divXSubC (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun I => ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k

lemma coeff_restrictVarAt (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (restrictVarAt a b f) =
    if I a = 0 then ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k else 0 := rfl

lemma coeff_divXSubC (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (divXSubC a b f) =
    ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := rfl

lemma summable_coeff_mul_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ < 1) (c : ℕ → Fin j →₀ ℕ) :
    Summable (fun k => coeff (c k) f * b ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left (Desingularization.NonarchimedeanAnalysis.supNorm f)) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (by positivity)

lemma norm_tsum_coeff_mul_pow_le_supNorm {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ ≤ 1) (c : ℕ → Fin j →₀ ℕ) :
    ‖∑' k, coeff (c k) f * b ^ k‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun k => ?_)
  rw [norm_mul, norm_pow]
  calc ‖coeff (c k) f‖ * ‖b‖ ^ k ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * 1 :=
        mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := mul_one _

lemma norm_coeff_restrictVarAt_le_supN {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) (I : Fin j →₀ ℕ) :
    ‖coeff I (restrictVarAt a b f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [coeff_restrictVarAt]
  split_ifs
  · exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _
  · simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f

lemma isBounded_restrictVarAt {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictVarAt a b f) :=
  ⟨_, norm_coeff_restrictVarAt_le_supN hf a hb⟩

lemma supNorm_restrictVarAt_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm (restrictVarAt a b f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_restrictVarAt_le_supN hf a hb)

lemma isBounded_divXSubC {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (divXSubC a b f) :=
  ⟨_, fun I => by rw [coeff_divXSubC]; exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _⟩

lemma supNorm_divXSubC_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm (divXSubC a b f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun I => by rw [coeff_divXSubC]; exact norm_tsum_coeff_mul_pow_le_supNorm hf hb _)

lemma independentOfVar_restrictVarAt (a : Fin j) (b : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IndependentOfVar a (restrictVarAt a b f) := by
  intro I hI
  rw [coeff_restrictVarAt, if_neg hI]

lemma tsum_coeff_single_mul_pow_eq_coeff_add {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {b : P} (hb : ‖b‖ < 1) (I : Fin j →₀ ℕ)
    (a : Fin j) :
    ∑' k : ℕ, coeff (I + Finsupp.single a k) f * b ^ k =
      coeff I f + b * ∑' k : ℕ, coeff (I + Finsupp.single a (k + 1)) f * b ^ k := by
  rw [(summable_coeff_mul_pow hf hb _).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Finsupp.single_zero, add_zero, pow_zero, mul_one]
  congr 1
  congr 1
  funext k
  ring

theorem eq_restrictVarAt_add_mul_divXSubC {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    f = restrictVarAt a b f + (X a - C b) * divXSubC a b f := by
  ext I
  rw [map_add, sub_mul, map_sub, coeff_C_mul, X_def, coeff_monomial_mul, coeff_restrictVarAt, coeff_divXSubC]
  by_cases hI : I a = 0
  · have hle : ¬ Finsupp.single a 1 ≤ I := fun h => by
      have := h a
      simp [hI] at this
    rw [if_pos hI, if_neg hle, coeff_divXSubC, tsum_coeff_single_mul_pow_eq_coeff_add hf hb]
    ring
  · have hle : Finsupp.single a 1 ≤ I := fun m => by
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    have key : ∀ k : ℕ,
        I - Finsupp.single a 1 + Finsupp.single a (k + 1) = I + Finsupp.single a k := by
      intro k
      ext m
      rcases eq_or_ne m a with rfl | h
      · simp; omega
      · simp [Ne.symm h]
    rw [if_neg hI, if_pos hle, one_mul, coeff_divXSubC]
    simp only [key]
    rw [tsum_coeff_single_mul_pow_eq_coeff_add hf hb]
    ring

lemma inDisc_update {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (a : Fin j) {b : P} (hb : ‖b‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Function.update x a b) := by
  intro m
  rcases eq_or_ne m a with rfl | h
  · simpa using hb
  · rw [Function.update_of_ne h]
    exact hx m

lemma evalAt_eq_of_independentOfVar {a : Fin j} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : IndependentOfVar a f) {x x' : Fin j → P}
    (h : ∀ m, m ≠ a → x m = x' m) : Desingularization.NonarchimedeanAnalysis.evalTsum x f = Desingularization.NonarchimedeanAnalysis.evalTsum x' f := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  congr 1
  funext I
  by_cases hc : coeff I f = 0
  · simp [hc]
  · have hIa : I a = 0 := by
      by_contra h'
      exact hc (hF I h')
    congr 1
    unfold Finsupp.prod
    apply Finset.prod_congr rfl
    intro m hm
    have hma : m ≠ a := by
      rintro rfl
      exact (Finsupp.mem_support_iff.1 hm) hIa
    show x m ^ I m = x' m ^ I m
    rw [h m hma]

theorem evalAt_restrictVarAt {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : Fin j) {b : P} (hb : ‖b‖ < 1)
    {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) : Desingularization.NonarchimedeanAnalysis.evalTsum x (restrictVarAt a b f) = Desingularization.NonarchimedeanAnalysis.evalTsum (Function.update x a b) f := by
  have hy := inDisc_update hx a hb
  conv_rhs => rw [eq_restrictVarAt_add_mul_divXSubC hf a hb]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hy (isBounded_restrictVarAt hf a hb.le)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b)) (isBounded_divXSubC hf a hb.le)),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b)) (isBounded_divXSubC hf a hb.le),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C b), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Function.update_self, sub_self,
    zero_mul, add_zero]
  exact evalAt_eq_of_independentOfVar (independentOfVar_restrictVarAt a b f) (fun m hm => by rw [Function.update_of_ne hm])

end Desingularization.SemistableReduction.AffinoidFrames.TranslationInvariance
