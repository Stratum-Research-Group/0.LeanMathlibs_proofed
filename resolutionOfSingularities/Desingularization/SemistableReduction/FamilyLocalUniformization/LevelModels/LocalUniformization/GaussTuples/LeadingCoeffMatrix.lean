import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.GenericParameterGauss
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingHomExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_additiveSystemEval_le_one (p D : ℕ) {e : ℕ} (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p D A x l‖ ≤ 1 :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.norm_sum_le_of_forall_le _ _ zero_le_one fun j _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.norm_sum_le_of_forall_le _ _ zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hA l j i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hx j))

theorem norm_le_one_of_additiveSystemEval_add_eq_zero (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A B : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hB : ∀ l j i, ‖B l j i‖ ≤ 1) (hdet : ‖(Matrix.of fun l j => B l j D).det‖ = 1) (x y : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ 1) (h0 : ∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p D A x l + Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p D B y l = 0) : ∀ j, ‖y j‖ ≤ 1 := by
  intro j
  by_contra h
  push Not at h
  have hq : p ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.norm_lt_of_norm_additiveSystemEval_lt p D hp B hB hdet h y (fun l => by
    have e1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p D B y l = -Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p D A x l := eq_neg_of_add_eq_zero_right (h0 l)
    rw [e1, norm_neg]
    exact lt_of_le_of_lt (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.norm_additiveSystemEval_le_one p D A hA x hx l) (one_lt_pow₀ h hq)) j
  exact lt_irrefl _ this

end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

noncomputable def leadingCoeffMatrix (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (t : Fin n) : Matrix (Fin X.e) (Fin X.e) Ω :=
  Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D

theorem norm_coeff_additiveSystem_le_one (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    ‖(X.ψ t l j).coeff i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.ProductChartExtension.norm_le_one_of_mem_productChartRing X.C₂ hGK _ (X.ψ_mem t l j i).1

theorem coeff_additiveSystem_mem_adjoinedField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.adjoinedField Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mem_adjoinParams_of_mem_productChartRing X.C₂ _ (X.ψ_mem t l j i).1)

noncomputable def scaledCoeffTableInl (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInl X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

noncomputable def scaledCoeffTableInr (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInr X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

theorem norm_var_lt_one : ‖Y.u‖ < 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.norm_distinguishedVar]; exact_mod_cast Y.ru_lt

theorem norm_scaledCoeffTableInl_le_one (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInl X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInl Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInl
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.norm_var_lt_one.le)

theorem norm_scaledCoeffTableInr_le_one (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInr X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInr Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInr
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.norm_var_lt_one.le)

theorem scaledCoeffTableInl_leading_eq (t : Fin n) : (Matrix.of fun l j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInl X Y t l j X.D) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.leadingCoeffMatrix X t := by
  ext l j; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInl, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInl, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.leadingCoeffMatrix]

theorem scaledCoeffTableInr_leading_eq_one (t : Fin n) : (Matrix.of fun l j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInr X Y t l j X.D) = 1 := by
  ext l j; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInr, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.mappedCoeffTableInr, (X.ψ_lead t).1 l j, Matrix.one_apply]

theorem norm_det_leadingCoeffMatrix (t : Fin n) : ‖(Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.leadingCoeffMatrix X t).det‖ = 1 := (X.ψ_lead t).2

theorem additiveSystemEval_scaled_add_eq_zero (hp : 0 < p) (t : Fin n) (s τ : Fin X.e → Ω) (hsys : ∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.additiveSystemValue p (X.ψ t l) id s τ = 0) :
    ∀ l, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p X.D (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInl X Y t) (fun j => s j * Y.u) l + Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemEval p X.D (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.scaledCoeffTableInr X Y t) (fun j => τ j * Y.u) l = 0 := by
  intro l
  have h := congrArg (fun z => Y.u ^ p ^ X.D * z) (hsys l)
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.additiveSystemValue_eq_add_additiveSystemEval (X := X) t id rfl s τ l, mul_add, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.pow_mul_additiveSystemEval p X.D hp, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne.pow_mul_additiveSystemEval p X.D hp, mul_zero] at h
  exact h

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
