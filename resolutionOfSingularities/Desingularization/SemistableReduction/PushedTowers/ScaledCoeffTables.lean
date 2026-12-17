import Desingularization.SemistableReduction.PushedTowers.GenericParameterGaussTuple
import Desingularization.SemistableReduction.StableCharts.AlgHomNearIdentity
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_additiveSystemEval_le_one (p D : ℕ) {e : ℕ} (A : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (x : Fin e → Ω) (hx : ∀ j, ‖x j‖ ≤ 1) (l : Fin e) : ‖additiveSystemEval p D A x l‖ ≤ 1 :=
  norm_sum_le_of_forall_norm_le _ _ zero_le_one fun j _ => norm_sum_le_of_forall_norm_le _ _ zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hA l j i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (hx j))

theorem norm_le_one_of_additiveSystemEval_add_eq_zero (p D : ℕ) (hp : 2 ≤ p) {e : ℕ} (A B : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hB : ∀ l j i, ‖B l j i‖ ≤ 1) (hdet : ‖(Matrix.of fun l j => B l j D).det‖ = 1) (x y : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ 1) (h0 : ∀ l, additiveSystemEval p D A x l + additiveSystemEval p D B y l = 0) : ∀ j, ‖y j‖ ≤ 1 := by
  intro j
  by_contra h
  push Not at h
  have hq : p ^ D ≠ 0 := pow_ne_zero _ (by omega)
  have := norm_lt_of_norm_additiveSystemEval_lt p D hp B hB hdet h y (fun l => by
    have e1 : additiveSystemEval p D B y l = -additiveSystemEval p D A x l := eq_neg_of_add_eq_zero_right (h0 l)
    rw [e1, norm_neg]
    exact lt_of_le_of_lt (norm_additiveSystemEval_le_one p D A hA x hx l) (one_lt_pow₀ h hq)) j
  exact lt_irrefl _ this

end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

noncomputable def leadingCoeffMatrix (X : ChartTowerData p K a FF ℓA) (t : Fin n) : Matrix (Fin X.e) (Fin X.e) Ω :=
  Matrix.of fun l j => (X.ψ t l (Sum.inl j)).coeff X.D

theorem norm_coeff_additiveSystem_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    ‖(X.ψ t l j).coeff i‖ ≤ 1 := Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.NearIdentityPoints.norm_le_one_of_mem_productChartRing X.C₂ hGK _ (X.ψ_mem t l j i).1

theorem coeff_additiveSystem_mem_adjoinedField (Z : LaterGaussExtension Y) (t : Fin n) (l : Fin X.e) (j : Fin X.e ⊕ Fin X.e) (i : ℕ) :
    (X.ψ t l j).coeff i ∈ ConjugationFamilies.adjoinedField Z :=
  (le_sup_left.trans le_sup_left : adjoinTuple K a ≤ ConjugationFamilies.adjoinedField Z) (mem_adjoinTuple_of_mem_productChartRing X.C₂ _ (X.ψ_mem t l j i).1)

noncomputable def scaledCoeffTableInl (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => mappedCoeffTableInl X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

noncomputable def scaledCoeffTableInr (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X) (t : Fin n) : Fin X.e → Fin X.e → ℕ → Ω :=
  fun l j i => mappedCoeffTableInr X t id l j i * Y.u ^ (p ^ X.D - p ^ i)

theorem norm_parameter_lt_one : ‖Y.u‖ < 1 := by
  rw [norm_parameter]; exact_mod_cast Y.ru_lt

theorem norm_scaledCoeffTableInl_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledCoeffTableInl X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledCoeffTableInl mappedCoeffTableInl
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_parameter_lt_one.le)

theorem norm_scaledCoeffTableInr_le_one (hGK : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) : ∀ l j i, ‖scaledCoeffTableInr X Y t l j i‖ ≤ 1 := fun l j i => by
  unfold scaledCoeffTableInr mappedCoeffTableInr
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (norm_coeff_additiveSystem_le_one hGK t l _ i) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) norm_parameter_lt_one.le)

theorem scaledCoeffTableInl_leading_eq (t : Fin n) : (Matrix.of fun l j => scaledCoeffTableInl X Y t l j X.D) = leadingCoeffMatrix X t := by
  ext l j; simp [scaledCoeffTableInl, mappedCoeffTableInl, leadingCoeffMatrix]

theorem scaledCoeffTableInr_leading_eq_one (t : Fin n) : (Matrix.of fun l j => scaledCoeffTableInr X Y t l j X.D) = 1 := by
  ext l j; simp [scaledCoeffTableInr, mappedCoeffTableInr, (X.ψ_lead t).1 l j, Matrix.one_apply]

theorem norm_det_leadingCoeffMatrix (t : Fin n) : ‖(leadingCoeffMatrix X t).det‖ = 1 := (X.ψ_lead t).2

theorem additiveSystemEval_scaled_add_eq_zero (hp : 0 < p) (t : Fin n) (s τ : Fin X.e → Ω) (hsys : ∀ l, evalAdditiveSystem p (X.ψ t l) id s τ = 0) :
    ∀ l, additiveSystemEval p X.D (scaledCoeffTableInl X Y t) (fun j => s j * Y.u) l + additiveSystemEval p X.D (scaledCoeffTableInr X Y t) (fun j => τ j * Y.u) l = 0 := by
  intro l
  have h := congrArg (fun z => Y.u ^ p ^ X.D * z) (hsys l)
  rw [evalAdditiveSystem_additiveSystem_eq_mappedCoeffTable (X := X) t id rfl s τ l, mul_add, pow_mul_additiveSystemEval p X.D hp, pow_mul_additiveSystemEval p X.D hp, mul_zero] at h
  exact h

end Desingularization.SemistableReduction.FormalFlows.StableToricRefinement.ConjugationFamilies.AdditiveSystems.GenericSolutions
