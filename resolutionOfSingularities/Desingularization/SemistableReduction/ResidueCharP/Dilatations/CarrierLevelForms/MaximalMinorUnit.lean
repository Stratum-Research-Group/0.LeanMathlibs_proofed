import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitRadiusLogSubmersion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesDeformation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormExpansionList
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.SeriesFamilies.SpanInRadical
open scoped NNReal BigOperators
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def UnitRadiusIntegralPointExists (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (ρo : L.baseChangePoint ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j)
    (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsResidueMapExtension L ξ ρ ρo → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    InducesReducedPresentation ρ A.c.tor tor' → m ∈ A.c.M → InducesFamily A L Y ρ F' m m' →
    ∀ R' ∈ F'.X, ∀ q' ∈ m'.presentationsAt R', ∀ R i, LiesOverLevelPoint Y ρ R' R → L.restrictSubalgebra (m.A i) ≤ R → InducesReducedPresentation ρ (m.p i) q' → Desingularization.LogRegularModels.IsUnitIn R' q'.T →
    ∃ R₀ ∈ A.variety, R₀ ≤ L.baseChangePoint ξ ∧ (∀ f : L.baseChangePoint ξ, (f : A.K) ∈ R₀ → ρo f ∈ R') ∧ R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₀ (m.p i).T ∧
      ∃ c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R₀), Algebra.trdeg kk K' = ((c.c + c.d : ℕ) : Cardinal)

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

noncomputable def coordRowSeries {R : Subalgebra vk.integer K} {πR : Set K} (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) {σ : Type} (τ : K → MvPowerSeries σ K) :
    (Fin c.c ⊕ Fin c.d) → MvPowerSeries σ K :=
  Sum.elim (fun i => τ (c.y i)) (fun i => τ (c.W i))

private theorem coeff_single_C_add_C_one_mul_X {N : Type} [DecidableEq N] (a : K) (j₀ n : N) :
    coeff (Finsupp.single n 1) (C a + C 1 * X j₀ : MvPowerSeries N K) = if n = j₀ then 1 else 0 := by
  rw [map_one, one_mul, map_add, coeff_X, coeff_C]
  have h1 : Finsupp.single n 1 ≠ (0 : N →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  simp only [h1, if_false, zero_add, Finsupp.single_left_inj one_ne_zero]

def coordRowsEmbedding (r c d : ℕ) : (Fin c ⊕ Fin d) → (Fin r ⊕ Fin c ⊕ Fin d) := Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))

theorem sum_rowCoeff_mul_linearCoeff_eq_ite (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} {πR : Set K} (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR) {σ : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogTranslation c 1 τ₀)
    (gg : σ → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hg0 : ∀ j, constantCoeff (gg j) = 0)
    (hsub : ∀ f, τ₀ f = MvPowerSeries.subst gg (τ f)) (n n' : Fin c.c ⊕ Fin c.d) :
    ∑ j, coeff (Finsupp.single j 1) (coordRowSeries c τ n) * coeff (Finsupp.single (coordRowsEmbedding c.r c.c c.d n') 1) (gg j) = if n = n' then 1 else 0 := by
  have key : ∀ f, ∑ j, coeff (Finsupp.single j 1) (τ f) * coeff (Finsupp.single (coordRowsEmbedding c.r c.c c.d n') 1) (gg j) =
      coeff (Finsupp.single (coordRowsEmbedding c.r c.c c.d n') 1) (τ₀ f) := by
    intro f
    rw [hsub, (hA.subst_lin (τ f) _ hg0).2]
  rcases n with i | i
  · rw [show coordRowSeries c τ (Sum.inl i) = τ (c.y i) from rfl, key, hT.2.1 i, coeff_single_C_add_C_one_mul_X]
    rcases n' with i' | i' <;> simp [coordRowsEmbedding, eq_comm]
  · rw [show coordRowSeries c τ (Sum.inr i) = τ (c.W i) from rfl, key, hT.2.2 i, coeff_single_C_add_C_one_mul_X]
    rcases n' with i' | i' <;> simp [coordRowsEmbedding, eq_comm]

theorem exists_isUnitIn_det_maximalMinor (hA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) {R : Subalgebra vk.integer K} [IsLocalRing R] {πR : Set K} (c : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R πR)
    {σ : Type} [Fintype σ] (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsLogTranslation c 1 τ₀)
    (gg : σ → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hg : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HasCoeffsInWithoutConstant (R : Set K) gg)
    (hsub : ∀ f, τ₀ f = MvPowerSeries.subst gg (τ f)) (hrow : ∀ n, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (R : Set K) (coordRowSeries c τ n)) :
    ∃ a : (Fin c.c ⊕ Fin c.d) → σ, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (coordRowSeries c τ i))) := by
  classical
  let M : Matrix (Fin c.c ⊕ Fin c.d) σ R := Matrix.of fun n j => ⟨_, hrow n (Finsupp.single j 1)⟩
  let G : Matrix σ (Fin c.c ⊕ Fin c.d) R := Matrix.of fun j n => ⟨_, (hg j).1 (Finsupp.single (coordRowsEmbedding c.r c.c c.d n) 1)⟩
  have hMG : M * G = 1 := by
    ext n n'
    have h := sum_rowCoeff_mul_linearCoeff_eq_ite hA c τ τ₀ hT gg (fun j => (hg j).2) hsub n n'
    rw [Matrix.mul_apply, Matrix.one_apply, AddSubmonoidClass.coe_finsetSum]
    simp only [MulMemClass.coe_mul, M, G, Matrix.of_apply]
    rw [h]
    split_ifs <;> simp
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.exists_submatrix_det_isUnit_of_mul_eq_one M G hMG
  refine ⟨a, ?_⟩
  have e : ((M.submatrix id a).det : K) = Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (coordRowSeries c τ i)) := by
    rw [show ((M.submatrix id a).det : K) = R.val.toRingHom (M.submatrix id a).det from rfl, RingHom.map_det]
    congr 1
  obtain ⟨v, hv⟩ := ha.exists_right_inv
  have hv' : ((M.submatrix id a).det : K) * (v : K) = 1 := by
    have := congrArg Subtype.val hv
    simpa only [MulMemClass.coe_mul, OneMemClass.coe_one] using this
  rw [← e]
  exact ⟨((M.submatrix id a).det).2, left_ne_zero_of_mul_eq_one hv', by rw [inv_eq_of_mul_eq_one_right hv']; exact v.2⟩

end

end Desingularization.SemistableReduction.LevelIdeals
