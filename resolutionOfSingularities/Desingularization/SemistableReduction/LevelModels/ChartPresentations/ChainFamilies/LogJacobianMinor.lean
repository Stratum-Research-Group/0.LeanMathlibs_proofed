import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.DeterminantMinors
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.SncCutLogCoordinates
import Desingularization.SemistableReduction.SeriesFamilies.LogJacobianMinor
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition (logJacobianRows coeff_single_C_mul_one_add_X coeff_single_C_add_X)
universe u
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

theorem coeff_logJacobianRows_subst_eq_sum (hCoeffSpanProperties : CoeffSpanProperties kk) {R : Subalgebra kk K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) {σ σ' : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ' K) (τ' : K → MvPowerSeries σ K) (g : σ → MvPowerSeries σ' K)
    (hg0 : ∀ i, constantCoeff (g i) = 0) (hsub : ∀ f, τ f = subst g (τ' f)) (n : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (j : σ') :
    coeff (Finsupp.single j 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c τ n) =
      ∑ m, coeff (Finsupp.single m 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c τ' n) * coeff (Finsupp.single j 1) (g m) := by
  have key : ∀ f, coeff (Finsupp.single j 1) (τ f) =
      ∑ m, coeff (Finsupp.single m 1) (τ' f) * coeff (Finsupp.single j 1) (g m) := fun f => by
    rw [hsub, (hCoeffSpanProperties.subst_lin (τ' f) j hg0).2]
  rcases n with i | i | i
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inl, coeff_C_mul, key, Finset.mul_sum, mul_assoc]
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inr, Sum.elim_inl, key]
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inr, key]

theorem coeff_logJacobianRows_isLogTranslation {R : Subalgebra kk K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR)
    (τ₀ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : IsLogTranslation c 1 τ₀) (n m : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) :
    coeff (Finsupp.single m 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c τ₀ n) = if m = n then 1 else 0 := by
  rcases n with i | i | i
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inl, coeff_C_mul]
    rw [hT.1 i, coeff_single_C_mul_one_add_X]
    have he := (c.e i).ne_zero
    split_ifs <;> simp [he]
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inr, Sum.elim_inl]
    rw [hT.2.1 i, coeff_single_C_add_X]
  · simp only [Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows, Sum.elim_inr]
    rw [hT.2.2 i, coeff_single_C_add_X]

theorem coeff_logJacobianRows_eq_coeff_of_subst (hCoeffSpanProperties : CoeffSpanProperties kk) {R : Subalgebra kk K} {πR : Set K} (c : Desingularization.LogRegularModels.LogCoordinates R πR) {σ' : Type}
    (τ : K → MvPowerSeries σ' K) (τ₀ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (hT : IsLogTranslation c 1 τ₀)
    (g : (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) → MvPowerSeries σ' K)
    (hg0 : ∀ i, constantCoeff (g i) = 0) (hsub : ∀ f, τ f = subst g (τ₀ f)) (n : Fin c.r ⊕ Fin c.c ⊕ Fin c.d) (j : σ') :
    coeff (Finsupp.single j 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c τ n) = coeff (Finsupp.single j 1) (g n) := by
  rw [coeff_logJacobianRows_subst_eq_sum hCoeffSpanProperties c τ τ₀ g hg0 hsub n j]
  simp only [coeff_logJacobianRows_isLogTranslation c τ₀ hT, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem existsCutCoordUnitMinor_of_logSubmersiveTaylorSubstitution (hBase : SubalgebraSpectrumProperties kk) (hCoeffSpanProperties : CoeffSpanProperties kk) (hSubmTay : LogSubmersiveTaylorSubstitution kk) (hTay : LogCharts.ExistsUniqueTaylorMapAtPoint kk)
    (hTC : LogCharts.TaylorMapUniqueUpToReparametrization kk) : ExistsCutCoordUnitMinor kk := by
  classical
  intro K _ _ π ϖ ξ R r t q hE hP hπR hne hs hle hr hcut htϖ hqϖ hkt hkq hct hcq hbd hU
  obtain ⟨Cc, hC, hrr, hcl, hϖ⟩ := exists_isSncLogCoord_of_isSncCut hr hcut
  obtain ⟨c, i₀, a, hci, hdet⟩ := hU
  have hL : IsLocalSubalgebra R := (hBase.pt hP).1
  obtain ⟨τ, hτ, hτm⟩ := hCoeffSpanProperties.word_hom [t, q]
  have hkw : PreservesCoeffs (composeList [t, q]).τ (R : Set K) := hCoeffSpanProperties.word_keeps _ R.zero_mem (by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h <;> rw [h]
    exacts [hkt, hkq])
  have hkR : PreservesCoeffs τ (R : Set K) := fun f hf d => by rw [hτ]; exact hkw f hf d
  have hbd' : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f) := fun f hf d => by rw [hτ]; exact hbd f hf d
  obtain ⟨τC, hCm, hCT, -⟩ := (hTay K π R hP Cc).1 1
  obtain ⟨τc, hcm, hcT, -⟩ := (hTay K π R hP c).1 1
  obtain ⟨⟨g, hg, hsub⟩, -⟩ := hSubmTay π R Cc τC hP hπR hne hCm hCT (composeList [t, q]) τ hτ hτm hkR hbd'
  obtain ⟨cc, hcc, hch⟩ := hTC K π R hP hπR Cc c τC τc ⟨hCm, hCT⟩ ⟨hcm, hcT⟩
  have hsub' : ∀ f, (composeList [t, q]).τ f = subst g (τC f) := fun f => (hτ f).symm.trans (hsub f)
  have hg0 : ∀ i, constantCoeff (g i) = 0 := fun i => (hg i).2
  have hc0 : ∀ i, constantCoeff (cc i) = 0 := fun i => (hcc.1 i).2
  have hrowC : ∀ n j, coeff (Finsupp.single j 1) (logJacobianRows Cc (composeList [t, q]) n) = coeff (Finsupp.single j 1) (g n) := by
    intro n j
    rw [← coeff_logJacobianRows_eq_coeff_of_subst hCoeffSpanProperties Cc (composeList [t, q]).τ τC hCT g hg0 hsub' n j]
    rcases n with i | i | i <;> rfl
  have hrowc : ∀ n j, coeff (Finsupp.single j 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c (composeList [t, q]).τ n) =
      ∑ n', coeff (Finsupp.single n' 1) (cc n) * coeff (Finsupp.single j 1) (g n') := by
    intro n j
    rw [coeff_logJacobianRows_subst_eq_sum hCoeffSpanProperties c (composeList [t, q]).τ τC g hg0 hsub' n j]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [coeff_logJacobianRows_eq_coeff_of_subst hCoeffSpanProperties c τC τc hcT cc hc0 hch n n']
  let emb : ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) → (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) := Sum.map Subtype.val id
  obtain ⟨sr, hsr⟩ := exists_isUnitIn_det_rows_of_isUnitIn_det_sum hBase hL (fun i n' => coeff (Finsupp.single n' 1) (cc (emb i)))
    (fun n' j => coeff (Finsupp.single j 1) (g n')) (fun i n' => (hcc.1 _).1 _) (fun n' j => (hg n').1 _) a (by
      convert hdet using 3
      ext i l
      rw [← hrowc (emb i) (a l)]
      rcases i with i | i | i <;> rfl)
  have hdim : c.r + c.c + c.d = Cc.r + Cc.c + Cc.d := by
    have := c.dim.symm.trans Cc.dim
    exact_mod_cast this
  have hcr : 0 < c.r := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  have hcard : Fintype.card ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) = Cc.r - 1 + Cc.c + Cc.d := by
    have h1 : Fintype.card {i : Fin c.r // i ≠ i₀} = c.r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Fintype.card_sum, Fintype.card_sum, h1, Fintype.card_fin, Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Cc, sr ∘ e, a ∘ e, hC, hrr, hcl, hϖ, ?_⟩
  have hM : (Matrix.of fun i l => coeff (Finsupp.single ((a ∘ e) l) 1) (logJacobianRows Cc (composeList [t, q]) ((sr ∘ e) i))) =
      (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (g (sr i))).submatrix e e := by
    ext i l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Function.comp]
    exact hrowC _ _
  rw [hM, Matrix.det_submatrix_equiv_self]
  exact hsr
end Desingularization.SemistableReduction.LevelSubrings
