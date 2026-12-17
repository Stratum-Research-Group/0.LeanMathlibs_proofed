import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.LogJacobianMinor
import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinor
import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveJacobian
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition (logJacobianRows)
universe u
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

theorem sum_sumType_eq_inl_add_sum_ne {r B : Type} [Fintype r] [DecidableEq r] [Fintype B] {M : Type*} [AddCommMonoid M] (i₁ : r) (f : r ⊕ B → M) :
    ∑ n, f n = f (Sum.inl i₁) + ∑ n : {i : r // i ≠ i₁} ⊕ B, f (Sum.map Subtype.val id n) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i => f (Sum.inl i)) (Finset.mem_univ i₁)]
  congr 1
  refine (Finset.sum_subtype _ (fun x => ?_) _)
  simp

theorem exists_isUnit_minor_of_isRelativelyLogSubmersive (hCoeffSpanProperties : CoeffSpanProperties kk) (hSubmTay : LogSubmersiveTaylorSubstitution kk) (hTay : LogCharts.ExistsUniqueTaylorMapAtPoint kk) (hTC : LogCharts.TaylorMapUniqueUpToReparametrization kk)
    (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (R : Subalgebra kk K) (t q : LocalPresentation kk K) (hP : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (htϖ : t.τ ϖ = C ϖ) (hqϖ : q.τ ϖ = C ϖ) (hkt : PreservesCoeffs t.τ (R : Set K)) (hkq : PreservesCoeffs q.τ (R : Set K))
    (hbd : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) ((composeList [t, q]).τ f)) (hU : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.IsRelativelyLogSubmersive π R ϖ (composeList [t, q]))
    (Cc : Desingularization.LogRegularModels.LogCoordinates R (π R)) (j₀ : Fin Cc.r) (hj : (Cc.e j₀ : K) = ϖ) :
    ∃ a' : ({i : Fin Cc.r // i ≠ j₀} ⊕ Fin Cc.c ⊕ Fin Cc.d) → (composeList [t, q]).σ,
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a' l) 1)
        (Sum.elim (fun i : {i : Fin Cc.r // i ≠ j₀} => C ((Cc.e i.1 : K)⁻¹) * (composeList [t, q]).τ (Cc.e i.1))
          (Sum.elim (fun i => (composeList [t, q]).τ (Cc.y i)) (fun i => (composeList [t, q]).τ (Cc.W i))) i))) := by
  classical
  obtain ⟨c, i₀, a, hci, hdet⟩ := hU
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
  have hrowC : ∀ n j, coeff (Finsupp.single j 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows Cc (composeList [t, q]).τ n) = coeff (Finsupp.single j 1) (g n) :=
    fun n j => coeff_logJacobianRows_eq_coeff_of_subst hCoeffSpanProperties Cc (composeList [t, q]).τ τC hCT g hg0 hsub' n j
  have hrowc : ∀ n j, coeff (Finsupp.single j 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c (composeList [t, q]).τ n) =
      ∑ n', coeff (Finsupp.single n' 1) (cc n) * coeff (Finsupp.single j 1) (g n') := by
    intro n j
    rw [coeff_logJacobianRows_subst_eq_sum hCoeffSpanProperties c (composeList [t, q]).τ τC g hg0 hsub' n j]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [coeff_logJacobianRows_eq_coeff_of_subst hCoeffSpanProperties c τC τc hcT cc hc0 hch n n']
  have hϖ0 : ϖ ≠ 0 := by rw [← hj]; exact (Cc.e j₀).ne_zero
  have hzero : ∀ j, coeff (Finsupp.single j 1) (g (Sum.inl j₀)) = 0 := by
    intro j
    rw [← hrowC]
    show coeff (Finsupp.single j 1) (C ((Cc.e j₀ : K)⁻¹) * (composeList [t, q]).τ (Cc.e j₀)) = 0
    rw [hj, UnitDeterminants.word_pair_expand_eq_C t q ϖ htϖ hqϖ, ← map_mul, inv_mul_cancel₀ hϖ0, coeff_C, if_neg]
    intro h
    have := congrArg (fun e => e j) h
    simp at this
  let embc : ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) → (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) := Sum.map Subtype.val id
  let embC : ({i : Fin Cc.r // i ≠ j₀} ⊕ Fin Cc.c ⊕ Fin Cc.d) → (Fin Cc.r ⊕ Fin Cc.c ⊕ Fin Cc.d) := Sum.map Subtype.val id
  let J : Matrix ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) ({i : Fin Cc.r // i ≠ j₀} ⊕ Fin Cc.c ⊕ Fin Cc.d) K :=
    Matrix.of fun i n' => coeff (Finsupp.single (embC n') 1) (cc (embc i))
  let G : Matrix ({i : Fin Cc.r // i ≠ j₀} ⊕ Fin Cc.c ⊕ Fin Cc.d) ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) K :=
    Matrix.of fun n' l => coeff (Finsupp.single (a l) 1) (g (embC n'))
  have hM : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i : {i : Fin c.r // i ≠ i₀} => C ((c.e i.1 : K)⁻¹) * (composeList [t, q]).τ (c.e i.1))
        (Sum.elim (fun i => (composeList [t, q]).τ (c.y i)) (fun i => (composeList [t, q]).τ (c.W i))) i)) = J * G := by
    ext i l
    rw [Matrix.mul_apply]
    have h1 : coeff (Finsupp.single (a l) 1) (Desingularization.SemistableReduction.BallFamilies.RestrictionPreservesUnitCondition.logJacobianRows c (composeList [t, q]).τ (embc i)) = ∑ n', J i n' * G n' l := by
      rw [hrowc, sum_sumType_eq_inl_add_sum_ne j₀, hzero, mul_zero, zero_add]
      rfl
    rw [← h1]
    rcases i with i | i | i <;> rfl
  have hJ : ∀ i j, J i j ∈ R := fun i j => (hcc.1 _).1 _
  have hG : ∀ j l, G j l ∈ R := fun j l => (hg _).1 _
  have hdim : c.r + c.c + c.d = Cc.r + Cc.c + Cc.d := by
    have := c.dim.symm.trans Cc.dim
    exact_mod_cast this
  have hcr : 0 < c.r := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  have hCr : 0 < Cc.r := lt_of_le_of_lt (Nat.zero_le _) j₀.2
  have hcard : Fintype.card ({i : Fin Cc.r // i ≠ j₀} ⊕ Fin Cc.c ⊕ Fin Cc.d) =
      Fintype.card ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) := by
    have h1 : Fintype.card {i : Fin c.r // i ≠ i₀} = c.r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have h2 : Fintype.card {i : Fin Cc.r // i ≠ j₀} = Cc.r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, h1, h2, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hcard
  have hJG : J * G = J.submatrix id e.symm * G.submatrix e.symm id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [hM, hJG, Matrix.det_mul] at hdet
  have hdG := Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.isUnit_of_mul_isUnit_right (Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.det_mem R _ fun i j => hJ _ _)
    (Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.det_mem R _ fun i j => hG _ _) hdet
  refine ⟨fun j => a (e j), ?_⟩
  have hN : (Matrix.of fun i l => coeff (Finsupp.single (a (e l)) 1)
      (Sum.elim (fun i : {i : Fin Cc.r // i ≠ j₀} => C ((Cc.e i.1 : K)⁻¹) * (composeList [t, q]).τ (Cc.e i.1))
        (Sum.elim (fun i => (composeList [t, q]).τ (Cc.y i)) (fun i => (composeList [t, q]).τ (Cc.W i))) i)) =
      (G.submatrix e.symm id).submatrix e e := by
    ext i l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.symm_apply_apply, G]
    rw [← hrowC]
    rcases i with i | i | i <;> rfl
  rw [hN, Matrix.det_submatrix_equiv_self]
  exact hdG

end Desingularization.SemistableReduction.LevelSubrings
