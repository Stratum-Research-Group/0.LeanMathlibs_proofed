import Desingularization.SemistableReduction.PolydiscInvariance.SplitSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def commutationDefect {m e : ℕ} (τ : SeriesAlgHom k K σ) (B : SeriesAlgHom k K (Fin m ⊕ Fin e)) (w : K) :
    MvPowerSeries ((Fin m ⊕ Fin e) ⊕ σ) K := compExpand B τ w - renameInr (τ w)

noncomputable def commutationSubst {m e : ℕ} (δ : Fin e → MvPowerSeries ((Fin m ⊕ Fin e) ⊕ σ) K) :
    σ ⊕ (Fin m ⊕ Fin e) → MvPowerSeries ((Fin m ⊕ Fin e) ⊕ σ) K :=
  Sum.elim (fun s => X (Sum.inr s)) (Sum.elim (fun a => X (Sum.inl (Sum.inl a))) δ)

namespace BallPushData
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {τ : SeriesAlgHom k K σ} {m e : ℕ} {q : Fin m → K} {v : Fin e → K} {B : SeriesAlgHom k K (Fin m ⊕ Fin e)}
  {A S : Subalgebra k K} {h : K} {r : ℝ} (P : BallPushData η τ q v B A S h r)
include P

lemma isBoundedOnPolydisc_compExpand_of_mem (hWeightedBoundProperties : WeightedBoundProperties k) {μ : ℝ} (hμ : 0 ≤ μ) (hμh : μ ≤ η.v h) (g : K) (hg : g ∈ S) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) (compExpand B τ g) 1 := by
  refine (hWeightedBoundProperties.dbl_iff B τ).2 fun d d' => ⟨P.mem_ring _, ?_⟩
  rw [radiusPow_one, mul_one]
  exact (P.isBoundedOnPolydisc_map_of_mem_of_le_radius hWeightedBoundProperties hμ hμh _ (P.keepS g hg d')).2 d

lemma isBoundedOnPolydisc_compExpand_toFun_of_le_mul (hWeightedBoundProperties : WeightedBoundProperties k) {μ : ℝ} (hμ : 0 ≤ μ) (hμh : μ ≤ η.v h) (b : K) (hb : b ∈ S) (hμb : μ ≤ η.v h * η.v b) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) (compExpand B τ b) (η.v b) := by
  refine (hWeightedBoundProperties.dbl_iff B τ).2 fun d d' => ⟨P.mem_ring _, ?_⟩
  rw [radiusPow_one, mul_one]
  by_cases hd : d = 0
  · subst hd
    rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.ball.1]
    have := (P.fixτ b (P.mem_ring b)).2 d'
    rwa [radiusPow_one, mul_one] at this
  · rw [radiusPow_const]
    refine le_trans (toFun_coeff_mul_pow_degree_le_div hμ P.toFun_pos hμh (P.isBoundedOnPolydisc_map_of_mem_of_le_radius hWeightedBoundProperties P.toFun_pos.le le_rfl _ (P.keepS b hb d')) d hd) ?_
    rw [div_le_iff₀ P.toFun_pos]; linarith

lemma isBoundedOnPolydisc_renameInr {μ t : ℝ} (F : MvPowerSeries σ K) (hF : IsBoundedOnPolydisc η (fun _ => (1 : ℝ)) F t) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) (renameInr F) t := by
  classical
  have t0 : 0 ≤ t := le_trans (mul_nonneg (η.nonneg _) (by rw [radiusPow_zero]; norm_num)) (hF.2 0)
  refine ⟨fun d => P.mem_ring _, fun d => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  rw [coeff_renameInr, radiusPow_sumElim, radiusPow_one]
  split_ifs with ha
  · subst ha; rw [radiusPow_zero, one_mul, mul_one]; have := hF.2 b; rwa [radiusPow_one, mul_one] at this
  · rw [toFun_zero, zero_mul]; exact t0

lemma coeff_commutationDefect_inr_eq_zero (w : K) (d : σ →₀ ℕ) : coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (0, d)) (commutationDefect τ B w) = 0 := by
  classical
  unfold commutationDefect
  rw [map_sub, coeff_compExpand, coeff_renameInr, if_pos rfl, coeff_zero_eq_constantCoeff_apply, P.ball.1, sub_self]

lemma constantCoeff_commutationDefect (w : K) : constantCoeff (commutationDefect τ B w) = 0 := by
  have := P.coeff_commutationDefect_inr_eq_zero w 0
  rwa [(sumFinsuppEquivProdFinsupp_symm_eq_zero_iff (0 : Fin m ⊕ Fin e →₀ ℕ) (0 : σ →₀ ℕ)).2 ⟨rfl, rfl⟩, coeff_zero_eq_constantCoeff_apply] at this

lemma isBoundedOnPolydisc_commutationDefect (hWeightedBoundProperties : WeightedBoundProperties k) (hA : CoeffSpanProperties k) {μ : ℝ} (hμ : 0 ≤ μ) (hμh : μ ≤ η.v h) (w n b : K) (hn : n ∈ S) (hb : b ∈ S)
    (hb0 : b ≠ 0) (hw : w = n / b) (hμb : μ ≤ η.v h * η.v b) :
    IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) (commutationDefect τ B w) (max (η.v b)⁻¹ (η.v w)) := by
  obtain ⟨Φ, hΦ⟩ := hA.exists_powerSeriesHom_compose B τ
  have hρ : ∀ i, 0 ≤ Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ)) i := fun i => by
    rcases i with a | j <;> simp [hμ]
  have ccd : constantCoeff (compExpand B τ b) = b := hA.dbl_move (τ₁ := B) (τ₂ := τ) P.ball.1 P.mvτ b
  have e1 : compExpand B τ w = compExpand B τ n * (compExpand B τ b)⁻¹ := by
    rw [← hΦ, ← hΦ, ← hΦ, hw]; exact algHom_div_eq_mul_inv Φ n b (by rw [hΦ, ccd]; exact hb0) hb0
  have bn := P.isBoundedOnPolydisc_compExpand_of_mem hWeightedBoundProperties hμ hμh n hn
  have bb := P.isBoundedOnPolydisc_compExpand_toFun_of_le_mul hWeightedBoundProperties hμ hμh b hb hμb
  have bi : IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) ((compExpand B τ b)⁻¹) (η.v b)⁻¹ := by
    have := hWeightedBoundProperties.inv hρ (F := compExpand B τ b) (by rw [ccd, P.top, isUnitIn_top_iff]; exact hb0) (by rw [ccd]; exact bb)
    rwa [ccd] at this
  have b1 : IsBoundedOnPolydisc η (Sum.elim (fun _ : Fin m ⊕ Fin e => μ) (fun _ : σ => (1 : ℝ))) (compExpand B τ w) ((η.v b)⁻¹) := by
    rw [e1, ← one_mul (η.v b)⁻¹]; exact hWeightedBoundProperties.mul hρ bn bi
  have b2 := P.isBoundedOnPolydisc_renameInr (μ := μ) (m := m) (e := e) (τ w) (P.fixτ w (P.mem_ring w))
  exact (hWeightedBoundProperties.add hρ (hWeightedBoundProperties.mono b1 (fun i => ⟨hρ i, le_rfl⟩) (le_max_left _ _))
    (hWeightedBoundProperties.mono b2 (fun i => ⟨hρ i, le_rfl⟩) (le_max_right _ _))).2

lemma constantCoeff_commutationSubst [Finite σ] (i : σ ⊕ (Fin m ⊕ Fin e)) : constantCoeff (commutationSubst (fun j => commutationDefect τ B (v j)) i) = 0 := by
  rcases i with s | a | j
  · simp [commutationSubst]
  · simp [commutationSubst]
  · simp only [commutationSubst, Sum.elim_inr]; exact P.constantCoeff_commutationDefect (v j)

lemma compExpand_eq_subst_commutationSubst (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Finite σ] (f : K) :
    compExpand B τ f = subst (commutationSubst (fun j => commutationDefect τ B (v j))) (compExpand τ B f) := by
  classical
  have hc : HasSubst (commutationSubst (fun j => commutationDefect τ B (v j))) := hasSubst_of_constantCoeff_zero P.constantCoeff_commutationSubst
  obtain ⟨Φ₁, h1⟩ := hA.exists_powerSeriesHom_compose B τ
  obtain ⟨Φ₂, h2⟩ := hA.exists_powerSeriesHom_compose τ B
  let Ψ : K →ₐ[k] MvPowerSeries ((Fin m ⊕ Fin e) ⊕ σ) K := ((substAlgHom hc).restrictScalars k).comp Φ₂
  have hΨ : ∀ g, Ψ g = subst (commutationSubst (fun j => commutationDefect τ B (v j))) (compExpand τ B g) := fun g => by simp [Ψ, h2]
  have key : Φ₁ = Ψ := by
    refine hB.uniq (Sum.elim q v) Φ₁ Ψ P.ball.2.1 (fun g => ?_) (fun i => ?_)
    · rw [h1, hΨ, constantCoeff_subst_of_constantCoeff_eq_zero hc P.constantCoeff_commutationSubst, hA.dbl_move (τ₁ := τ) (τ₂ := B) P.mvτ P.ball.1 g,
        hA.dbl_move (τ₁ := B) (τ₂ := τ) P.ball.1 P.mvτ g]
    · have hT := P.ball.2.2.2.1 i
      simp only [Bool.false_eq_true, if_false, map_one, one_mul] at hT
      rw [h1, hΨ]
      rcases i with a | j
      · simp only [Sum.elim_inl] at hT ⊢
        have hfx : ∀ d, τ (coeff d (B (q a))) = C (coeff d (B (q a))) := fun d => by
          rw [hT, map_add, coeff_C, coeff_X]
          split_ifs <;> simp [P.τq a]
        rw [compExpand_of_right_eq_C B τ (q a) (q a) (P.τq a), compExpand_eq_renameInr_of_fixes_coeffs τ B (q a) hfx, hT]
        unfold renameInl renameInr
        rw [map_add, map_add, rename_C, rename_X, rename_C, rename_X, subst_add hc, subst_C, subst_X hc]
        simp [commutationSubst]
      · simp only [Sum.elim_inr] at hT ⊢
        rw [compExpand_of_right_eq_add_X τ B (v j) (Sum.inr j) hT, subst_add hc, subst_X hc]
        have hrl : subst (commutationSubst (fun j => commutationDefect τ B (v j))) (renameInl (β := Fin m ⊕ Fin e) (τ (v j))) = renameInr (τ (v j)) := by
          unfold renameInl renameInr
          rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc, rename_eq_subst]
          congr 1; funext s
          show subst _ (X (Sum.inl s)) = X (Sum.inr s)
          rw [subst_X hc]; rfl
        rw [hrl]; simp only [commutationSubst, Sum.elim_inr]; unfold commutationDefect; ring
  rw [← h1 f, key, hΨ]

end BallPushData
end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
