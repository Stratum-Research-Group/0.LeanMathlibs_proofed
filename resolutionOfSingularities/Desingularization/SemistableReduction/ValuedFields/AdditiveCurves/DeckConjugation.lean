import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckGeneratorIntegrals
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma eval_comp_eval {τ : Fin j → series j Q} (hτ : unitIntervalSet τ) {a : Fin j → Q} (ha : IsInDomain a)
    {f : series j Q} (hf : IsBounded f) : evalAt a (comparison τ f) = evalAt (eval τ a) f := evalAt_comp hτ ha hf

lemma mem_of_eval {τ : Fin j → series j Q} (hτ : unitIntervalSet τ) {a : Fin j → Q} (ha : IsInDomain a) : IsInDomain (eval τ a) :=
  eval_mem_domain hτ ha

lemma hasBoundedCoeffs_comp {τ : Fin j → series j Q} (hτ : unitIntervalSet τ) {f : series j Q} (hf : IsBounded f) :
    IsBounded (comparison τ f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := exists_admissible hτ (a := 0) (fun m => by simp)
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_comp hA h0 h1.le hf

lemma dist_smul_le {δ : Fin j → series j Q} (hδ : unitIntervalSet δ) {ρ : ℝ} (hdisp : ∀ m, supNorm (δ m - X m) ≤ ρ)
    {z : Fin j → Q} (hz : IsInDomain z) (m : Fin j) : ‖eval δ z m - z m‖ ≤ ρ := by
  have h := norm_eval_le (fun l => (hz l).le) _ (hasBoundedCoeffs_sub (hδ.isBounded m) (hasBoundedCoeffs_X m))
  rw [eval_sub hz (hδ.isBounded m) (hasBoundedCoeffs_X m), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X] at h
  exact h.trans (hdisp m)

lemma smul_inv_mem {τ : Fin j → series j Q} (hτ : IsAutomorphism τ) :
    ∃ τi : Fin j → series j Q, IsAutomorphism τi ∧ (∀ x, IsInDomain x → eval τi (eval τ x) = x) ∧
      ∀ x, IsInDomain x → eval τ (eval τi x) = x := by
  obtain ⟨τi, hτi, h1, h2⟩ := isAutomorphism_inv hτ
  refine ⟨τi, hτi, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← eval_comp (unitIntegral_of_isAutomorphism hτ) (unitIntegral_of_isAutomorphism hτi) hx]; simp only [h1]; exact eval_X
  · rw [← eval_comp (unitIntegral_of_isAutomorphism hτi) (unitIntegral_of_isAutomorphism hτ) hx]; simp only [h2]; exact eval_X

variable {k : Type u} [Field k] [Algebra k Q] (hQ : LargeAction k Q)
  (g : Q ≃+* Q) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j Q} (hτ : IsAutomorphism τ)
  {β β' : Fin j → series j Q} (hβ : ∀ m, IsBounded (β m)) (hβ' : ∀ m, IsBounded (β' m))
  (hconj : ∀ m, comparison τ (β' m) = map (g : Q →+* Q) (β m))
include hg hτ hβ hβ' hconj

lemma conj_pow {w : Fin j → Q} (hw : IsInDomain w) (m : Fin j) :
    evalAt (eval τ w) (β' m) = g (evalAt (fun l => g.symm (w l)) (β m)) := by
  rw [← eval_comp_eval (unitIntegral_of_isAutomorphism hτ) hw (hβ' m), hconj, evalAt_map_g g hg hw (hβ m)]

include hQ

theorem conj_mem {δ' : Fin j → series j Q} (hδ' : unitIntervalSet δ') (hd' : ∀ m, comparison δ' (β' m) = β' m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, supNorm (δ' m - X m) ≤ ρ) :
    ∃ κ : Fin j → series j Q, unitIntervalSet κ ∧ (∀ m, comparison κ (β m) = β m) ∧ (∀ m, supNorm (κ m - X m) ≤ ρ) ∧
      ∀ m, comparison τ (δ' m) = comparison (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := smul_inv_mem hτ
  have hτ1 := unitIntegral_of_isAutomorphism hτ
  have hτi1 := unitIntegral_of_isAutomorphism hτi
  have hgs := g_spec g hg
  set G : Fin j → series j Q := fun a => comparison τ (δ' a) with hGdef
  have hG : unitIntervalSet G := integral_comp hτ1 hδ'
  set F : Fin j → series j Q := fun m => comparison G (τi m) with hFdef
  have hF : unitIntervalSet F := integral_comp hG hτi1
  set κ : Fin j → series j Q := fun m => map (g.symm : Q →+* Q) (F m) with hκdef
  have hκ : unitIntervalSet κ := unitIntegral_map _ hgs hF
  have evF : ∀ y, IsInDomain y → eval F y = eval τi (eval δ' (eval τ y)) := fun y hy => by
    rw [eval_comp hG hτi1 hy, eval_comp hτ1 hδ' hy]
  have key : ∀ x, IsInDomain x → (fun m => g (eval κ x m)) = eval τi (eval δ' (eval τ fun l => g (x l))) :=
    fun x hx => by
      have h1 := eval_map_g g.symm hgs hF hx
      rw [← evF _ (g_mem_domain g hg hx)]
      funext m
      have h2 := congrFun h1 m
      simp only [RingEquiv.symm_symm] at h2
      show g (eval (fun a => map (g.symm : Q →+* Q) (F a)) x m) = _
      rw [h2, RingEquiv.apply_symm_apply]
  have hgx : ∀ x : Fin j → Q, IsInDomain x → IsInDomain fun l => g (x l) := fun x hx => g_mem_domain g hg hx
  refine ⟨κ, hκ, fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine eq_of_eval_eq hQ (hasBoundedCoeffs_comp hκ (hβ m)) (hβ m) fun x hx => ?_
    rw [eval_comp_eval hκ hx (hβ m)]
    apply g.injective
    have hw := g_mem_domain g hg (mem_of_eval hκ hx)
    have e1 := conj_pow g hg hτ hβ hβ' hconj hw m
    simp only [RingEquiv.symm_apply_apply] at e1
    rw [← e1, key x hx, hr _ (mem_of_eval hδ' (mem_of_eval hτ1 (hgx x hx)))]
    rw [← eval_comp_eval hδ' (mem_of_eval hτ1 (hgx x hx)) (hβ' m), hd' m,
      conj_pow g hg hτ hβ hβ' hconj (hgx x hx) m]
    simp
  · refine supNorm_le_of_eval_le hQ (hasBoundedCoeffs_sub (hκ.isBounded m) (hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [eval_sub hx (hκ.isBounded m) (hasBoundedCoeffs_X m), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X, ← hg, map_sub]
    have e1 := congrFun (key x hx) m
    rw [show g (evalAt x (κ m)) = g (eval κ x m) from rfl, e1]
    set z := eval τ fun l => g (x l) with hz
    have hzD : IsInDomain z := mem_of_eval hτ1 (hgx x hx)
    have e2 : (fun l => g (x l)) = eval τi z := (hl _ (hgx x hx)).symm
    rw [show g (x m) = (fun l => g (x l)) m from rfl, e2]
    exact automorphism_norm_le hτi1 hzD (mem_of_eval hδ' hzD) hρ0 (dist_smul_le hδ' hdisp hzD) m
  · refine eq_of_eval_eq hQ (hasBoundedCoeffs_comp hτ1 (hδ'.isBounded m))
      (hasBoundedCoeffs_comp (integral_map g hg hκ) (hτ1.isBounded m)) fun x hx => ?_
    rw [eval_comp_eval hτ1 hx (hδ'.isBounded m), eval_comp_eval (integral_map g hg hκ) hx (hτ1.isBounded m)]
    have e1 := eval_map_g g hg hκ hx
    have e2 := key _ (mem_of_mem_generators g hg hx)
    simp only [RingEquiv.apply_symm_apply] at e2
    have : eval (fun a => map (g : Q →+* Q) (κ a)) x = eval τi (eval δ' (eval τ x)) := by
      rw [e1, ← e2]
    rw [this]
    show eval δ' (eval τ x) m = eval τ (eval τi (eval δ' (eval τ x))) m
    rw [hr _ (mem_of_eval hδ' (mem_of_eval hτ1 hx))]

theorem conj_eq {κ : Fin j → series j Q} (hκ : unitIntervalSet κ) (hd : ∀ m, comparison κ (β m) = β m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hdisp : ∀ m, supNorm (κ m - X m) ≤ ρ) :
    ∃ δ' : Fin j → series j Q, unitIntervalSet δ' ∧ (∀ m, comparison δ' (β' m) = β' m) ∧
      (∀ m, supNorm (δ' m - X m) ≤ ρ) ∧
      ∀ m, comparison τ (δ' m) = comparison (fun a => map (g : Q →+* Q) (κ a)) (τ m) := by
  obtain ⟨τi, hτi, hl, hr⟩ := smul_inv_mem hτ
  have hτ1 := unitIntegral_of_isAutomorphism hτ
  have hτi1 := unitIntegral_of_isAutomorphism hτi
  have hgs := g_spec g hg
  set gκ : Fin j → series j Q := fun a => map (g : Q →+* Q) (κ a) with hgκ
  have hgκ1 : unitIntervalSet gκ := integral_map g hg hκ
  set G : Fin j → series j Q := fun a => comparison τi (gκ a) with hGdef
  have hG : unitIntervalSet G := integral_comp hτi1 hgκ1
  set δ' : Fin j → series j Q := fun m => comparison G (τ m) with hδdef
  have hδ' : unitIntervalSet δ' := integral_comp hG hτ1
  have evδ : ∀ x, IsInDomain x → eval δ' x = eval τ (eval gκ (eval τi x)) := fun x hx => by
    rw [eval_comp hG hτ1 hx, eval_comp hτi1 hgκ1 hx]
  have evgκ : ∀ y, IsInDomain y → eval gκ y = fun m => g (eval κ (fun l => g.symm (y l)) m) :=
    fun y hy => eval_map_g g hg hκ hy
  refine ⟨δ', hδ', fun m => ?_, fun m => ?_, fun m => ?_⟩
  · refine eq_of_eval_eq hQ (hasBoundedCoeffs_comp hδ' (hβ' m)) (hβ' m) fun x hx => ?_
    have hy : IsInDomain (eval τi x) := mem_of_eval hτi1 hx
    have hu : IsInDomain fun l => g.symm (eval τi x l) := mem_of_mem_generators g hg hy
    have hw : IsInDomain (eval gκ (eval τi x)) := mem_of_eval hgκ1 hy
    rw [eval_comp_eval hδ' hx (hβ' m), evδ x hx, conj_pow g hg hτ hβ hβ' hconj hw m, evgκ _ hy]
    simp only [RingEquiv.symm_apply_apply]
    rw [← eval_comp_eval hκ hu (hβ m), hd m]
    conv_rhs => rw [← hr x hx]
    rw [conj_pow g hg hτ hβ hβ' hconj hy m]
  · refine supNorm_le_of_eval_le hQ (hasBoundedCoeffs_sub (hδ'.isBounded m) (hasBoundedCoeffs_X m)) fun x hx => ?_
    rw [eval_sub hx (hδ'.isBounded m) (hasBoundedCoeffs_X m), Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.eval_X]
    have hy : IsInDomain (eval τi x) := mem_of_eval hτi1 hx
    have hw : IsInDomain (eval gκ (eval τi x)) := mem_of_eval hgκ1 hy
    rw [show evalAt x (δ' m) = eval δ' x m from rfl, evδ x hx]
    conv_lhs => rw [show x m = eval τ (eval τi x) m from (congrFun (hr x hx) m).symm]
    refine automorphism_norm_le hτ1 hy hw hρ0 (fun l => ?_) m
    rw [evgκ _ hy]
    have hu : IsInDomain fun l => g.symm (eval τi x l) := mem_of_mem_generators g hg hy
    have := dist_smul_le hκ hdisp hu l
    rw [← hg, map_sub, RingEquiv.apply_symm_apply] at this
    exact this
  · refine eq_of_eval_eq hQ (hasBoundedCoeffs_comp hτ1 (hδ'.isBounded m))
      (hasBoundedCoeffs_comp hgκ1 (hτ1.isBounded m)) fun x hx => ?_
    rw [eval_comp_eval hτ1 hx (hδ'.isBounded m), eval_comp_eval hgκ1 hx (hτ1.isBounded m)]
    show eval δ' (eval τ x) m = eval τ (eval gκ x) m
    rw [evδ _ (mem_of_eval hτ1 hx), hl x hx]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
