import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PolynomialLift
open Polynomial Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension

variable {Kb : Type u} [NormedField Kb] [IsUltrametricDist Kb]

theorem exists_root_hensel [CompleteSpace Kb] {Kc K1 L : Subfield Kb} (h : Kc ≤ K1) (hLc : L ≤ Kc)
    (hK1c : IsClosed (K1 : Set Kb)) (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ y ∈ L, ‖x - y‖ < ε)
    (α : residueField K1) (hαs : IsSeparable (completionResidueField Kc K1 h) α) :
    ∃ (θ : Kb) (hθ : θ ∈ valuationSubring K1), residue K1 ⟨θ, hθ⟩ = α ∧ ∃ g : Kb[X], g.Monic ∧
      (∀ i, g.coeff i ∈ L ∧ ‖g.coeff i‖ ≤ 1) ∧ g.eval θ = 0 ∧ ‖g.derivative.eval θ‖ = 1 := by
  set μ := minpoly (completionResidueField Kc K1 h) α
  have hμ : μ.Monic := minpoly.monic hαs.isIntegral
  obtain ⟨gO, hgm, hgL, hgmap⟩ := exists_lift_polynomial h hLc hdense μ hμ
  set g := gO.map (valuationSubring K1).subtype with hg
  have hgc : ∀ i, g.coeff i = ((gO.coeff i : valuationSubring K1) : Kb) := fun i => by rw [hg, coeff_map]; rfl
  have hg1 : ∀ i, ‖g.coeff i‖ ≤ 1 := fun i => by rw [hgc]; exact (mem_valuationRing_extension.1 (gO.coeff i).2).2
  have hgK : ∀ i, g.coeff i ∈ K1 := fun i => by rw [hgc]; exact (mem_valuationRing_extension.1 (gO.coeff i).2).1
  obtain ⟨t, ht⟩ := residue_surjective K1 α
  have ev : (μ.map (completionResidueField Kc K1 h).subtype).eval α = 0 := by
    rw [eval_map]; exact minpoly.aeval _ _
  have dv : (μ.map (completionResidueField Kc K1 h).subtype).derivative.eval α ≠ 0 := by
    rw [derivative_map, eval_map]
    exact (show μ.Separable from hαs).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have h1 : ‖g.eval (t : Kb)‖ < 1 := by
    rw [hg, eval_sub_mem_valuationRing, ← residue_eq_zero, residue_eval, hgmap, ht, ev]
  have h2 : ‖g.derivative.eval (t : Kb)‖ = 1 := by
    rw [hg, derivative_map, eval_sub_mem_valuationRing]
    refine le_antisymm (mem_valuationRing_extension.1 (gO.derivative.eval t).2).2 (not_lt.1 fun hlt => dv ?_)
    rw [← residue_eq_zero, residue_eval, ← derivative_map, hgmap, ht] at hlt
    exact hlt
  have ht1 := mem_valuationRing_extension.1 t.2
  obtain ⟨θ, hθK, hθ0, hθt, hθd, hθ1⟩ := exists_root_newton K1 hK1c g hg1 hgK t ht1.2 ht1.1
    (by rw [h2]; norm_num; exact h1)
  rw [h2] at hθt hθd
  refine ⟨θ, mem_valuationRing_extension.2 ⟨hθK, hθ1⟩, ?_, g, hgm.map _, fun i => ⟨by rw [hgc]; exact hgL i, hg1 i⟩,
    hθ0, hθd⟩
  rw [← ht, residue_eq]; exact hθt

theorem linearIndependent_lift {Kc K1 : Subfield Kb} (h : Kc ≤ K1) {d : ℕ} (y : Fin d → valuationSubring K1)
    (hli : LinearIndependent (completionResidueField Kc K1 h) fun i => residue K1 (y i)) :
    LinearIndependent Kc fun i => (y i : Kb) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg j
  by_contra hj
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(g i : Kb)‖) ⟨j, Finset.mem_univ _⟩
  have hm0 : (g m : Kb) ≠ 0 := by
    intro h0
    have := hm j (Finset.mem_univ _)
    rw [h0, norm_zero] at this
    exact hj (Subtype.ext (norm_le_zero_iff.1 this))
  set b : Fin d → Kb := fun i => (g i : Kb) / g m
  have hbK : ∀ i, b i ∈ Kc := fun i => Kc.div_mem (g i).2 (g m).2
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    simp only [b, norm_div]
    exact div_le_one_of_le₀ (hm i (Finset.mem_univ _)) (norm_nonneg _)
  have hbO : ∀ i, b i ∈ valuationSubring K1 := fun i => mem_valuationRing_extension.2 ⟨h (hbK i), hb1 i⟩
  have hsum : ∑ i, (⟨b i, hbO i⟩ : valuationSubring K1) * y i = 0 := by
    apply Subtype.ext
    push_cast
    have := congrArg (fun x => x / (g m : Kb)) hg
    simp only [zero_div, Finset.sum_div] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (g i : Kb) / g m * y i = (g i : Kb) * y i / g m
    ring
  have hres := congrArg (residue K1) hsum
  rw [map_sum, map_zero] at hres
  have := hli (fun i => ⟨residue K1 ⟨b i, hbO i⟩, residue_mem_completion h _ (hbK i)⟩) (by
    rw [← hres]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_mul]; rfl) m
  have hbm : b m = 1 := div_self hm0
  have e : residue K1 ⟨b m, hbO m⟩ = 1 := by
    rw [← map_one (residue K1)]; congr 1; exact Subtype.ext hbm
  have := congrArg Subtype.val this
  simp only [ZeroMemClass.coe_zero] at this
  rw [e] at this
  exact one_ne_zero this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UnramifiedExtension
