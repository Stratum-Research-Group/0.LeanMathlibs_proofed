import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.FlatRelations
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ColonIdeals
section
open AddMonoidAlgebra

universe u

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.colon_oddIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K')
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (hcol : ∀ g' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R), h' * (g' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, h' * ((ψ z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hcol _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_oddElements R D φ B ψ hψ x hx)
  | zero => rw [map_zero, Subalgebra.coe_zero, mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add, Subalgebra.coe_add, mul_add]; exact add_mem h1 h2
  | smul c x _ h =>
    rw [smul_eq_mul, map_mul, Subalgebra.coe_mul, mul_left_comm]
    exact Subalgebra.mul_mem _ (ψ c).2 h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_span_traceIdeal_of_colon (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K') (hN : IsNoetherianRing R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hfl : ψ.Flat) (h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hcol : ∀ g' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R), h' * (g' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (g : R) (hg : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) :
    ∃ w ∈ Ideal.span (ψ '' {t : R | t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R}),
      (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = ((ψ g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * h' := by
  classical
  by_cases g0 : (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hψ, g0, map_zero, zero_mul]
    rfl
  have hne : ((ψ g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ≠ 0 := by
    rw [hψ]
    intro h0
    exact g0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap_injective φ (h0.trans (map_zero _).symm))
  have hcolI := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.colon_oddIdeal R D φ B ψ hψ h' hcol
  have hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG := IsNoetherian.noetherian _
  refine hfg.elim fun s hs => ?_
  let G : Option s → R := fun o => o.elim g (fun x => x.1)
  have hGI : ∀ i, G i ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := by
    intro i
    cases i with
    | none => exact Ideal.subset_span hg
    | some x => exact hs ▸ Submodule.subset_span x.2
  let a' : Option s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R := fun i => ⟨h' * (ψ (G i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r), hcolI _ (hGI i)⟩
  have hrel : ∀ i j, ψ (G j) * a' i = ψ (G i) * a' j := by
    intro i j
    apply Subtype.ext
    simp only [a', Subalgebra.coe_mul]
    ring
  have hF := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.flat_linear_relations ψ hfl G a' hrel
  refine hF.elim fun n hn => hn.elim fun M hM => hM.elim fun y hy => ?_
  refine hg.elim fun m hm => ?_
  have hc : (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m ≠ 0 := by
    intro h0
    apply g0
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ m hm.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, h0, single_zero]
  let ginv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (-m) ((g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff m)⁻¹
  have hginv : (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ginv = 1 := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ m hm.1]
    simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component, ginv, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
    rfl
  let hl : Fin n → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := fun l => (M l none : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ginv
  have hcl : ∀ l j, hl l * (G j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = M l j := by
    intro l j
    have e := congrArg Subtype.val (hy.1 l none j)
    simp only [Subalgebra.coe_mul] at e
    calc hl l * (G j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ((G j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * M l none) * ginv := by simp only [hl]; ring
      _ = ((G none : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * M l j) * ginv := by rw [e]
      _ = M l j * ((g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * ginv) := by simp only [G, Option.elim]; ring
      _ = M l j := by rw [hginv, mul_one]
  have hcolR : ∀ l, ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, hl l * (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro l z hz
    rw [← hs] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      have := hcl l (some ⟨x, hx⟩)
      simp only [G, Option.elim] at this
      rw [this]
      exact (M l _).2
    | zero => rw [Subalgebra.coe_zero, mul_zero]; exact zero_mem _
    | add x z _ _ h1 h2 => rw [Subalgebra.coe_add, mul_add]; exact add_mem h1 h2
    | smul c x _ h =>
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
      exact Subalgebra.mul_mem _ c.2 h
  let t : Fin n → R := fun l => ⟨(g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * hl l, by rw [mul_comm]; exact hcolR l g (hGI none)⟩
  have ht : ∀ l, t l ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R := fun l =>
    Ideal.subset_span ⟨g, hg, hl l, fun g'' hg'' => hcolR l g'' (Ideal.subset_span hg''), rfl⟩
  have htg : ∀ l, t l * g = g * M l none := by
    intro l
    apply Subtype.ext
    have := hcl l none
    simp only [G, Option.elim] at this
    simp only [t, Subalgebra.coe_mul]
    rw [mul_assoc, this]
  refine ⟨∑ l, y l * ψ (t l), Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t l, ht l, rfl⟩), ?_⟩
  have key : (∑ l, y l * ψ (t l)) * ψ g = ψ g * a' none := by
    rw [hy.2 none, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, htg, map_mul]
    ring
  have key' := congrArg Subtype.val key
  simp only [Subalgebra.coe_mul, a'] at key'
  refine mul_right_cancel₀ hne ?_
  rw [key']
  simp only [G, Option.elim]
  ring

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ColonIdeals
