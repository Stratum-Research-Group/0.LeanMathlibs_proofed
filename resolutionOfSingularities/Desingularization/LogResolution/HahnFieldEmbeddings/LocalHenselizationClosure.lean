import Desingularization.LogResolution.HahnFieldEmbeddings.BoundaryParameterPreimages
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependenceOfGaussTuple
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.AdditiveWords

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace LocalHenselizationCharts

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_closure_of_mem_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {g : Ω}
    (hg : g ∈ localHenselization κg (normValuation Ω) C.R) : g ∈ closure (L : Set Ω) :=
  LocalHenselization.localHenselization_subset_closure (fun _ hf => NNReal.coe_le_one.2 (C.valuation_le_one hf)) L
    (fun _ hf => MonomialElements.mem_of_mem_centerRing C hf) hg

theorem mem_centerRing_of_mem_closure {L F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (hLF : L ≤ F) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) F.val a 1) (f : centerSubalgebraSupAdjoin C a) (hf : (f : Ω) ∈ closure (F : Set Ω)) : (f : Ω) ∈ C.R := by
  have hGL : IsGaussTuple (normValuation Ω) L.val a 1 := MonomialElements.isGaussTuple_of_le hLF hG
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := (f.2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
  obtain ⟨G, rfl⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a hg
  obtain ⟨H, rfl⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin C.R a hh
  let ψ : C.R →+* F :=
    { toFun := fun x => ⟨x, hLF (MonomialElements.mem_of_mem_centerRing C x.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hψ : (F.val : F →+* Ω).comp ψ = (C.R.val : C.R →+* Ω) := rfl
  have hh1 : ‖MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H‖ = 1 := congrArg NNReal.toReal h1
  have hh0 : MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H ≠ 0 := by
    intro e
    rw [e, norm_zero] at hh1
    exact zero_ne_one hh1
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hh0 (by simp)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hH0
  have hd' : ((H.coeff d : C.R) : Ω) ≠ 0 := fun e => hd (Subtype.ext e)
  have hc : (f : Ω) * (H.coeff d : C.R) - (G.coeff d : C.R) = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨e, he, hfe'⟩ := Metric.mem_closure_iff.1 hf ε hε
    rw [dist_eq_norm] at hfe'
    have h2 := hG.2 (MvPolynomial.C (⟨e, he⟩ : F) * MvPolynomial.map ψ H - MvPolynomial.map ψ G) d
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map, hψ, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map, Finset.prod_eq_one fun i _ => by simp, mul_one] at h2
    have h3 : ‖e * (H.coeff d : C.R) - (G.coeff d : C.R)‖ ≤ ‖e * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H -
        MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a G‖ := NNReal.coe_le_coe.2 h2
    have h4 : e * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H - MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a G =
        -((f - e) * MvPolynomial.eval₂ (C.R.val : C.R →+* Ω) a H) := by
      rw [hfe]; field_simp; ring
    rw [h4, norm_neg, norm_mul, hh1, mul_one] at h3
    have h5 : ‖((f : Ω) - e) * (H.coeff d : C.R)‖ ≤ ‖(f : Ω) - e‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (NNReal.coe_le_one.2 (C.valuation_le_one (H.coeff d).2))
    rw [show (f : Ω) * (H.coeff d : C.R) - (G.coeff d : C.R) =
      (f - e) * (H.coeff d : C.R) + (e * (H.coeff d : C.R) - (G.coeff d : C.R)) by ring, zero_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h5.trans hfe'.le) (h3.trans hfe'.le))
  have hfL : (f : Ω) ∈ L := by
    have e : (f : Ω) = ((G.coeff d : C.R) : Ω) / ((H.coeff d : C.R) : Ω) := by
      rw [eq_div_iff hd']
      exact sub_eq_zero.1 hc
    rw [e]
    exact div_mem (MonomialElements.mem_of_mem_centerRing C (G.coeff d).2) (MonomialElements.mem_of_mem_centerRing C (H.coeff d).2)
  exact MonomialElements.mem_centerRing_of_mem_field C hGL f hfL

end LocalHenselizationCharts

end Desingularization.LogResolution.AdditiveWords
