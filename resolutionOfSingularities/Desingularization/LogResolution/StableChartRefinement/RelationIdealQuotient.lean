import Desingularization.LogResolution.StableChartRefinement.Homogenization
import Desingularization.HenselianFunctions.MonicPowersQuotientFree
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower

section
variable {R : Type u} [CommRing R] {M M' : ℕ}

noncomputable def relationIdeal (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    Ideal (MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :=
  Ideal.span (Set.range fun l => X l ^ q + homogenize μ q (Lo l))

noncomputable def splitVariables : MvPolynomial (Fin (M + M')) R →+* MvPolynomial (Fin M') (MvPolynomial (Fin M) R) :=
  eval₂Hom (C.comp C) (Fin.append (fun i => C (X i)) (fun i => X i))

theorem free_and_finite_quotient_relationIdeal (μ : R) {q : ℕ} (hq : 0 < q) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hdeg : ∀ l, ∀ d ∈ (Lo l).support, d.degree < q) :
    Module.Free (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) ∧
    Module.Finite (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) :=
  Desingularization.HenselianFunctions.quotientByMonicPowersFreeFinite _ M' q (fun l => homogenize μ q (Lo l)) hq fun l => Or.inr (totalDegree_homogenize_lt μ hq (Lo l) (hdeg l))

variable {F : Type u} [NormedField F]

theorem eval₂Hom_comp_splitVariables (π' : R →+* F) (σ : Fin M → F) (σ' : Fin M' → F) :
    (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' : MvPolynomial (Fin M') (MvPolynomial (Fin M) R) →+* F).comp splitVariables =
      Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [splitVariables, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [splitVariables, Desingularization.HenselianFunctions.evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_C, Fin.append_left, Fin.append_right]

theorem eval₂Hom_homogenize_relation_scaled (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R))
    (hd : ∀ l, ∀ d ∈ (Lo l).support, ∀ a ∈ ((Lo l).coeff d).support, a.degree + d.degree ≤ q)
    (π' : R →+* F) (s : Fin M → F) (s' : Fin M' → F) (l : Fin M') :
    eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' fun i => π' μ * s i) (fun i => π' μ * s' i) (X l ^ q + homogenize μ q (Lo l)) =
      π' μ ^ q * (s' l ^ q + eval₂ (Desingularization.HenselianFunctions.evalPoint π' s) s' (Lo l)) := by
  rw [map_add, coe_eval₂Hom, eval₂_homogenize_scaled μ q (Lo l) (hd l) π' s s']
  simp [mul_pow, mul_add]

theorem exists_quotient_relationIdeal_hom_of_eval_eq_zero (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (π' : R →+* F)
    (σ : Fin M → F) (σ' : Fin M' → F) (h : ∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) :
    ∃ χ : (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) →+* F,
      χ.comp (algebraMap (MvPolynomial (Fin M) R) _) = Desingularization.HenselianFunctions.evalPoint π' σ ∧
      χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) = Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  have hle : relationIdeal μ q Lo ≤ RingHom.ker (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ') :=
    Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact h l)
  refine ⟨Ideal.Quotient.lift _ _ fun a ha => (RingHom.mem_ker).1 (hle ha), ?_, ?_⟩
  · apply RingHom.ext; intro a
    show (Ideal.Quotient.lift (relationIdeal μ q Lo) (eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ') fun a ha => (RingHom.mem_ker).1 (hle ha)) (Ideal.Quotient.mk (relationIdeal μ q Lo) (C a)) =
      Desingularization.HenselianFunctions.evalPoint π' σ a
    rw [Ideal.Quotient.lift_mk]
    simp [Desingularization.HenselianFunctions.evalPoint]
  · rw [← RingHom.comp_assoc, Ideal.Quotient.lift_comp_mk, eval₂Hom_comp_splitVariables]

theorem exists_eval_eq_zero_of_quotient_relationIdeal_hom (μ : R) (q : ℕ) (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) (π' : R →+* F)
    (σ : Fin M → F) (χ : (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) →+* F)
    (hχ : χ.comp (algebraMap (MvPolynomial (Fin M) R) _) = Desingularization.HenselianFunctions.evalPoint π' σ) :
    ∃ σ' : Fin M' → F, (∀ l, eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' (X l ^ q + homogenize μ q (Lo l)) = 0) ∧
      χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) = Desingularization.HenselianFunctions.evalPoint π' (Fin.append σ σ') := by
  set σ' : Fin M' → F := fun l => χ (Ideal.Quotient.mk _ (X l))
  have hc : χ.comp (Ideal.Quotient.mk (relationIdeal μ q Lo)) = eval₂Hom (Desingularization.HenselianFunctions.evalPoint π' σ) σ' := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : χ (Ideal.Quotient.mk _ (C a)) = Desingularization.HenselianFunctions.evalPoint π' σ a := congrArg (fun f => f a) hχ
      simpa [Desingularization.HenselianFunctions.evalPoint] using this
    · intro l; simp [σ']
  refine ⟨σ', fun l => ?_, ?_⟩
  · have hm : X l ^ q + homogenize μ q (Lo l) ∈ relationIdeal μ q Lo := Ideal.subset_span ⟨l, rfl⟩
    rw [← hc, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  · rw [← RingHom.comp_assoc, hc, eval₂Hom_comp_splitVariables]

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
