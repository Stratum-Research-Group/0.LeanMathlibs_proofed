import Desingularization.SemistableReduction.EquivariantFamilies.AdmissibleHenselSolutions
import Desingularization.HahnEmbedding.NewtonSequence
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MoveChain
open Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

theorem eval₂_aeval_X {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (w : Fin 1 → S)
    (Q : Polynomial R) :
    MvPolynomial.eval₂ φ w (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) Q) = Q.eval₂ φ (w 0) := by
  induction Q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, Polynomial.eval₂_add, hp, hq]
  | monomial m a _ => simp

theorem pderiv_aeval_X {R : Type*} [CommRing R] (Q : Polynomial R) :
    pderiv 0 (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) Q) =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 1) R) (Polynomial.derivative Q) := by
  rw [Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]

def normLtOneIdeal {F : Type*} [NormedField F] [IsUltrametricDist F] (S : Subring F)
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1) : Ideal S where
  carrier := {x | ‖(x : F)‖ < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at *
    exact (mul_le_of_le_one_left (norm_nonneg _) (hS _ c.2)).trans_lt hx

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

theorem isHenselianFunction_apply_mem {R : Type u} [CommRing R] {J : Ideal R} {g : (R →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : Desingularization.HenselianFunctions.IsHenselianFunction J g) (πR : R →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (hπ : Desingularization.HenselianFunctions.IsAdmissible J πR) (hR : ∀ b, πR b ∈ G.admissibleSubring) :
    g πR ∈ G.admissibleSubring := by
  obtain ⟨a, p, z, -, hz⟩ := hg
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p πR hπ
  rw [hz πR hπ y hy]
  exact MvPolynomial.eval₂_mem (fun i _ => hR _) fun l => G.isHenselSolution_mem_admissibleSubring p πR hπ hR y hy l

def residueSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | x ∈ G.admissibleSubring ∧ x.coeff 0 ∈ residueBoundField G.P₀ G.α₀}
  one_mem' := ⟨G.admissibleSubring.one_mem, by rw [realHahnSeries_coeff_zero_one]; exact one_mem _⟩
  zero_mem' := ⟨G.admissibleSubring.zero_mem, by rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero]; exact zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨G.admissibleSubring.add_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun {a b} ha hb => ⟨G.admissibleSubring.mul_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (G.norm_le_one_of_mem ha.1) (G.norm_le_one_of_mem hb.1)]; exact mul_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨G.admissibleSubring.neg_mem ha.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_neg]; exact neg_mem ha.2⟩

theorem mem_residueSubring_iff {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ G.residueSubring ↔ x ∈ G.admissibleSubring ∧ x.coeff 0 ∈ residueBoundField G.P₀ G.α₀ := Iff.rfl

theorem norm_le_one_of_mem_residueSubring {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.residueSubring) : ‖x‖ ≤ 1 := G.norm_le_one_of_mem hx.1

theorem inv_mem_residueSubring {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.residueSubring) (h1 : ‖x‖ = 1) : x⁻¹ ∈ G.residueSubring := by
  refine ⟨G.inv_mem_admissibleSubring hx.1 h1 hx.2, ?_⟩
  have hx0 : x ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hi : ‖x⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  have e : (x⁻¹).coeff 0 * x.coeff 0 = 1 := by
    rw [← Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hi.le h1.le, inv_mul_cancel₀ hx0, realHahnSeries_coeff_zero_one]
  rw [eq_inv_of_mul_eq_one_left e]
  exact (residueBoundField G.P₀ G.α₀).inv_mem hx.2

theorem root_mem_residueSubring {P : Polynomial (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hc : ∀ i, P.coeff i ∈ G.residueSubring) {θ θ₀ : Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hθ₀ : θ₀ ∈ G.residueSubring) (hd : ‖θ - θ₀‖ < 1) (hr : P.eval θ = 0)
    (h1 : ‖P.derivative.eval θ‖ = 1) : θ ∈ G.residueSubring := by
  have hcn : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => G.norm_le_one_of_mem_residueSubring (hc i)
  have hθ₀n := G.norm_le_one_of_mem_residueSubring hθ₀
  have hθn : ‖θ‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (θ - θ₀) θ₀
    rw [sub_add_cancel] at this
    exact this.trans (max_le hd.le hθ₀n)
  have hd₀m : P.derivative.eval θ₀ ∈ G.residueSubring :=
    Desingularization.AbsorbingWords.GenericFamilyEvaluation.eval_mem G.residueSubring (Desingularization.AbsorbingWords.GenericFamilyEvaluation.derivative_coeff_mem G.residueSubring hc) hθ₀
  have hd₀ : ‖P.derivative.eval θ₀‖ = 1 := by
    rw [← h1]
    refine Desingularization.AbsorbingWords.GenericFamilyEvaluation.norm_eq_of_norm_sub_lt ?_
    rw [h1]
    exact (Desingularization.AbsorbingWords.GenericFamilyEvaluation.norm_eval_sub_eval_le (Desingularization.AbsorbingWords.GenericFamilyEvaluation.norm_derivative_coeff_le_one hcn) hθn hθ₀n).trans_lt (by rwa [norm_sub_rev])
  have hu := G.inv_mem_residueSubring hd₀m hd₀
  have hPθ₀ : ‖P.eval θ₀‖ < 1 := by
    have := Desingularization.AbsorbingWords.GenericFamilyEvaluation.norm_eval_sub_eval_le hcn hθn hθ₀n
    rw [hr, sub_zero, norm_sub_rev] at this
    exact this.trans_lt hd
  have hHle : ∀ x ∈ G.admissibleSubring, ‖x‖ ≤ 1 := fun x hx => G.norm_le_one_of_mem hx
  have hHc : ((P.coeffs : Set (Desingularization.AbsorbingWords.RealHahnSeries κ))) ⊆ G.admissibleSubring := fun c hc' => by
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc'
    exact (hc m).1
  set Gh := P.toSubring G.admissibleSubring hHc
  have hGh : ∀ x : G.admissibleSubring, ((Gh.eval x : G.admissibleSubring) : Desingularization.AbsorbingWords.RealHahnSeries κ) = Polynomial.eval (x : Desingularization.AbsorbingWords.RealHahnSeries κ) P := fun x => by
    rw [← Polynomial.map_toSubring P G.admissibleSubring hHc, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := Gh) G.admissibleSubring.subtype x).symm
  have hGh' : ∀ x : G.admissibleSubring, ((Gh.derivative.eval x : G.admissibleSubring) : Desingularization.AbsorbingWords.RealHahnSeries κ) =
      Polynomial.eval (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (Polynomial.derivative P) := fun x => by
    rw [← Polynomial.map_toSubring P G.admissibleSubring hHc, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := Polynomial.derivative Gh) G.admissibleSubring.subtype x).symm
  have hθ₀H : θ₀ ∈ G.admissibleSubring := hθ₀.1
  have hu' : (Polynomial.eval θ₀ (Polynomial.derivative P))⁻¹ ∈ G.admissibleSubring := hu.1
  let p : Desingularization.HenselianFunctions.SquareSystemWithApproxRoot G.admissibleSubring (normLtOneIdeal G.admissibleSubring hHle) :=
    { m := 1
      G := fun _ => Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh
      y₀ := fun _ => ⟨θ₀, hθ₀H⟩
      hG := fun _ => by
        show ‖((aeval (fun _ => (⟨θ₀, hθ₀H⟩ : G.admissibleSubring))
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh) : G.admissibleSubring) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ < 1
        rw [aeval_def, eval₂_aeval_X, Algebra.algebraMap_self, Polynomial.eval₂_id, hGh]
        exact hPθ₀
      hJ := ⟨⟨_, hu'⟩, by
        show ‖((⟨_, hu'⟩ * (Desingularization.HenselianFunctions.jacobian _ _).det - 1 : G.admissibleSubring) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ < 1
        rw [Matrix.det_unique]
        simp only [Desingularization.HenselianFunctions.jacobian, pderiv_aeval_X, Fin.default_eq_zero]
        rw [aeval_def, eval₂_aeval_X, Algebra.algebraMap_self, Polynomial.eval₂_id]
        rw [AddSubgroupClass.coe_sub, Subring.coe_mul, OneMemClass.coe_one]
        rw [hGh', inv_mul_cancel₀ (by intro e; rw [e, norm_zero] at hd₀; exact zero_ne_one hd₀),
          sub_self, norm_zero]
        exact one_pos⟩ }
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal G.admissibleSubring hHle) G.admissibleSubring.subtype := ⟨fun x => hHle _ x.2, fun x hx => hx⟩
  have hsol : p.IsHenselSolution G.admissibleSubring.subtype fun _ => θ := by
    refine ⟨fun _ => ?_, fun _ => hd⟩
    show eval₂ G.admissibleSubring.subtype (fun _ => θ) (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) G.admissibleSubring) Gh) = 0
    rw [eval₂_aeval_X, ← Polynomial.eval_map, Polynomial.map_toSubring]
    exact hr
  have hθH := G.isHenselSolution_mem_admissibleSubring p G.admissibleSubring.subtype hadm (fun b => b.2) _ hsol 0
  exact ⟨hθH, by rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one hd]; exact hθ₀.2⟩

end GaussPointContext

end Desingularization.SemistableReduction.EquivariantActions.MoveChain
