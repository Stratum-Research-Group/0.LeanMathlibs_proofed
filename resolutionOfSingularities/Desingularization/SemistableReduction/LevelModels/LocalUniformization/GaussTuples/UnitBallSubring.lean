import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.GaussOfRadiusOne
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

variable (Ω) in
def unitBallSubring : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1; rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : Ω)‖ ≤ 1; rw [norm_one]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : Ω)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' {a} ha := by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

def normLtOneIdeal (A : Subring Ω) (hA : ∀ x ∈ A, ‖x‖ ≤ 1) : Ideal A where
  carrier := {x | ‖(x : Ω)‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖((a : Ω) + b)‖ < 1
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)
  zero_mem' := by show ‖((0 : A) : Ω)‖ < 1; simp
  smul_mem' c x hx := by
    show ‖((c : Ω) * x)‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hA _ c.2)) hx

theorem mem_normLtOneIdeal {A : Subring Ω} {hA : ∀ x ∈ A, ‖x‖ ≤ 1} (x : A) : x ∈ normLtOneIdeal A hA ↔ ‖(x : Ω)‖ < 1 :=
  Iff.rfl

theorem ringHom_eval_eq_eval_map {R S : Type*} [CommRing R] [CommRing S] {e : ℕ} (f : R →+* S) (x : Fin e → R)
    (P : MvPolynomial (Fin e) R) : f (eval x P) = eval (fun i => f (x i)) (map f P) := by
  rw [eval_map]
  show f (eval₂ (RingHom.id R) x P) = _
  rw [eval₂_comp_left]; rfl

theorem exists_map_subtype_eq_of_coeff_mem {e : ℕ} (A : Subring Ω) (P : MvPolynomial (Fin e) Ω) (hP : ∀ d, P.coeff d ∈ A) :
    ∃ P₀ : MvPolynomial (Fin e) A, map A.subtype P₀ = P := by
  have h : P ∈ Set.range (map A.subtype) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
    obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, hP d⟩, rfl⟩
  exact h

theorem norm_eval_sub_eval_lt_one {e : ℕ} (P : MvPolynomial (Fin e) Ω) (hP : ∀ d, ‖P.coeff d‖ ≤ 1) (y y' : Fin e → Ω)
    (hy : ∀ i, ‖y i‖ ≤ 1) (hy' : ∀ i, ‖y' i‖ ≤ 1) (hyy : ∀ i, ‖y i - y' i‖ < 1) :
    ‖eval y P - eval y' P‖ < 1 := by
  have hA : ∀ x ∈ unitBallSubring Ω, ‖x‖ ≤ 1 := fun x hx => hx
  obtain ⟨P₀, rfl⟩ := exists_map_subtype_eq_of_coeff_mem (unitBallSubring Ω) P hP
  let y₀ : Fin e → unitBallSubring Ω := fun i => ⟨y i, hy i⟩
  let y₀' : Fin e → unitBallSubring Ω := fun i => ⟨y' i, hy' i⟩
  have e1 := ringHom_eval_eq_eval_map (unitBallSubring Ω).subtype y₀ P₀
  have e2 := ringHom_eval_eq_eval_map (unitBallSubring Ω).subtype y₀' P₀
  have ey : (fun i => (unitBallSubring Ω).subtype (y₀ i)) = y := rfl
  have ey' : (fun i => (unitBallSubring Ω).subtype (y₀' i)) = y' := rfl
  rw [ey] at e1; rw [ey'] at e2
  rw [← e1, ← e2]
  have hq : Ideal.Quotient.mk (normLtOneIdeal (unitBallSubring Ω) hA) (eval y₀ P₀) =
      Ideal.Quotient.mk (normLtOneIdeal (unitBallSubring Ω) hA) (eval y₀' P₀) := by
    rw [ringHom_eval_eq_eval_map, ringHom_eval_eq_eval_map]
    have ef : (fun i => Ideal.Quotient.mk (normLtOneIdeal (unitBallSubring Ω) hA) (y₀ i)) =
        fun i => Ideal.Quotient.mk (normLtOneIdeal (unitBallSubring Ω) hA) (y₀' i) := funext fun i =>
      Ideal.Quotient.eq.2 ((mem_normLtOneIdeal _).2 (by simpa [y₀, y₀'] using hyy i))
    rw [ef]
  have h := (mem_normLtOneIdeal _).1 (Ideal.Quotient.eq.1 hq)
  simpa using h

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne
