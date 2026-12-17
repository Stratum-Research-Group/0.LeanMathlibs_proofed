import Desingularization.SemistableReduction.StableCharts.ExtendedEmbedding
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω}

theorem norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 < r) (h : ∀ i ∈ s, ‖f i‖ < r) :
    ‖∑ i ∈ s, f i‖ < r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → Ω) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have h1 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h1
  have h2 := IsUltrametricDist.norm_add_le_max (y - x) x
  rw [sub_add_cancel, norm_sub_rev] at h2
  apply le_antisymm
  · exact h1.trans (max_le h.le le_rfl)
  · rcases le_max_iff.1 h2 with h3 | h3
    · exact absurd h3 (not_le.2 h)
    · exact h3

def evalAt (B : Subalgebra k Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →ₐ[k] Ω :=
  (MvPolynomial.aeval a).restrictScalars k

def evalMapped {B : Subalgebra k Ω} (φ : B →ₐ[k] Ω) (a : Fin N → Ω) : MvPolynomial (Fin N) B →+* Ω :=
  eval₂Hom (φ : B →+* Ω) a

variable {B : Subalgebra k Ω}

theorem evalAt_eq_eval₂ (p : MvPolynomial (Fin N) B) : evalAt B a p = eval₂ (B.val : B →+* Ω) a p := rfl

theorem evalAt_eq_sum (p : MvPolynomial (Fin N) B) :
    evalAt B a p = ∑ d ∈ p.support, ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i := by
  rw [evalAt_eq_eval₂, eval₂_eq]; rfl

theorem evalMapped_eq_sum (φ : B →ₐ[k] Ω) (p : MvPolynomial (Fin N) B) :
    evalMapped φ a p = ∑ d ∈ p.support, φ (p.coeff d) * ∏ i ∈ d.support, a i ^ d i := by
  rw [evalMapped, coe_eval₂Hom, eval₂_eq]; rfl

theorem evalAt_C (b : B) : evalAt B a (C b) = b := by rw [evalAt_eq_eval₂, eval₂_C]; rfl

theorem evalAt_X (i : Fin N) : evalAt B a (X i : MvPolynomial (Fin N) B) = a i := by rw [evalAt_eq_eval₂, eval₂_X]

theorem evalMapped_C (φ : B →ₐ[k] Ω) (b : B) : evalMapped φ a (C b) = φ b := by rw [evalMapped, eval₂Hom_C]; rfl

theorem evalMapped_X (φ : B →ₐ[k] Ω) (i : Fin N) : evalMapped φ a (X i : MvPolynomial (Fin N) B) = a i := by
  rw [evalMapped, eval₂Hom_X']

theorem norm_prod_pow_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (d : Fin N →₀ ℕ) : ‖∏ i ∈ d.support, a i ^ d i‖ = 1 := by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, ha1, one_pow]

theorem norm_coeff_le_norm_evalAt {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (p : MvPolynomial (Fin N) B) (d : Fin N →₀ ℕ) : ‖((p.coeff d : B) : Ω)‖ ≤ ‖evalAt B a p‖ := by
  let ι : B →+* L :=
    { toFun := fun b => ⟨b, hBL b b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := hG.2 (p.map ι) d
  rw [coeff_map, eval₂_map] at h
  have e : ((L.val : L →+* Ω).comp ι) = (B.val : B →+* Ω) := RingHom.ext fun _ => rfl
  rw [e] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  exact h

theorem evalAt_injective {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    {p q : MvPolynomial (Fin N) B} (h : evalAt B a p = evalAt B a q) : p = q := by
  rw [← sub_eq_zero]
  ext d
  have h0 : evalAt B a (p - q) = 0 := by rw [map_sub, h, sub_self]
  have := norm_coeff_le_norm_evalAt hBL hG (p - q) d
  rw [h0, norm_zero] at this
  simpa using norm_le_zero_iff.1 this

theorem norm_evalMapped_sub_evalAt_lt_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalMapped φ a p - evalAt B a p‖ < 1 := by
  rw [evalMapped_eq_sum, evalAt_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [← sub_mul, norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hφ _

theorem norm_evalAt_le_one (ha1 : ∀ i, ‖a i‖ = 1) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (p : MvPolynomial (Fin N) B) :
    ‖evalAt B a p‖ ≤ 1 := by
  rw [evalAt_eq_sum]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_one ha1, mul_one]
  exact hB1 _ (p.coeff d).2

theorem exists_evalAt_eq_of_mem_sup_adjoin {g : Ω} (hg : g ∈ B ⊔ Algebra.adjoin k (Set.range a)) : ∃ p, evalAt B a p = g := by
  have hle : B ⊔ Algebra.adjoin k (Set.range a) ≤ (evalAt B a).range := by
    refine sup_le (fun b hb => ⟨C ⟨b, hb⟩, evalAt_C _⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, evalAt_X i⟩
  exact hle hg

theorem norm_evalMapped_eq_one (ha1 : ∀ i, ‖a i‖ = 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖evalAt B a p‖ = 1) : ‖evalMapped φ a p‖ = 1 := by
  rw [← h]
  exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalMapped_sub_evalAt_lt_one ha1 φ hφ p)

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
