import Desingularization.SemistableReduction.EquivariantFamilies.NewtonIteration
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} (C : MonomialChart (FormalFlows.normValuation Ω) K)

theorem exists_eq_div (f : K) : ∃ g h : C.R, (f : Ω) = (g : Ω) / h := by
  obtain ⟨B, hB, hR⟩ := C.aff
  obtain ⟨g, hg, h, hh, e⟩ := (hB.2.2 f).1 f.2
  have hBR : ∀ x ∈ B, x ∈ C.R := fun x hx => by
    have : x ∈ (C.R : Set Ω) := by rw [hR]; exact ⟨x, hx, 1, B.one_mem, map_one _, (div_one x).symm⟩
    exact this
  exact ⟨⟨g, hBR g hg⟩, ⟨h, hBR h hh⟩, e⟩

noncomputable def inclusionLocalRing : C.R →+* K where
  toFun f := ⟨f, mem_of_mem_localRing C f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem exists_extension_of_injective (Q : C.R →ₐ[k] Ω) (hQ : Function.Injective Q) :
    ∃ Q' : K →ₐ[k] Ω, ∀ f : C.R, Q' ⟨f, mem_of_mem_localRing C f.2⟩ = Q f := by
  letI : Algebra C.R K := (inclusionLocalRing C).toAlgebra
  have hinj : Function.Injective (algebraMap C.R K) := fun a b h =>
    Subtype.ext (congrArg (fun x : K => (x : Ω)) h)
  haveI : FaithfulSMul C.R K := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing C.R K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨g, h, e⟩ := exists_eq_div C z
    exact ⟨g, h, Subtype.ext (by rw [e]; rfl)⟩
  let L : K →+* Ω := IsFractionRing.lift (K := K) (g := (Q : C.R →+* Ω)) hQ
  have hL : ∀ f : C.R, L ⟨f, mem_of_mem_localRing C f.2⟩ = Q f := fun f =>
    IsFractionRing.lift_algebraMap (K := K) (g := (Q : C.R →+* Ω)) hQ f
  refine ⟨⟨L, fun c => ?_⟩, hL⟩
  have := hL (algebraMap k C.R c)
  rw [AlgHom.commutes] at this
  exact this

end

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem le_of_forall_le_max {x y : ℝ} (hy : 0 ≤ y) (h : ∀ ε > 0, x ≤ max ε y) : x ≤ y := by
  by_contra hxy
  push Not at hxy
  have h1 := h ((x + y) / 2) (by linarith)
  rw [max_eq_left (by linarith)] at h1
  linarith

theorem norm_eq_of_norm_sub_lt_norm {a c : Ω} (h : ‖a - c‖ < ‖c‖) : ‖a‖ = ‖c‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - c) (y := c) h.ne
  rw [sub_add_cancel, max_eq_right h.le] at this
  exact this

def IsGaussPoint (K : IntermediateField k Ω) (u : Ω) (s : ℝ) : Prop :=
  ‖u‖ = s ∧ ∀ q : Polynomial Ω, (∀ i, q.coeff i ∈ K) → ∀ i, ‖q.coeff i‖ * s ^ i ≤ ‖q.eval u‖

theorem isGaussPoint_of_isGaussTuple {K : IntermediateField k Ω} {u : Ω} {r : ℝ≥0}
    (hG : FormalFlows.IsGaussTuple (FormalFlows.normValuation Ω) K.val ![u] (fun _ => r)) : IsGaussPoint K u r := by
  classical
  refine ⟨by have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (hG.1 0); simpa using this, fun q hq i => ?_⟩
  let p : MvPolynomial (Fin 1) K := ∑ l ∈ Finset.range (q.natDegree + 1),
    MvPolynomial.monomial (Finsupp.single 0 l) ⟨q.coeff l, hq l⟩
  have hc : ∀ l, ((p.coeff (Finsupp.single 0 l) : K) : Ω) = q.coeff l := fun l => by
    simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hinj : ∀ a b : ℕ, Finsupp.single (0 : Fin 1) a = Finsupp.single 0 b → a = b :=
      fun a b e => Finsupp.single_injective (0 : Fin 1) e
    by_cases h : l ∈ Finset.range (q.natDegree + 1)
    · rw [Finset.sum_eq_single l (fun b _ hb => by rw [if_neg fun e => hb (hinj _ _ e)])
        (fun h' => absurd h h'), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => by
        rw [if_neg fun e => h (by rw [← hinj b l e]; exact hb)])]
      simp only [Finset.mem_range, not_lt] at h
      rw [ZeroMemClass.coe_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  have he : MvPolynomial.eval₂ (K.val : K →+* Ω) ![u] p = q.eval u := by
    rw [eval_eq_sum_range]
    simp only [p, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_single_index (by simp)]
    rfl
  have h2 := NNReal.coe_le_coe.2 (hG.2 p (Finsupp.single 0 i))
  rw [he] at h2
  push_cast at h2
  simp only [Fin.prod_univ_one, Finsupp.single_eq_same] at h2
  rw [coe_normValuation, coe_normValuation] at h2
  change ‖((p.coeff (Finsupp.single 0 i) : K) : Ω)‖ * _ ≤ _ at h2
  rwa [hc] at h2

theorem norm_eval_le_of_norm_coeff_mul_pow_le {q : Polynomial Ω} {s M : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    (h : ∀ i, ‖q.coeff i‖ * s ^ i ≤ M) {b : Ω} (hb : ‖b‖ ≤ s) : ‖q.eval b‖ ≤ M := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb i) (norm_nonneg _)).trans (h i)

theorem norm_eval_le_norm_eval_of_isGaussPoint {K : IntermediateField k Ω} {u : Ω} {s : ℝ} (hs : 0 ≤ s) (hu : IsGaussPoint K u s)
    {q : Polynomial Ω} (hq : ∀ i, q.coeff i ∈ K) {b : Ω} (hb : ‖b‖ ≤ s) : ‖q.eval b‖ ≤ ‖q.eval u‖ :=
  norm_eval_le_of_norm_coeff_mul_pow_le hs (norm_nonneg _) (hu.2 q hq) hb

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
