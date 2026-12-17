import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitBallValuationComparison
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.FormalFlows

namespace UnitBallMonomials
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

noncomputable def listEvalDiv (C : MonomialChart w K) (μ : Ω) (L : List ((Fin C.r → ℕ) × C.R)) : Ω :=
  (L.map fun q => (q.2 : Ω) * (((evalMonomial (boundaryParam C) q.1 : C.R) : Ω) / μ)).sum

theorem mul_listEvalDiv (C : MonomialChart w K) {μ : Ω} (hμ : μ ≠ 0) :
    ∀ L : List ((Fin C.r → ℕ) × C.R), μ * listEvalDiv C μ L = ((listEval L (boundaryParam C) : C.R) : Ω)
  | [] => by simp [listEvalDiv, listEval]
  | q :: L => by
    have ih := mul_listEvalDiv C hμ L
    simp only [listEvalDiv, listEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih]
    change _ = (q.2 : Ω) * ((evalMonomial (boundaryParam C) q.1 : C.R) : Ω) + _
    congr 1
    field_simp

theorem listEvalDiv_mem (C : MonomialChart w K) (μ : Ω) (S : Subalgebra k Ω) (hC : C.R ≤ S) :
    ∀ L : List ((Fin C.r → ℕ) × C.R), (∀ q ∈ L, ((evalMonomial (boundaryParam C) q.1 : C.R) : Ω) / μ ∈ S) → listEvalDiv C μ L ∈ S
  | [], _ => by simp [listEvalDiv]
  | q :: L, h => by
    simp only [listEvalDiv, List.map_cons, List.sum_cons]
    exact add_mem (mul_mem (hC q.2.2) (h q (by simp))) (listEvalDiv_mem C μ S hC L fun q hq => h q (by simp [hq]))

theorem listEvalDiv_lt_one (C : MonomialChart w K) (μ : Ω) :
    ∀ L : List ((Fin C.r → ℕ) × C.R), (∀ q ∈ L, w (((evalMonomial (boundaryParam C) q.1 : C.R) : Ω) / μ) < 1) →
      w (listEvalDiv C μ L) < 1
  | [], _ => by simp [listEvalDiv]
  | q :: L, h => by
    simp only [listEvalDiv, List.map_cons, List.sum_cons]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (listEvalDiv_lt_one C μ L fun q hq => h q (by simp [hq])))
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one C q.2)) (h q (by simp))

end UnitBallMonomials

open Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials in
theorem existsToricRefinementMonomial_of_existsToricRefinement {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hT : ExistsToricRefinement k Ω w) (hP : ExistsUniquePointOfCoordinates k Ω w) (hRg : ChartIsRegularLocalRing k Ω w) : ExistsToricRefinementMonomial k Ω w := by
  classical
  intro K C s₁ s₂ h₁ h₂
  choose α₀ hd L hdec using fun g : C.R => exists_eq_mul_evalMonomial_add_listEval_boundaryParam C g
  set xΩ : (Fin C.r → ℕ) → Ω := fun α => ((evalMonomial (boundaryParam C) α : C.R) : Ω)
  set μ : C.R → Ω := fun g => xΩ (α₀ g)
  set S : Finset C.R := s₁ ∪ s₂.image Prod.fst
  set Ψ : Finset Ω := S.biUnion (fun g => insert (μ g) ((L g).toFinset.image fun q => xΩ q.1)) ∪
    s₂.image fun p => laurentMonomial C.x p.2
  have hmono_xm : ∀ α, C.IsMonomial (xΩ α) := fun α => ⟨1, one_mem _, map_one w, fun i => (α i : ℤ), by
    simp only [xΩ]; rw [coe_evalMonomial, one_mul]; simp only [evalMonomial, zpow_natCast]; rfl⟩
  have hmono : ∀ ψ ∈ Ψ, C.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with hψ | hψ
    · obtain ⟨g, -, hψ⟩ := Finset.mem_biUnion.1 hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact hmono_xm _
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hψ; exact hmono_xm _
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hψ
      exact ⟨1, one_mem _, map_one w, p.2, by rw [one_mul]; rfl⟩
  obtain ⟨C', hLE, hS, hSd, hx', hxy, hW, hR'⟩ := hT K C Ψ hmono
  have hRR : C.R ≤ C'.R := hLE.1.1
  have hμΨ : ∀ g ∈ S, μ g ∈ Ψ := fun g hg =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_insert_self _ _⟩)
  have hqΨ : ∀ g ∈ S, ∀ q ∈ L g, xΩ q.1 ∈ Ψ := fun g hg q hq =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨q, List.mem_toFinset.2 hq, rfl⟩)⟩)
  have hfac : ∀ g ∈ S, (g : Ω) ≠ 0 → (g : Ω) = μ g * ((hd g : Ω) + listEvalDiv C (μ g) (L g)) ∧
      (hd g : Ω) + listEvalDiv C (μ g) (L g) ∈ C'.R ∧ w (listEvalDiv C (μ g) (L g)) < 1 := by
    intro g hg hg0
    obtain ⟨-, hlt, he⟩ := hdec g hg0
    have hμ0 : μ g ≠ 0 := (w.ne_zero_iff).1 (valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) (α₀ g)).ne'
    have hrat : ∀ q ∈ L g, w (xΩ q.1 / μ g) < 1 := fun q hq => by
      rw [map_div₀]; exact (div_lt_one (valuation_evalMonomial_pos w (boundaryParam C) (monomialCoordinates_ne_zero C) _)).2 (hlt q hq)
    refine ⟨?_, add_mem (hRR (hd g).2) (listEvalDiv_mem C _ C'.R hRR _ fun q hq =>
      (hSd _ (hqΨ g hg q hq) _ (hμΨ g hg)).2.1 (hrat q hq).le), listEvalDiv_lt_one C _ _ hrat⟩
    conv_lhs => rw [he]
    push_cast
    rw [mul_add, mul_listEvalDiv C hμ0, mul_comm]
  refine ⟨C', ⟨hLE, hx', hxy, hW, hR'⟩, ?_, ?_⟩
  · intro g hg
    have hgS : g ∈ S := Finset.mem_union_left _ hg
    have hg0 := (h₁ g hg).1
    obtain ⟨hh, hlt, he⟩ := hdec g hg0
    have hu1 : w (hd g : Ω) = 1 := valuation_eq_one_of_inUnitBall_valuation_eq hw hP hRg C g (α₀ g) (hd g) (L g) hh hlt he (h₁ g hg).2
    obtain ⟨e1, hu, hr⟩ := hfac g hgS hg0
    set u := (hd g : Ω) + listEvalDiv C (μ g) (L g)
    have hwu : w u = 1 := by rw [w.map_add_eq_of_lt_left (by rwa [hu1]), hu1]
    obtain ⟨⟨e, he', hwe, b, hb⟩, -, hfull⟩ := hS _ (hμΨ g hgS)
    refine ⟨⟨u * e, mul_mem hu he', by rw [map_mul, hwu, hwe, one_mul], b, ?_⟩, fun _ => hRR g.2, fun hlt1 => ?_⟩
    · rw [e1, hb]; ring
    · have hμ1 : w (μ g) < 1 := by rwa [e1, map_mul, hwu, mul_one] at hlt1
      have := mul_mem hu (hfull hμ1)
      unfold MonomialChart.IsMultipleOfFullMonomial
      rw [e1, show μ g * u / ∏ i, C'.x i = u * (μ g / ∏ i, C'.x i) by ring]
      exact this
  · intro p hp
    by_cases hf0 : (p.1 : Ω) = 0
    · rw [hf0, zero_div]; exact zero_mem _
    have hfS : p.1 ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    obtain ⟨hh, hlt, he⟩ := hdec p.1 hf0
    have hle := valuation_evalMonomial_le_of_inUnitBall_le hw hP hRg C p.1 (α₀ p.1) (hd p.1) (L p.1) hh hlt he p.2 (h₂ p hp)
    obtain ⟨e1, hu, -⟩ := hfac p.1 hfS hf0
    have hmΨ : laurentMonomial C.x p.2 ∈ Ψ := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hdiv : w (μ p.1 / laurentMonomial C.x p.2) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    have := mul_mem ((hSd _ (hμΨ _ hfS) _ hmΨ).2.1 hdiv) hu
    rw [e1, mul_div_right_comm]
    exact this

end Desingularization.SemistableReduction.FormalFlows
