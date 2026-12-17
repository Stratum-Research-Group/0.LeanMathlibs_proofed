import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_adjoinTuple_iff {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {x : Ω} :
    x ∈ adjoinTuple L b ↔ x ∈ adjoin L (Set.range b) := by
  rw [adjoinTuple, ← restrictScalars_adjoin_eq_sup]; rfl

theorem fieldRange_le_adjoinTuple {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple L b →ₐ[k] Ω)
    (Q : L →ₐ[k] Ω) (hQ : ∀ (f : L) (f' : adjoinTuple L b), (f : Ω) = f' → Qb f' = Q f)
    (hb : ∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → Qb f' = b i) : Qb.fieldRange ≤ adjoinTuple Q.fieldRange b := by
  have key : ∀ x (hx : x ∈ adjoin L (Set.range b)) (h' : x ∈ adjoinTuple L b),
      Qb ⟨x, h'⟩ ∈ adjoinTuple Q.fieldRange b := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro h'
      obtain ⟨i, rfl⟩ := hx
      rw [hb i _ rfl]
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple _ b) (subset_adjoin k _ ⟨i, rfl⟩)
    | algebraMap x =>
      intro h'
      rw [hQ x _ rfl]
      exact (le_sup_left : Q.fieldRange ≤ adjoinTuple _ b) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    | add x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x + y, h'⟩ : adjoinTuple L b) = ⟨x, mem_adjoinTuple_iff.2 hx⟩ + ⟨y, mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_add]
      exact add_mem (ihx _) (ihy _)
    | inv x hx ih =>
      intro h'
      have e : (⟨x⁻¹, h'⟩ : adjoinTuple L b) = (⟨x, mem_adjoinTuple_iff.2 hx⟩ : adjoinTuple L b)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem (ih _)
    | mul x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x * y, h'⟩ : adjoinTuple L b) = ⟨x, mem_adjoinTuple_iff.2 hx⟩ * ⟨y, mem_adjoinTuple_iff.2 hy⟩ := rfl
      rw [e, map_mul]
      exact mul_mem (ihx _) (ihy _)
  rintro _ ⟨x, rfl⟩
  exact key x (mem_adjoinTuple_iff.1 x.2) x.2

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGaussTuple_fieldRange_extendedEmbedding (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 := by
  have hle : adjoinTuple Y.Q.fieldRange a ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    sup_le le_sup_right (le_sup_right.trans (le_sup_left.trans le_sup_left))
  exact isGaussTuple_of_le (fieldRange_le_adjoinTuple Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (isGaussTuple_adjoinTuple_swap (isGaussTuple_of_append_left Y.gauss₁) (isGaussTuple_of_le hle Z.gauss))

end MonomialElements
end Desingularization.SemistableReduction.FormalFlows
