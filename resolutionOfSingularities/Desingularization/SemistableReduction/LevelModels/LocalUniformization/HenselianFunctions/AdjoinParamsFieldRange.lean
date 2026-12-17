import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_adjoinParams_iff {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {x : Ω} :
    x ∈ adjoinParams L b ↔ x ∈ adjoin L (Set.range b) := by
  rw [adjoinParams, ← restrictScalars_adjoin_eq_sup]; rfl

theorem fieldRange_le_adjoinParams {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} (Qb : adjoinParams L b →ₐ[k] Ω)
    (Q : L →ₐ[k] Ω) (hQ : ∀ (f : L) (f' : adjoinParams L b), (f : Ω) = f' → Qb f' = Q f)
    (hb : ∀ i (f' : adjoinParams L b), (f' : Ω) = b i → Qb f' = b i) : Qb.fieldRange ≤ adjoinParams Q.fieldRange b := by
  have key : ∀ x (hx : x ∈ adjoin L (Set.range b)) (h' : x ∈ adjoinParams L b),
      Qb ⟨x, h'⟩ ∈ adjoinParams Q.fieldRange b := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      intro h'; obtain ⟨i, rfl⟩ := hx
      rw [hb i _ rfl]; exact (le_sup_right : adjoin k _ ≤ adjoinParams _ b) (subset_adjoin k _ ⟨i, rfl⟩)
    | algebraMap x =>
      intro h'; rw [hQ x _ rfl]
      exact (le_sup_left : Q.fieldRange ≤ adjoinParams _ b) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
    | add x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x + y, h'⟩ : adjoinParams L b) = ⟨x, mem_adjoinParams_iff.2 hx⟩ + ⟨y, mem_adjoinParams_iff.2 hy⟩ := rfl
      rw [e, map_add]; exact add_mem (ihx _) (ihy _)
    | inv x hx ih =>
      intro h'
      have e : (⟨x⁻¹, h'⟩ : adjoinParams L b) = (⟨x, mem_adjoinParams_iff.2 hx⟩ : adjoinParams L b)⁻¹ := rfl
      rw [e, map_inv₀]; exact inv_mem (ih _)
    | mul x y hx hy ihx ihy =>
      intro h'
      have e : (⟨x * y, h'⟩ : adjoinParams L b) = ⟨x, mem_adjoinParams_iff.2 hx⟩ * ⟨y, mem_adjoinParams_iff.2 hy⟩ := rfl
      rw [e, map_mul]; exact mul_mem (ihx _) (ihy _)
  rintro _ ⟨x, rfl⟩
  exact key x (mem_adjoinParams_iff.1 x.2) x.2

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isGaussTuple_extensionEmbedding_fieldRange (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1 := by
  have hle : adjoinParams Y.Q.fieldRange a ≤
      adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    sup_le le_sup_right (le_sup_right.trans (le_sup_left.trans le_sup_left))
  exact isGaussTuple_of_le (fieldRange_le_adjoinParams Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (isGaussTuple_adjoinParams_swap (isGaussTuple_of_append Y.gauss₁) (isGaussTuple_of_le hle Z.gauss))

end MonomialElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
