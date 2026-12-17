import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem adjoinParams_le {F M : IntermediateField k Ω} {m : ℕ} {x : Fin m → Ω} (hF : F ≤ M) (hx : ∀ i, x i ∈ M) :
    adjoinParams F x ≤ M :=
  sup_le hF (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact hx i))

theorem mem_adjoinParams (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → Ω) (i : Fin m) : x i ∈ adjoinParams F x :=
  (le_sup_right : adjoin k (Set.range x) ≤ adjoinParams F x) (subset_adjoin k _ ⟨i, rfl⟩)

theorem le_adjoinParams (F : IntermediateField k Ω) {m : ℕ} (x : Fin m → Ω) : F ≤ adjoinParams F x := le_sup_left

theorem adjoinParams_comm (F : IntermediateField k Ω) {s N : ℕ} (v : Fin s → Ω) (a : Fin N → Ω) :
    adjoinParams (adjoinParams F v) a = adjoinParams (adjoinParams F a) v := by
  simp only [adjoinParams]
  rw [sup_assoc, sup_assoc, sup_comm (adjoin k (Set.range v))]

theorem append_one {n m : ℕ} : (Fin.append (1 : Fin n → ℝ≥0) (1 : Fin m → ℝ≥0)) = 1 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem isGaussTuple_comp_cast {L : IntermediateField k Ω} {n n' : ℕ} (h : n = n') {x : Fin n → Ω} {r : Fin n → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val x r) : IsGaussTuple (normValuation Ω) L.val (x ∘ Fin.cast h.symm) (r ∘ Fin.cast h.symm) := by
  subst h
  exact hG

theorem isGaussTuple_of_append_left {F : IntermediateField k Ω} {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    {r : Fin N → ℝ≥0} {r' : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val (Fin.append a c) (Fin.append r r')) : IsGaussTuple (normValuation Ω) F.val a r := by
  refine ⟨fun i => by simpa using hG.1 (Fin.castAdd M i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename (Fin.castAdd M) p) (d.mapDomain (Fin.castAdd M))
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective _ _), MvPolynomial.eval₂_rename] at h
  have e : (Fin.append a c ∘ Fin.castAdd M) = a := by
    funext i
    simp
  rw [e] at h
  have h1 : ∀ i : Fin M, (d.mapDomain (Fin.castAdd M)) (Fin.natAdd N i) = 0 := fun i =>
    Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨j, hj⟩
      have := congrArg Fin.val hj
      simp at this
      omega)
  have hp : ∏ i, (Fin.append r r') i ^ (d.mapDomain (Fin.castAdd M)) i = ∏ i, r i ^ d i := by
    rw [Fin.prod_univ_add]
    simp [Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective _ _), h1]
  rwa [hp] at h

theorem isGaussTuple_cons_of_append {L : IntermediateField k Ω} {m : ℕ} {u : Ω} {b : Fin m → Ω} {ru : ℝ≥0} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append ![u] b) (Fin.append ![ru] r)) :
    IsGaussTuple (normValuation Ω) L.val (Fin.cons u b : Fin (m + 1) → Ω) (Fin.cons ru r) := by
  have h := isGaussTuple_comp_cast (Nat.add_comm 1 m) hG
  rw [Fin.append_left_eq_cons, Fin.append_left_eq_cons] at h
  convert h using 1 <;> funext i <;> simp

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem fieldRange_extensionEmbedding (Z : LaterGaussExtension Y) : Z.Qb.fieldRange = adjoinParams Y.Q.fieldRange Z.b := by
  apply le_antisymm
  · rintro z ⟨y, rfl⟩
    let T : IntermediateField k Ω :=
      (IntermediateField.comap Z.Qb (adjoinParams Y.Q.fieldRange Z.b)).map (adjoinParams (adjoinParams K ![Y.u]) Z.b).val
    have hAdjoinLe : adjoinParams (adjoinParams K ![Y.u]) Z.b ≤ T := by
      refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
      · have hxL : x ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := le_adjoinParams _ _ hx
        refine ⟨⟨x, hxL⟩, ?_, rfl⟩
        show Z.Qb ⟨x, hxL⟩ ∈ adjoinParams Y.Q.fieldRange Z.b
        rw [Z.Qb_Q ⟨x, hx⟩ ⟨x, hxL⟩ rfl]
        exact le_adjoinParams _ _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        refine ⟨⟨Z.b i, mem_adjoinParams _ _ i⟩, ?_, rfl⟩
        show Z.Qb ⟨Z.b i, mem_adjoinParams _ _ i⟩ ∈ adjoinParams Y.Q.fieldRange Z.b
        rw [Z.Qb_b i _ rfl]
        exact mem_adjoinParams _ _ i
    obtain ⟨y', hy', hyy⟩ := hAdjoinLe y.2
    have : y' = y := Subtype.ext hyy
    subst this
    exact hy'
  · refine sup_le ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · rintro _ ⟨f, rfl⟩
      exact ⟨⟨f, le_adjoinParams _ _ f.2⟩, Z.Qb_Q f _ rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨Z.b i, mem_adjoinParams _ _ i⟩, Z.Qb_b i _ rfl⟩

end
end GaussBaseField
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
