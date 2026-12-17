import Desingularization.SemistableReduction.StableCharts.BaseEmbeddingNorms
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isGaussTuple_parameter_pushVariables_add_extraVariables (Y : PushedEmbedding X) :
    IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] (Fin.append (Y.s' + Y.c) Y.c)) (Fin.append ![Y.ru] 1) ∧
    IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] (Y.s' + Y.c)) (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, append_one_one]
    exact this
  have h4 := isGaussTuple_sup_adjoin_of_append h3
  have h5 : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have h6 := isGaussTuple_sup_adjoin_symm h5 h4
  have hc : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val Y.c 1 := by
    have := isGaussTuple_comp_injective h3 (Fin.natAdd_injective X.e (1 + X.e))
    convert this using 1 <;> funext i <;> simp [Fin.append_right]
  have hcn := (norm_eq_and_norm_coeff_le_of_isGaussTuple hc).1
  have hcL : ∀ i, Y.c i ∈ adjoinTuple (adjoinTuple K a) Y.c := fun i => mem_sup_adjoin_range_self _ Y.c i
  have h7 := isGaussTuple_add_of_norm_le h6
    (Fin.append (fun _ => (0 : adjoinTuple (adjoinTuple K a) Y.c)) (fun i => ⟨Y.c i, hcL i⟩)) (by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simp only [Fin.append_right]
        rw [hcn i])
  have e7 : (fun i => Fin.append ![Y.u] Y.s' i +
      ((Fin.append (fun _ => (0 : adjoinTuple (adjoinTuple K a) Y.c)) (fun i => ⟨Y.c i, hcL i⟩) i : adjoinTuple (adjoinTuple K a) Y.c) : Ω)) =
      Fin.append ![Y.u] (Y.s' + Y.c) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp
  rw [e7] at h7
  refine ⟨?_, isGaussTuple_of_le (le_sup_left.trans le_sup_left) h7⟩
  have h8 := isGaussTuple_sup_adjoin_symm hc h7
  have h9 := isGaussTuple_append (isGaussTuple_of_le le_sup_left h7) h8
  rw [Fin.append_assoc, Fin.append_assoc, append_one_one] at h9
  have h10 := isGaussTuple_comp_injective h9 (Fin.cast_injective (Nat.add_assoc 1 X.e X.e).symm)
  convert h10 using 1 <;> funext i <;> simp

theorem fieldRange_adjoinTuple_val_comp_inclusion_eq (Y : PushedEmbedding X) :
    (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω).fieldRange = K := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩; exact f.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

noncomputable def pqShift (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω)
    (hQu : Q' (IntermediateField.inclusion le_sup_right ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u)
    (hQe : ∀ (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (chartSubring X.C₄))
        fun i => (adjoinTuple K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + Y.c) i / Y.u)) b) :
    PushedEmbedding X where
  u := Y.u
  ru := Y.ru
  s' := Y.s' + Y.c
  c := Y.c
  ru_pos := Y.ru_pos
  ru_lt := Y.ru_lt
  ru_gt := Y.ru_gt
  indep := Y.indep
  gauss := (isGaussTuple_parameter_pushVariables_add_extraVariables Y).1
  Q := Q'
  Q_u := fun f hf => by
    have : f = IntermediateField.inclusion (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
        ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩ := Subtype.ext hf
    rw [this]; exact hQu
  Q_eq := fun b f hf => by
    rw [hQe b f hf]
    have hP : (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) = K.val :=
      AlgHom.ext fun _ => rfl
    rw [hP]
    rfl

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
