import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RestrictedPointNorm
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isGaussTuple_shiftParams_add_shiftVar (Y : PushedEmbedding X) :
    IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] (Fin.append (Y.s' + Y.c) Y.c)) (Fin.append ![Y.ru] 1) ∧
    IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] (Y.s' + Y.c)) (Fin.append ![Y.ru] 1) := by
  have h3 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append (Fin.append ![Y.u] Y.s') Y.c)
      (Fin.append (Fin.append ![Y.ru] 1) 1) := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.cast_injective (Nat.add_assoc 1 X.e X.e))
    rw [Fin.append_assoc, Fin.append_assoc, append_one_one]
    exact this
  have h4 := isGaussTuple_sup_adjoin_of_append h3
  have h5 : IsGaussTuple (normValuation Ω) (adjoinParams K a).val (Fin.append ![Y.u] Y.s') (Fin.append ![Y.ru] 1) := by
    have := isGaussTuple_comp_of_injective h3 (Fin.castAdd_injective _ X.e)
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have h6 := isGaussTuple_swap h5 h4
  have hc : IsGaussTuple (normValuation Ω) (adjoinParams K a).val Y.c 1 := by
    have := isGaussTuple_comp_of_injective h3 (Fin.natAdd_injective X.e (1 + X.e))
    convert this using 1 <;> funext i <;> simp [Fin.append_right]
  have hcn := (norm_le_norm_eval₂_of_isGaussTuple hc).1
  have hcL : ∀ i, Y.c i ∈ adjoinParams (adjoinParams K a) Y.c := fun i => mem_sup_adjoin_range_self _ Y.c i
  have h7 := isGaussTuple_add h6
    (Fin.append (fun _ => (0 : adjoinParams (adjoinParams K a) Y.c)) (fun i => ⟨Y.c i, hcL i⟩)) (by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simp only [Fin.append_right]
        rw [hcn i])
  have e7 : (fun i => Fin.append ![Y.u] Y.s' i +
      ((Fin.append (fun _ => (0 : adjoinParams (adjoinParams K a) Y.c)) (fun i => ⟨Y.c i, hcL i⟩) i : adjoinParams (adjoinParams K a) Y.c) : Ω)) =
      Fin.append ![Y.u] (Y.s' + Y.c) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp
    · simp
  rw [e7] at h7
  refine ⟨?_, isGaussTuple_of_le (le_sup_left.trans le_sup_left) h7⟩
  have h8 := isGaussTuple_swap hc h7
  have h9 := isGaussTuple_append (isGaussTuple_of_le le_sup_left h7) h8
  rw [Fin.append_assoc, Fin.append_assoc, append_one_one] at h9
  have h10 := isGaussTuple_comp_of_injective h9 (Fin.cast_injective (Nat.add_assoc 1 X.e X.e).symm)
  convert h10 using 1 <;> funext i <;> simp

theorem fieldRange_val_comp_inclusion (Y : PushedEmbedding X) :
    (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω).fieldRange = K := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩; exact f.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

noncomputable def shiftedParameterPoint (Y : PushedEmbedding X) (Q' : adjoinParams K ![Y.u] →ₐ[k] Ω)
    (hQu : Q' (IntermediateField.inclusion le_sup_right ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩) = Y.u)
    (hQe : ∀ (b : chartSubring X.C₃) (f : adjoinParams K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (evalPoint (restrictPoint (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (chartSubring X.C₄))
        fun i => (adjoinParams K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + Y.c) i / Y.u)) b) :
    PushedEmbedding X where
  u := Y.u
  ru := Y.ru
  s' := Y.s' + Y.c
  c := Y.c
  ru_pos := Y.ru_pos
  ru_lt := Y.ru_lt
  ru_gt := Y.ru_gt
  indep := Y.indep
  gauss := (isGaussTuple_shiftParams_add_shiftVar Y).1
  Q := Q'
  Q_u := fun f hf => by
    have : f = IntermediateField.inclusion (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
        ⟨Y.u, subset_adjoin k _ ⟨0, rfl⟩⟩ := Subtype.ext hf
    rw [this]; exact hQu
  Q_eq := fun b f hf => by
    rw [hQe b f hf]
    have hP : (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) = K.val :=
      AlgHom.ext fun _ => rfl
    rw [hP]
    rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
