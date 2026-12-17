import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParameters
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace GaussBaseField

noncomputable abbrev gaussBaseField (Y : PushedValuationData X) : IntermediateField k Ω :=
  adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange

theorem le_gaussBaseField : K ≤ gaussBaseField Y := (le_adjoinParams _ _).trans ((le_adjoinParams _ _).trans le_sup_left)

theorem fieldRange_embedding_le_gaussBaseField : Y.Q.fieldRange ≤ gaussBaseField Y := le_sup_right

theorem param_mem_gaussBaseField (i : Fin N) : a i ∈ gaussBaseField Y :=
  (le_sup_left : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussBaseField Y)
    (le_adjoinParams _ _ (mem_adjoinParams K a i))

theorem append_distinguishedVar_letterVar_shiftVar_mem_gaussBaseField (j : Fin (1 + (X.e + X.e))) :
    Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈ gaussBaseField Y :=
  (le_sup_left : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussBaseField Y)
    (mem_adjoinParams _ _ j)

theorem distinguishedVar_mem_gaussBaseField : Y.u ∈ gaussBaseField Y := by simpa using append_distinguishedVar_letterVar_shiftVar_mem_gaussBaseField (Y := Y) (Fin.castAdd _ 0)

theorem letterVar_mem_gaussBaseField (i : Fin X.e) : Y.s' i ∈ gaussBaseField Y := by
  simpa using append_distinguishedVar_letterVar_shiftVar_mem_gaussBaseField (Y := Y) (Fin.natAdd 1 (Fin.castAdd _ i))

theorem shiftVar_mem_gaussBaseField (i : Fin X.e) : Y.c i ∈ gaussBaseField Y := by
  have h := append_distinguishedVar_letterVar_shiftVar_mem_gaussBaseField (Y := Y) (Fin.natAdd 1 (Fin.natAdd _ i))
  rwa [Fin.append_right, Fin.append_right] at h

theorem vecCons_distinguishedVar_mem_gaussBaseField (i : Fin 1) : (![Y.u] : Fin 1 → Ω) i ∈ gaussBaseField Y := by
  rw [Fin.fin_one_eq_zero i]; exact distinguishedVar_mem_gaussBaseField

theorem append_param_shiftVar_mem_gaussBaseField (i : Fin (N + X.e)) : Fin.append a Y.c i ∈ gaussBaseField Y := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using param_mem_gaussBaseField (Y := Y) j
  · simpa using shiftVar_mem_gaussBaseField (Y := Y) j

theorem isGaussTuple_gaussVar_of_le_gaussBaseField (Z : LaterGaussExtension Y) {F : IntermediateField k Ω} (hF : F ≤ gaussBaseField Y) :
    IsGaussTuple (normValuation Ω) F.val Z.b Z.r :=
  MonomialElements.isGaussTuple_of_le hF Z.gauss

end GaussBaseField

open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GaussBaseField in
theorem gaussTuplesOfGaussBase : GaussTuplesOfGaussBase (X := X) (Y := Y) := by
  intro Z hK
  have hu_a : IsGaussTuple (normValuation Ω) (adjoinParams K a).val ![Y.u] ![Y.ru] := isGaussTuple_of_append_left Y.gauss
  have ha_u : IsGaussTuple (normValuation Ω) (adjoinParams K ![Y.u]).val a 1 := MonomialElements.isGaussTuple_adjoinParams_swap hK hu_a
  have c1 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1 :=
    MonomialElements.isGaussTuple_adjoinParams_swap ha_u (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le (adjoinParams_le le_gaussBaseField vecCons_distinguishedVar_mem_gaussBaseField) param_mem_gaussBaseField))
  have sc : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) ![Y.u]).val (Fin.append Y.s' Y.c) 1 :=
    AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append (x := ![Y.u]) (ρ := ![Y.ru]) Y.gauss
  have hs' : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) ![Y.u]).val Y.s' 1 := MonomialElements.isGaussTuple_of_append sc
  have c4 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Z.b).val Y.s' 1 :=
    MonomialElements.isGaussTuple_adjoinParams_swap hs' (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le (adjoinParams_le (adjoinParams_le le_gaussBaseField param_mem_gaussBaseField) vecCons_distinguishedVar_mem_gaussBaseField) letterVar_mem_gaussBaseField))
  have hc : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Y.s').val Y.c 1 :=
    AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append (ρ := 1) (σ := 1) (by rw [append_one]; exact sc)
  have hc' : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) a).val Y.c 1 := by
    rw [adjoinParams_comm]; exact MonomialElements.isGaussTuple_of_le (le_adjoinParams _ _) hc
  have ac_u : IsGaussTuple (normValuation Ω) (adjoinParams K ![Y.u]).val (Fin.append a Y.c) 1 := by
    have := CompatibleFamilies.isGaussTuple_append ha_u hc'
    rwa [append_one] at this
  have c5 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 :=
    MonomialElements.isGaussTuple_adjoinParams_swap ac_u (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le (adjoinParams_le le_gaussBaseField vecCons_distinguishedVar_mem_gaussBaseField) append_param_shiftVar_mem_gaussBaseField))
  have c6 : IsGaussTuple (normValuation Ω) (adjoinParams Y.Q.fieldRange Z.b).val (Fin.append a Y.c) 1 :=
    MonomialElements.isGaussTuple_adjoinParams_swap Y.gauss₁ (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le fieldRange_embedding_le_gaussBaseField append_param_shiftVar_mem_gaussBaseField))
  have c3 : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams Y.Q.fieldRange Z.b) a).val Y.c 1 :=
    AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append (ρ := 1) (σ := 1) (by rw [append_one]; exact c6)
  have hu_K : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := MonomialElements.isGaussTuple_of_le (le_adjoinParams K a) hu_a
  have c7 : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    CompatibleFamilies.isGaussTuple_append hu_K (isGaussTuple_gaussVar_of_le_gaussBaseField Z (adjoinParams_le le_gaussBaseField vecCons_distinguishedVar_mem_gaussBaseField))
  rw [fieldRange_extensionEmbedding]
  exact ⟨c1, MonomialElements.isGaussTuple_of_append c6, c3, c4, c5, c6, isGaussTuple_cons_of_append c7⟩

end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
