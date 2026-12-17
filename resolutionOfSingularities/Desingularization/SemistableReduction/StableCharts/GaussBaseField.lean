import Desingularization.SemistableReduction.StableCharts.GaussTupleAdjoin
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

namespace GaussBaseField

noncomputable abbrev gaussBaseField (Y : PushedValuation X) : IntermediateField k Ω :=
  adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange

theorem base_le_gaussBaseField : K ≤ gaussBaseField Y := (le_adjoinTuple _ _).trans ((le_adjoinTuple _ _).trans le_sup_left)

theorem fieldRange_embedding_le_gaussBaseField : Y.Q.fieldRange ≤ gaussBaseField Y := le_sup_right

theorem tuple_mem_gaussBaseField (i : Fin N) : a i ∈ gaussBaseField Y :=
  (le_sup_left : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussBaseField Y)
    (le_adjoinTuple _ _ (mem_adjoinTuple K a i))

theorem append_parameter_pushVariables_mem_gaussBaseField (j : Fin (1 + (X.e + X.e))) :
    Fin.append ![Y.u] (Fin.append Y.s' Y.c) j ∈ gaussBaseField Y :=
  (le_sup_left : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussBaseField Y)
    (mem_adjoinTuple _ _ j)

theorem parameter_mem_gaussBaseField : Y.u ∈ gaussBaseField Y := by simpa using append_parameter_pushVariables_mem_gaussBaseField (Y := Y) (Fin.castAdd _ 0)

theorem pushVariables_mem_gaussBaseField (i : Fin X.e) : Y.s' i ∈ gaussBaseField Y := by
  simpa using append_parameter_pushVariables_mem_gaussBaseField (Y := Y) (Fin.natAdd 1 (Fin.castAdd _ i))

theorem translationVariables_mem_gaussBaseField (i : Fin X.e) : Y.c i ∈ gaussBaseField Y := by
  have h := append_parameter_pushVariables_mem_gaussBaseField (Y := Y) (Fin.natAdd 1 (Fin.natAdd _ i))
  rwa [Fin.append_right, Fin.append_right] at h

theorem vecCons_parameter_mem_gaussBaseField (i : Fin 1) : (![Y.u] : Fin 1 → Ω) i ∈ gaussBaseField Y := by
  rw [Fin.fin_one_eq_zero i]; exact parameter_mem_gaussBaseField

theorem append_translationVariables_mem_gaussBaseField (i : Fin (N + X.e)) : Fin.append a Y.c i ∈ gaussBaseField Y := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using tuple_mem_gaussBaseField (Y := Y) j
  · simpa using translationVariables_mem_gaussBaseField (Y := Y) j

theorem isGaussTuple_gaussVariables_of_le_gaussBaseField (Z : LaterGaussExtension Y) {F : IntermediateField k Ω} (hF : F ≤ gaussBaseField Y) :
    IsGaussTuple (normValuation Ω) F.val Z.b Z.r :=
  MonomialElements.isGaussTuple_of_le hF Z.gauss

end GaussBaseField

open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GaussBaseField in
theorem isGaussTuples : IsGaussTuples (X := X) (Y := Y) := by
  intro Z hK
  have hu_a : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := isGaussTuple_of_append_left Y.gauss
  have ha_u : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val a 1 := MonomialElements.isGaussTuple_adjoinTuple_swap hK hu_a
  have c1 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 :=
    MonomialElements.isGaussTuple_adjoinTuple_swap ha_u (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le (adjoinTuple_le base_le_gaussBaseField vecCons_parameter_mem_gaussBaseField) tuple_mem_gaussBaseField))
  have sc : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val (Fin.append Y.s' Y.c) 1 :=
    EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append (x := ![Y.u]) (ρ := ![Y.ru]) Y.gauss
  have hs' : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val Y.s' 1 := MonomialElements.isGaussTuple_of_append_left sc
  have c4 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b).val Y.s' 1 :=
    MonomialElements.isGaussTuple_adjoinTuple_swap hs' (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le (adjoinTuple_le (adjoinTuple_le base_le_gaussBaseField tuple_mem_gaussBaseField) vecCons_parameter_mem_gaussBaseField) pushVariables_mem_gaussBaseField))
  have hc : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Y.s').val Y.c 1 :=
    EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append (ρ := 1) (σ := 1) (by rw [append_one]; exact sc)
  have hc' : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) a).val Y.c 1 := by
    rw [adjoinTuple_comm]; exact MonomialElements.isGaussTuple_of_le (le_adjoinTuple _ _) hc
  have ac_u : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val (Fin.append a Y.c) 1 := by
    have := ProductChartPushforward.isGaussTuple_append ha_u hc'
    rwa [append_one] at this
  have c5 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1 :=
    MonomialElements.isGaussTuple_adjoinTuple_swap ac_u (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le (adjoinTuple_le base_le_gaussBaseField vecCons_parameter_mem_gaussBaseField) append_translationVariables_mem_gaussBaseField))
  have c6 : IsGaussTuple (normValuation Ω) (adjoinTuple Y.Q.fieldRange Z.b).val (Fin.append a Y.c) 1 :=
    MonomialElements.isGaussTuple_adjoinTuple_swap Y.gauss₁ (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le fieldRange_embedding_le_gaussBaseField append_translationVariables_mem_gaussBaseField))
  have c3 : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple Y.Q.fieldRange Z.b) a).val Y.c 1 :=
    EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append (ρ := 1) (σ := 1) (by rw [append_one]; exact c6)
  have hu_K : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := MonomialElements.isGaussTuple_of_le (le_adjoinTuple K a) hu_a
  have c7 : IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    ProductChartPushforward.isGaussTuple_append hu_K (isGaussTuple_gaussVariables_of_le_gaussBaseField Z (adjoinTuple_le base_le_gaussBaseField vecCons_parameter_mem_gaussBaseField))
  rw [fieldRange_extendedEmbedding]
  exact ⟨c1, MonomialElements.isGaussTuple_of_append_left c6, c3, c4, c5, c6, isGaussTuple_cons_of_append c7⟩

end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
