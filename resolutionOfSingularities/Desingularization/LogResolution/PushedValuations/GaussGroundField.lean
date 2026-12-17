import Desingularization.LogResolution.PushedValuations.ThirdChartBaseAlgHom
import Desingularization.LogResolution.StableChartRefinement.GaussTupleAlgHomExtension
import Desingularization.LogResolution.StableChartRefinement.ExtendedPointFieldRange
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PushedRefinement

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

namespace GaussGroundField

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev gaussGroundField (Y : PushedValuationWithFamilies X) : IntermediateField k Ω :=
  adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange

theorem mem_adjoinTuple (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) (i : Fin m) : b i ∈ adjoinTuple L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ adjoinTuple L b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem gaussVariable_mem_adjoinTuple (Y : PushedValuationWithFamilies X) : Y.u ∈ adjoinTuple K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem adjoinTuple_gaussVariable_le_gaussGroundField (Y : PushedValuationWithFamilies X) : adjoinTuple K ![Y.u] ≤ gaussGroundField Y := by
  have hK : K ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
    (le_sup_left : K ≤ adjoinTuple K a).trans
      (le_sup_left : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
  refine le_trans ?_ (le_sup_left : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussGroundField Y)
  refine sup_le hK ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h := mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at h
  exact h

theorem algHom_apply_eq_embedding_of_coe_eq (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (ψ : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (h1 : ∀ x : adjoinTuple K ![Y.u], ψ (IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) x) = Y.Q x) :
    ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → ψ f' = Y.Q f := by
  intro f f' e
  have h : f' = IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) f :=
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact e.symm)
  rw [h, h1]

theorem algHom_apply_eq_tuple_of_coe_eq {m : ℕ} {L : IntermediateField k Ω} {b : Fin m → Ω} (ψ : adjoinTuple L b →ₐ[k] Ω)
    (h2 : ∀ i, ψ ⟨b i, mem_adjoinTuple _ b i⟩ = b i) :
    ∀ i (f' : adjoinTuple L b), (f' : Ω) = b i → ψ f' = b i := by
  intro i f' e
  have h : f' = ⟨b i, mem_adjoinTuple _ b i⟩ := Subtype.ext e
  rw [h, h2]

theorem exists_extension_embedding_fixing_tuple (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) (gaussGroundField Y).val b r) :
    ∃ Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω,
      (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) := by
  have hG1 : IsGaussTuple (normValuation Ω) (adjoinTuple K ![Y.u]).val b r := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono (adjoinTuple_gaussVariable_le_gaussGroundField Y) hG
  have hG2 : IsGaussTuple (normValuation Ω) Y.Q b r :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_forall_mem
      (fun x => (le_sup_right : Y.Q.fieldRange ≤ gaussGroundField Y) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)) hG
  obtain ⟨ψ, h1, h2, -⟩ := PushedFamilies.exists_algHom_extension_of_isGaussTuple (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b)
    (mem_adjoinTuple _ b) le_rfl hr hG1 hG2
  exact ⟨ψ, algHom_apply_eq_embedding_of_coe_eq Y ψ h1, algHom_apply_eq_tuple_of_coe_eq ψ h2⟩

theorem fieldRange_embedding_le_fieldRange_extension (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) :
    Y.Q.fieldRange ≤ Qb.fieldRange := by
  intro z hz
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2
    ⟨IntermediateField.inclusion (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) b) f,
      hQ f _ (IntermediateField.coe_inclusion _ _).symm⟩

theorem fieldRange_extension_eq_adjoinTuple (Y : PushedValuationWithFamilies X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinTuple (adjoinTuple K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hb : ∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) :
    Qb.fieldRange = adjoinTuple Y.Q.fieldRange b := by
  refine le_antisymm (MonomialElements.fieldRange_le_adjoinTuple Qb Y.Q hQ hb) ?_
  refine sup_le (fieldRange_embedding_le_fieldRange_extension Y Qb hQ) ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact AlgHom.mem_fieldRange.2 ⟨⟨b i, mem_adjoinTuple _ b i⟩, hb i _ rfl⟩

end GaussGroundField

end Desingularization.LogResolution.PushedBall.PushedRefinement
