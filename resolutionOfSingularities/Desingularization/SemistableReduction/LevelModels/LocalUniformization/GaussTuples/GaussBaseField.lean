import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.RestrictToBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAlgHomExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace GaussBaseField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable abbrev gaussBaseField (Y : PushedValuationData X) : IntermediateField k Ω :=
  adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange

theorem apply_mem_adjoinParams (L : IntermediateField k Ω) {m : ℕ} (b : Fin m → Ω) (i : Fin m) : b i ∈ adjoinParams L b :=
  (le_sup_right : adjoin k (Set.range b) ≤ adjoinParams L b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem var_mem_adjoinParams (Y : PushedValuationData X) : Y.u ∈ adjoinParams K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)

theorem adjoinParams_var_le_gaussBaseField (Y : PushedValuationData X) : adjoinParams K ![Y.u] ≤ gaussBaseField Y := by
  have hK : K ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
    (le_sup_left : K ≤ adjoinParams K a).trans
      (le_sup_left : adjoinParams K a ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
  refine le_trans ?_ (le_sup_left : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ gaussBaseField Y)
  refine sup_le hK ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have := apply_mem_adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ 0)
  rw [Fin.append_left] at this
  exact this

theorem extension_apply_eq_embedding (Y : PushedValuationData X) {m : ℕ} {b : Fin m → Ω} (ψ : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (h1 : ∀ x : adjoinParams K ![Y.u], ψ (IntermediateField.inclusion (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) b) x) = Y.Q x) :
    ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → ψ f' = Y.Q f := by
  intro f f' e
  have : f' = IntermediateField.inclusion (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) b) f :=
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact e.symm)
  rw [this, h1]

theorem extension_apply_eq_param {m : ℕ} {L : IntermediateField k Ω} {b : Fin m → Ω} (ψ : adjoinParams L b →ₐ[k] Ω)
    (h2 : ∀ i, ψ ⟨b i, apply_mem_adjoinParams _ b i⟩ = b i) :
    ∀ i (f' : adjoinParams L b), (f' : Ω) = b i → ψ f' = b i := by
  intro i f' e
  have : f' = ⟨b i, apply_mem_adjoinParams _ b i⟩ := Subtype.ext e
  rw [this, h2]

theorem exists_extension_embedding_eq_on_params (Y : PushedValuationData X) {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) (gaussBaseField Y).val b r) :
    ∃ Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω,
      (∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) ∧
      (∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) := by
  have hG1 : IsGaussTuple (normValuation Ω) (adjoinParams K ![Y.u]).val b r := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_le (adjoinParams_var_le_gaussBaseField Y) hG
  have hG2 : IsGaussTuple (normValuation Ω) Y.Q b r :=
    Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_of_forall_mem
      (fun x => (le_sup_right : Y.Q.fieldRange ≤ gaussBaseField Y) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)) hG
  obtain ⟨ψ, h1, h2, -⟩ := CompatibleFamilies.exists_algHom_extend_of_isGaussTuple (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) b)
    (apply_mem_adjoinParams _ b) le_rfl hr hG1 hG2
  exact ⟨ψ, extension_apply_eq_embedding Y ψ h1, extension_apply_eq_param ψ h2⟩

theorem fieldRange_embedding_le_extension (Y : PushedValuationData X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f) :
    Y.Q.fieldRange ≤ Qb.fieldRange := by
  intro z hz
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2
    ⟨IntermediateField.inclusion (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) b) f,
      hQ f _ (IntermediateField.coe_inclusion _ _).symm⟩

theorem fieldRange_extension_eq (Y : PushedValuationData X) {m : ℕ} {b : Fin m → Ω} (Qb : adjoinParams (adjoinParams K ![Y.u]) b →ₐ[k] Ω)
    (hQ : ∀ (f : adjoinParams K ![Y.u]) (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f : Ω) = f' → Qb f' = Y.Q f)
    (hb : ∀ i (f' : adjoinParams (adjoinParams K ![Y.u]) b), (f' : Ω) = b i → Qb f' = b i) :
    Qb.fieldRange = adjoinParams Y.Q.fieldRange b := by
  refine le_antisymm (MonomialElements.fieldRange_le_adjoinParams Qb Y.Q hQ hb) ?_
  refine sup_le (fieldRange_embedding_le_extension Y Qb hQ) ?_
  rw [adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact AlgHom.mem_fieldRange.2 ⟨⟨b i, apply_mem_adjoinParams _ b i⟩, hb i _ rfl⟩

end GaussBaseField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
