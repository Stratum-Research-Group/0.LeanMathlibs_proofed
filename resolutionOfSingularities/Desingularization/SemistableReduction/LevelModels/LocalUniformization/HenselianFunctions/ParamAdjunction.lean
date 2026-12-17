import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RegularLogCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TorusInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    Set.range (Fin.append T u) = Set.range T ∪ Set.range u := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp⟩
    · exact ⟨Fin.natAdd j i, by simp⟩

theorem adjoinParams_adjoinParams_eq_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinParams (adjoinParams K₀ T) u = adjoinParams K₀ (Fin.append T u) := by
  simp only [adjoinParams]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]

theorem adjoinParams_adjoinParams_append_assoc (K₀ : IntermediateField k Ω) {j m s : ℕ} (T : Fin j → Ω) (b : Fin m → Ω) (u : Fin s → Ω) :
    adjoinParams (adjoinParams K₀ (Fin.append T b)) u = adjoinParams (adjoinParams K₀ T) (Fin.append b u) := by
  rw [← adjoinParams_adjoinParams_eq_append, adjoinParams_adjoinParams_eq_append (adjoinParams K₀ T)]

theorem mem_adjoinParams_of_mem (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {x : Ω} (hx : x ∈ K) : x ∈ adjoinParams K a :=
  (le_sup_left : K ≤ adjoinParams K a) hx

theorem apply_mem_adjoinParams (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinParams K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem adjoinParams_mono {K K' : IntermediateField k Ω} (h : K ≤ K') {N : ℕ} (a : Fin N → Ω) : adjoinParams K a ≤ adjoinParams K' a :=
  sup_le_sup_right h _

theorem adjoinParams_le {K L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hK : K ≤ L) (ha : ∀ i, a i ∈ L) :
    adjoinParams K a ≤ L :=
  sup_le hK ((adjoin_le_iff).2 (by rintro _ ⟨i, rfl⟩; exact ha i))

def CastFamily.castField {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) : ParameterFamily K' a :=
  ⟨Φ.g, Φ.iso, Φ.map_param, h ▸ Φ.hens_eq⟩

@[simp] theorem CastFamily.castFamily_aut {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) :
    (CastFamily.castField h Φ).g = Φ.g := rfl

theorem extensionProperty_of_forall {K₀ : IntermediateField k Ω} (h : HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀) : HasMonomialLocalUniformization (normValuation Ω) K₀ := by
  have := h K₀.val
  rwa [IntermediateField.fieldRange_val] at this

theorem isSemiInvariant_of_aut_eq {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) {z : Ω} (h : Φ.g z = z) :
    Φ.IsSemiInvariant z :=
  ⟨1, one_mem _, by rw [h, mul_one]⟩

section
variable {L : IntermediateField k Ω}

theorem coeff_zero (A : FormalFlow L) (f : L) : A.coeff 0 f = f := by
  show ((PowerSeries.coeff 0 (A.τ f) : L) : Ω) = f
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

theorem coeff_eq_ite_of_flow_eq_C (A : FormalFlow L) {f : L} (h : A.τ f = PowerSeries.C f) (e : ℕ) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  show ((PowerSeries.coeff e (A.τ f) : L) : Ω) = _
  rw [h, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem isContractiveOnDisc_zero (A : FormalFlow L) : A.IsContractiveOnDisc 0 := by
  intro f e
  rcases e with _ | e
  · rw [coeff_zero]; simp
  · simp

theorem isInvariant_of_le (A : FormalFlow L) {s t : ℝ≥0} (hst : s ≤ t) (h : A.IsContractiveOnDisc t) : A.IsContractiveOnDisc s := fun f e =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hst e) zero_le).trans (h f e)

theorem radius_le_of_not_isContractiveOnDisc (A : FormalFlow L) {t : ℝ≥0} (h : ¬ A.IsContractiveOnDisc t) : A.radius ≤ t := by
  refine (min_le_right _ _).trans (csSup_le ⟨0, zero_le, isContractiveOnDisc_zero A⟩ fun s hs => ?_)
  by_contra hlt
  push Not at hlt
  exact h (isInvariant_of_le A hlt.le hs.2)

theorem aut_apply_eq_self_of_flow_eq_C {N : ℕ} {a : Fin N → Ω} {A : FormalFlow L} {z : Ω} {j : Fin N} {Φ : ParameterFamily L a}
    (hΦ : IsFlowFamily A z j Φ) {f : L} (hS : (f : Ω) ∈ A.Sg) (hf : A.τ f = PowerSeries.C f) : Φ.g f = f := by
  have h1 := hΦ.1 f hS
  have h2 : HasSum (fun e => A.coeff e f * (z * a j) ^ e) (f : Ω) := by
    have : (fun e => A.coeff e f * (z * a j) ^ e) = fun e => if e = 0 then (f : Ω) else 0 := by
      funext e; rw [coeff_eq_ite_of_flow_eq_C A hf]; split_ifs with he <;> simp [he]
    rw [this]
    exact hasSum_ite_eq 0 (f : Ω)
  exact h1.unique h2

end
end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
