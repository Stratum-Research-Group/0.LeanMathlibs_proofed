import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleProductBound
import Desingularization.LogResolution.StableChartRefinement.AppendExponents
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.ThickLocalMonomialization
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.StableTranslationCharts.CoordinateTranslations
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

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

theorem adjoinTuple_adjoinTuple (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]

theorem adjoinTuple_append_adjoinTuple (K₀ : IntermediateField k Ω) {j m s : ℕ} (T : Fin j → Ω) (b : Fin m → Ω) (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append b u) := by
  rw [← adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple (adjoinTuple K₀ T)]

theorem mem_adjoinTuple_of_mem (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {x : Ω} (hx : x ∈ K) : x ∈ adjoinTuple K a :=
  (le_sup_left : K ≤ adjoinTuple K a) hx

theorem apply_mem_adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem adjoinTuple_mono {K K' : IntermediateField k Ω} (h : K ≤ K') {N : ℕ} (a : Fin N → Ω) : adjoinTuple K a ≤ adjoinTuple K' a :=
  sup_le_sup_right h _

theorem adjoinTuple_le {K L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hK : K ≤ L) (ha : ∀ i, a i ∈ L) :
    adjoinTuple K a ≤ L :=
  sup_le hK ((adjoin_le_iff).2 (by rintro _ ⟨i, rfl⟩; exact ha i))

def FamilyFieldCast.castField {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) : AutomorphismFamily κg K' a :=
  ⟨Φ.g, Φ.iso, Φ.apply_param_eq, h ▸ Φ.hens_eq, Φ.linked⟩

@[simp] theorem FamilyFieldCast.castField_toAlgEquiv {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) :
    (FamilyFieldCast.castField h Φ).g = Φ.g := rfl

theorem of_forall_of_full_of_mem {K₀ : IntermediateField k Ω} (hκ : ∀ c ∈ κg, c ∈ K₀) (hF : IsFull (normValuation Ω) K₀)
    (h : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) : HasLocalMonomialization κg (normValuation Ω) K₀ :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_of_hasLocalMonomializationAtThick hκ hF h

theorem semi_of_toAlgEquiv_apply_eq_self {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) {z : Ω} (h : Φ.g z = z) :
    Φ.IsSemiInvariant z :=
  ⟨1, one_mem _, by rw [h, mul_one]⟩

section
variable {L : IntermediateField k Ω}

theorem coeff_zero (A : FormalFlow L) (f : L) : A.coeff 0 f = f := by
  show ((PowerSeries.coeff 0 (A.τ f) : L) : Ω) = f
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

theorem coeff_of_expansion_eq_C (A : FormalFlow L) {f : L} (h : A.τ f = PowerSeries.C f) (e : ℕ) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  show ((PowerSeries.coeff e (A.τ f) : L) : Ω) = _
  rw [h, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem coeffBoundedAtRadius_zero (A : FormalFlow L) : A.NormNonincreasingOnDisc 0 := by
  intro f e
  rcases e with _ | e
  · rw [coeff_zero]; simp
  · simp

theorem coeffBoundedAtRadius_of_le (A : FormalFlow L) {s t : ℝ≥0} (hst : s ≤ t) (h : A.NormNonincreasingOnDisc t) : A.NormNonincreasingOnDisc s := fun f e =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hst e) zero_le).trans (h f e)

theorem radius_le_of_not_coeffBoundedAtRadius (A : FormalFlow L) {t : ℝ≥0} (h : ¬ A.NormNonincreasingOnDisc t) : A.radius ≤ t := by
  refine (min_le_right _ _).trans (csSup_le ⟨0, zero_le, coeffBoundedAtRadius_zero A⟩ fun s hs => ?_)
  by_contra hlt
  push Not at hlt
  exact h (coeffBoundedAtRadius_of_le A hlt.le hs.2)

theorem toAlgEquiv_apply_eq_of_isFlowFamily {N : ℕ} {a : Fin N → Ω} {A : FormalFlow L} {z : Ω} {j : Fin N} {Φ : AutomorphismFamily κg L a}
    (hΦ : IsFlowFamily A z j Φ) {f : L} (hS : (f : Ω) ∈ A.Sg) (hf : A.τ f = PowerSeries.C f) : Φ.g f = f := by
  have h1 := hΦ.1 f hS
  have h2 : HasSum (fun e => A.coeff e f * (z * a j) ^ e) (f : Ω) := by
    have : (fun e => A.coeff e f * (z * a j) ^ e) = fun e => if e = 0 then (f : Ω) else 0 := by
      funext e; rw [coeff_of_expansion_eq_C A hf]; split_ifs with he <;> simp [he]
    rw [this]
    exact hasSum_ite_eq 0 (f : Ω)
  exact h1.unique h2

end
end ChartCast
end Desingularization.LogResolution.PushedBall
