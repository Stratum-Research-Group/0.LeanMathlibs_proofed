import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.StableChartRefinement.AdjoinTupleCenterRing
import Desingularization.LogResolution.StableChartRefinement.AppendExponents
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem isPBasis_coords_gaussVariable_append [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (X : ChartTower p K a FF ℓA) (Y : PushedValuation X) {m : ℕ}
    (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hb : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b r)
    (z : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → adjoinTuple (adjoinTuple K ![Y.u]) b)
    (hz : ∀ i, (z i : Ω) = Sum.elim X.C₁.coords (Fin.cons Y.u b : Fin (m + 1) → Ω) i) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) z := by
  classical
  have hL₀ : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    refine le_sup_right (a := adjoinTuple K a) (subset_adjoin k _ ⟨Fin.castAdd _ 0, ?_⟩)
    simp
  have hu : IsGaussTuple (normValuation Ω) K.val ![Y.u] ![Y.ru] := by
    have h1 := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective (isGaussTuple_of_le le_sup_left Y.gauss) (Fin.castAdd_injective 1 (X.e + X.e))
    convert h1 using 1 <;> funext i <;> simp
  have hG := isGaussTuple_of_isGaussTuple_of_pos (fun i => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]; fin_cases j; simpa using Y.ru_pos
      · rw [Fin.append_right]; exact (hr j).1) (PushedFamilies.isGaussTuple_append hu (isGaussTuple_of_le hL₀ hb))
  have hrange : Set.range (Fin.append ![Y.u] b) = Set.range ![Y.u] ∪ Set.range b := by
    ext x; constructor
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => Or.inl ⟨j, by simp⟩) (fun j => Or.inr ⟨j, by simp⟩) i
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Fin.castAdd m j, by simp⟩
      · exact ⟨Fin.natAdd 1 j, by simp⟩
  have hE : adjoinTuple (adjoinTuple K ![Y.u]) b = K ⊔ adjoin k (Set.range (Fin.append ![Y.u] b)) := by
    rw [hrange, adjoin_union, adjoinTuple, adjoinTuple, sup_assoc]
  refine (LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasisIn_iff_isPBasis _ z).1 (LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasisIn_sup_adjoin_of_isGaussTuple X.C₁ hG hE _ (fun j => (z j).2) (by simp; omega) fun F hF => ⟨fun i => ?_, fun i => ?_⟩)
  · have := hF (Sum.inl i); rwa [hz] at this
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have := hF (Sum.inr 0); rw [hz] at this; fin_cases j; simpa using this
    · have := hF (Sum.inr j.succ); rw [hz] at this; simpa using this

omit [IsUltrametricDist Ω] in
theorem isPBasis_fieldRange_of_isPBasis {q : ℕ} {E : IntermediateField k Ω} (Q : E →ₐ[k] Ω) {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → E}
    (hz : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis q z) (τ : ι → Q.fieldRange) (hτ : ∀ i, (τ i : Ω) = Q (z i)) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis q τ := by
  let e := AlgHom.equivFieldRange Q
  have he : ∀ i, τ i = e (z i) := fun i => Subtype.ext (hτ i)
  intro f
  obtain ⟨c, hc, hu⟩ := hz (e.symm f)
  refine ⟨fun I => e (c I), ?_, fun c' hc' => ?_⟩
  · have := congrArg e hc
    simpa [he] using this
  · have := hu (fun I => e.symm (c' I)) (by
      apply e.injective; rw [e.apply_symm_apply, hc']; simp [he])
    funext I; rw [← this]; simp

theorem card_sum_fin_eq_card_coordinateIndex [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (X : ChartTower p K a FF ℓA) {m : ℕ}
    {L : IntermediateField k Ω} (τ : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → L) (hτ : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) τ)
    (R₁ : ValuationChart (normValuation Ω) L) : Fintype.card (X.C₁.CoordinateIndex ⊕ Fin (m + 1)) = Fintype.card R₁.CoordinateIndex := by
  haveI : CharP L (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap L Ω) _).2 inferInstance
  obtain ⟨b, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) L τ hτ
  obtain ⟨b', -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := ringExpChar Ω) L _ (LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian.isPBasis_coordInField R₁)
  rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b']

end
end JacobianBound
end Desingularization.LogResolution.PushedBall
