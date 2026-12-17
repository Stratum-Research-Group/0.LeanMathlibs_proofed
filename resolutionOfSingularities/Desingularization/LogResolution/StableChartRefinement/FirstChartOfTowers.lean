import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartTowerExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartTower
open Desingularization.LogResolution.PushedBall.DominatingCharts
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_firstChart_forall_exists_chartTower [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hB : IsLargeHahnField k Ω) (hTK : ExistsChartPointTower k Ω) (hHE : LeadingTermTrivialLetterExtends k Ω) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω)
    (K : IntermediateField k Ω) (hV : IsValuedFunctionFieldOverGround κg K) (hE : HasLocalMonomialization κg (normValuation Ω) K) (hF : IsFull (normValuation Ω) K)
    (hPC : CorankPos κg K) {N : ℕ} (a : Fin N → Ω) (ha : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ}
    (FF : Fin n → AutomorphismFamily κg K a) (hG : ∀ t, (FF t).HasGroupLaw) {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1)
    (hℓA : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) {e : ℕ} (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hT : ShiftLetterData k Ω p K a FF Θ Θi)
    (Fx : ∀ {e' : ℕ}, ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e' → Prop)
    (hfix : Fx Θ Θi) (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A) (S₁ : Finset Ω)
    (hS₁ : ∀ ψ ∈ S₁, ψ ∈ K ∧ ψ ≠ 0) (ρ₀ : ℝ≥0) (hρ₀ : 1 < ρ₀) (D : Finset Ω)
    (hD : ∀ d ∈ D, d ∈ K ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1) :
    ∃ (C₁ : ValuationChart (normValuation Ω) K) (ρA : ℝ≥0), C₁.HasMonomialDenominators A ∧ (∀ ψ ∈ S₁, C₁.IsAdaptedMonomial ψ) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
      ∀ S₂ : Finset Ω, (∀ ψ ∈ S₂, ψ ∈ K ∧ ψ ≠ 0) → ∃ X : ChartTower p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : K) : Ω)‖₊ = 1 ∧ (∀ d ∈ D, X.C₂.IsAdaptedMonomial (d / ((X.νA : K) : Ω))) ∧
        1 ≤ X.e ∧ (∀ ψ ∈ S₂, X.C₂.IsAdaptedMonomial ψ) ∧ GroupLawCompatible X ∧ Fx X.Θ X.Θi := by
  classical
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := hB.normValuation_algebraMap_eq_one
  have hO := Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.localMonomializationOneModelDirected_of_isTrivialOn hw
  let G : ∀ t, GroupLawData (FF t) := fun t => (nonempty_groupLawData_of_hasGroupLaw hB hV.1 ha (FF t) (hG t)).some
  let Sc : Finset Ω := (Finset.univ.biUnion fun t => Finset.univ.image fun i => (((G t).c i : K) : Ω)).filter
    (· ≠ 0)
  have hSc : ∀ ψ ∈ S₁ ∪ Sc, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₁ ψ h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨((G t).c i).2, h2⟩
  let θ₀ : ℝ≥0 := Finset.univ.sup fun t => Real.toNNReal (G t).θ
  have hθ₀ : θ₀ < 1 := (Finset.sup_lt_iff one_pos).2 fun t _ => Real.toNNReal_lt_one.2 (G t).θ_lt
  obtain ⟨C₁, X₀, hDen, hSees, hθ₀X, hX₀θ⟩ :=
    hTK κg p hB K hV hE hF hPC N a ha n FF nA ℓA hℓA e Θ Θi ⟨hT⟩ A hA (S₁ ∪ Sc) hSc θ₀ hθ₀
  have hG₁ : C₁.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_hasMonomialDenominators hA hDen
  have hgA : ∀ l, (ℓA l).gr = groundComapSubfield κg K := fun l => by obtain ⟨t, j, h⟩ := hℓA l; exact h.2.2.2
  have hdense := hDV κg hB K hV hE hF hPC
  obtain ⟨r, hrK, hr1, hr2⟩ := hdense θ₀ (min X₀.θ 1) (lt_min hθ₀X hθ₀) (min_le_right _ _)
  have hϖ0 : r ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hr1)
  have hϖ : ∀ t, max (G t).θ 0 ≤ ‖((⟨r, hrK⟩ : K) : Ω)‖ := fun t => by
    rw [← Real.coe_toNNReal']
    have h1 : Real.toNNReal (G t).θ ≤ θ₀ := Finset.le_sup (f := fun t => Real.toNNReal (G t).θ) (Finset.mem_univ t)
    exact_mod_cast (h1.trans hr1.le)
  have hϖX : ‖((⟨r, hrK⟩ : K) : Ω)‖₊ ≤ X₀.θ := hr2.le.trans (min_le_left _ _)
  have hcR : ∀ t i, (((G t).c i : K) : Ω) ∈ C₁.R := fun t i => by
    by_cases h0 : (((G t).c i : K) : Ω) = 0
    · rw [h0]; exact C₁.R.zero_mem
    · refine mem_centerRing_of_isAdaptedMonomial (hSees _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
        ⟨t, Finset.mem_univ _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩, h0⟩))) ?_
      have := (G t).hc i
      exact_mod_cast this
  have hgr : ∀ l, IsLeadingTermTrivial k Ω (ℓA l) := fun l P s hP hs f hf => by
    obtain ⟨t, j, hlet⟩ := hℓA l
    exact hlet.2.1 P s (fun g => hP g) hs f hf
  have hAx := fun l => hHE κg hB K hV hE 1 (ℓA l) (hgr l) (hgA l) hF C₁ hG₁
  choose ρl hρl Hl using hAx
  have hρm : Finset.univ.sup ρl < 1 := (Finset.sup_lt_iff one_pos).2 fun l _ => hρl l
  have hm : max (Finset.univ.sup ρl) (max ρ₀⁻¹ X₀.ρ⁻¹) < 1 :=
    max_lt hρm (max_lt (inv_lt_one_of_one_lt₀ hρ₀) (inv_lt_one_of_one_lt₀ X₀.ρ_gt))
  obtain ⟨rA, hrAK, hrA1, hrA2⟩ := hdense _ 1 hm le_rfl
  have hνA0 : rA ≠ 0 := nnnorm_pos.1 (lt_of_le_of_lt zero_le hrA1)
  have hnA : ‖rA‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 hνA0
  have hsup : Finset.univ.sup ρl < ‖rA‖₊ := lt_of_le_of_lt (le_max_left _ _) hrA1
  have hle₀ : ‖rA‖₊⁻¹ ≤ ρ₀ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans hρ₀) (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hrA1).le
  have hleX : ‖rA‖₊⁻¹ ≤ X₀.ρ :=
    inv_le_of_inv_le₀ (zero_lt_one.trans X₀.ρ_gt) (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hrA1).le
  have hEvA : ∀ l, EventuallyOnCharts κg (fun D : ValuationChart (normValuation Ω) K => D.IsAdaptedMonomial ((⟨rA, hrAK⟩ : K) : Ω) →
      ∃ (hν : (⟨rA, hrAK⟩ : K) ∈ centerSubring D) (T : _), IsHenselianLetterExtension (ℓA l) C₁ D ⟨⟨rA, hrAK⟩, hν⟩ T) := fun l => by
    obtain ⟨C0', h0, h⟩ := Hl l ⟨rA, hrAK⟩
      (lt_of_le_of_lt (Finset.le_sup (f := ρl) (Finset.mem_univ l)) hsup) hrA2
    exact ⟨C0', isCenterOfFiniteType_of_isDominatedBy hG₁ h0, h⟩
  have hone : ‖rA‖₊⁻¹ * ‖rA‖₊ = 1 := inv_mul_cancel₀ hnA
  refine ⟨C₁, ‖rA‖₊⁻¹, hDen, fun ψ hψ => hSees ψ (Finset.mem_union_left _ hψ),
    one_lt_inv_of_lt_one hnA hrA2, hle₀, fun S₂ hS₂ => ?_⟩
  have hS₂' : ∀ ψ ∈ S₂ ∪ D.image (fun d => d / rA), ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    rcases Finset.mem_union.1 hψ with h | h
    · exact hS₂ ψ h
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
      exact ⟨K.div_mem (hD d hd).1 hrAK, div_ne_zero (hD d hd).2.1 hνA0⟩
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chartTower_extending_chartPointTower hB hHE hHenselizationInProductCharts hO hV hE hF hG₁ hgA hdense ha hT G X₀ hX₀θ hcR
    ⟨r, hrK⟩ hϖ0 hϖ hϖX ‖rA‖₊⁻¹ ⟨rA, hrAK⟩ hνA0 hrA2 hleX hone.le hEvA Fx hfix _ hS₂'
  refine ⟨X, h1, h2, ?_, fun d hd => ?_, h4, fun ψ hψ => h5 ψ (Finset.mem_union_left _ hψ), h6, h7⟩
  · rw [h2, h3]
    exact hone
  · rw [h3]
    exact h5 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, rfl⟩))

end ChartTower
end Desingularization.LogResolution.PushedBall
