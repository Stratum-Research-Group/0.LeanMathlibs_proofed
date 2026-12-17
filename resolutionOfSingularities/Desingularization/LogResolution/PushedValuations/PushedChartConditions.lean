import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
import Desingularization.LogResolution.StableChartRefinement.MonomialDenominatorsTransitivity
import Desingularization.LogResolution.StableChartRefinement.HenselizationOverSeries
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSubtuple
import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement
namespace AppendSingleton
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_append_singleton (u : Ω) {m : ℕ} (b : Fin m → Ω) :
    Set.range (Fin.append ![u] b) = insert u (Set.range b) := by
  rw [Approximation.range_fin_append, Matrix.range_cons_empty, Set.singleton_union]

theorem append_singleton_pos {ru : ℝ≥0} (hru : 0 < ru) {m : ℕ} {r : Fin m → ℝ≥0} (hr : ∀ i, 0 < r i) :
    ∀ i, 0 < Fin.append ![ru] r i := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [Fin.append_left] using hru
  | right j => simpa [Fin.append_left, Fin.append_right] using hr j

end AppendSingleton

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem chartConditionsFromPushedChart_of_familiesExtend (hFamExt : FamiliesExtend k Ω) (hStab : StabilityProperties k Ω) : ChartConditionsFromPushedChart k Ω := by
  intro κg _ _ _ hBig K₀ j T N a n St hS p nA ℓA X Y Z M A A₂ Ψ hGaussTuple hA₂ hA₂c hC₁A hC₁B R₀ hR₀ hxm hSu hSb hSΨ hJ hTor L hL hLeq
  subst hL
  set K := adjoinTuple K₀ T with hKdef
  have hGa : IsGaussTuple (normValuation Ω) K.val a 1 := hS.2.2.2.2.2.2
  have hEssFiniteType : IsSmallFiniteTypeOverGround κg K := hS.2.2.2.1.1
  have hGub : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) :=
    MonomialElements.isGaussTuple_of_le le_sup_right hGaussTuple
  have hpos := AppendSingleton.append_singleton_pos Y.ru_pos (fun i => (Z.r_mem i).1)
  obtain ⟨hGL, hExt, -⟩ := (hFamExt κg hBig K N a hEssFiniteType hGa).1 _ _ _ hpos hGub
  have hGL' : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 := by rw [hLeq]; exact hGL
  have hrng := AppendSingleton.range_append_singleton Y.u Z.b
  have hA₂R : A₂ ≤ R₀.R := le_sup_left.trans hR₀.1
  have hC₂R : X.C₂.R ≤ R₀.R := fun f hf =>
    StabilizingChartTheoremCorankZero.centerLocalization_subset_centerRing R₀ hA₂R (by rw [← hA₂c]; exact hf)
  have hA₂C : A₂ ≤ X.C₂.R := fun f hf => by
    show f ∈ (X.C₂.R : Set Ω); rw [hA₂c]; exact StabilizingChartTheoremCorankZero.subset_centerLocalization A₂ hf
  have hLE : X.C₁.IsDominatedBy X.C₂ := (X.h₂ true).le
  have hmono : ∀ x, X.C₂.IsMonomial x → R₀.IsMonomial x := fun x hx => ValuationChart.IsMonomial.of_le hC₂R hxm hx
  have hden : ∀ B : Subalgebra k Ω, X.C₁.HasMonomialDenominators B →
      R₀.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))) := by
    intro B hB
    rw [hrng]
    exact hasMonomialDenominators_sup_trans X.C₂ R₀ hR₀ hA₂C (hB.of_isDominatedBy hLE) hmono
      (hB.1.trans (hLE.centerRing_le.trans hC₂R))
  have hR₀G : R₀.IsCenterOfFiniteType κg := by
    classical
    have hnorm : ∀ y ∈ (Finset.univ.image (Fin.append ![Y.u] Z.b) : Finset Ω), normValuation Ω y ≤ 1 := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact R₀.valuation_le_one (hR₀.1 ((le_sup_right : Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ A₂ ⊔ _)
        (Algebra.subset_adjoin (by rw [← hrng]; exact ⟨i, rfl⟩))))
    have hAf := hA₂.sup_adjoin hBig.normValuation_algebraMap_eq_one _ hnorm
    have e : ((Finset.univ.image (Fin.append ![Y.u] Z.b) : Finset Ω) : Set Ω) = Set.range (Fin.append ![Y.u] Z.b) := by
      simp
    rw [e] at hAf
    change IsAffineModel κg (normValuation Ω) (adjoinTuple K (Fin.append ![Y.u] Z.b)) _ at hAf
    rw [← hLeq, hrng] at hAf
    exact isCenterOfFiniteType_of_hasMonomialDenominators hAf hR₀
  have hSS : ∀ g : Ω ≃ₐ[k] Ω, (∀ z, ‖g z‖ = ‖z‖) → (∀ i, g (a i) = a i) → IsUniformlyNearId κg g → MapsCenterToHenselization κg R₀ a g →
      IsStableAt κg R₀ a g :=
    fun g hg ha hlk h => ((hStab κg _ R₀ hR₀G N a g hGL' hg ha hlk).1).1 h
  have hKh : ∀ f ∈ adjoinTuple K a, f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := fun f hf => CenterSubalgebra.mem_henselizationOver_of_mem hf
  refine ⟨hden A hC₁A, hSΨ, fun i => ?_, fun l B hB hBc => hden B (hC₁B l B hB hBc), ?_, ?_⟩
  · induction i using Fin.addCases with
    | left j => simpa [Fin.append_left] using hSu
    | right j => simpa [Fin.append_right] using hSb j
  · choose Φ' hΦ' using fun t => hExt (St.family t)
    refine ⟨fun t => ChartCast.FamilyFieldCast.castField hLeq.symm (Φ' t), fun t => ⟨fun f hf => ?_, fun i => (hΦ' t).2.1 i, ?_, (hΦ' t).1⟩⟩
    · exact (hΦ' t).1 f (hKh f (le_sup_left (a := K) hf))
    · refine hSS _ (Φ' t).iso (Φ' t).apply_param_eq (Φ' t).linked (hJ t _ (Φ' t).iso (fun f hf => (hΦ' t).1 f (hKh f hf)) ?_ fun i => ?_)
      · simpa [Fin.append_left] using (hΦ' t).2.1 (Fin.castAdd Z.m 0)
      · simpa [Fin.append_right] using (hΦ' t).2.1 (Fin.natAdd 1 i)
  · rintro Φ i ⟨l, hfix, hmv⟩
    refine hSS _ Φ.iso Φ.apply_param_eq Φ.linked (hTor _ ⟨Φ.iso, Φ.apply_param_eq, hfix, ?_⟩)
    intro y hy
    rw [← hrng] at hy
    obtain ⟨i', rfl⟩ := hy
    rw [hmv i']
    split_ifs
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl rfl

end
end PushedRefinement
end Desingularization.LogResolution.PushedBall
