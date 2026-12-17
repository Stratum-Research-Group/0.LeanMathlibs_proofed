import Desingularization.SemistableReduction.StableCharts.MonomialChartDenominators
import Desingularization.SemistableReduction.StableCharts.GaussTupleEvaluation
import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

noncomputable def restrictAdjoinEmptyOntoRange (Y : PushedEmbedding X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) →ₐ[k] (restrictAdjoinEmpty Y).fieldRange :=
  (restrictAdjoinEmpty Y).codRestrict (restrictAdjoinEmpty Y).fieldRange.toSubalgebra (fun z => AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)

theorem coe_restrictAdjoinEmptyOntoRange_apply (Y : PushedEmbedding X) (z : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) : ((restrictAdjoinEmptyOntoRange Y z : (restrictAdjoinEmpty Y).fieldRange) : Ω) = restrictAdjoinEmpty Y z :=
  rfl

theorem algHom_ext_fieldRange_restrictAdjoinEmpty (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y)
    (A₁ : Subalgebra k Ω) (hA₁ : IsAffineModel (normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = localizationSetAtCenter (normValuation Ω) A₁)
    (φ ψ : (restrictAdjoinEmpty Y).fieldRange →ₐ[k] Ω)
    (hA : ∀ (z : (restrictAdjoinEmpty Y).fieldRange) (x : K), (x : Ω) ∈ A₁ → (z : Ω) = restrictQ Y x → φ z = ψ z)
    (hu : ∀ z : (restrictAdjoinEmpty Y).fieldRange, (z : Ω) = Y.u → φ z = ψ z) : φ = ψ := by
  set L₀ := adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) with hL₀
  let E := AlgHom.equalizer (φ.comp (restrictAdjoinEmptyOntoRange Y)) (ψ.comp (restrictAdjoinEmptyOntoRange Y))
  have hKL : ∀ x ∈ K, x ∈ L₀ := fun x hx =>
    (le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx)
  have huA : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  have huL : Y.u ∈ L₀ := (le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) huA
  have hB : A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω))) ≤ E.map L₀.val := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_mem_localRing X.C₁ hxR
      refine ⟨⟨x, hKL x hxK⟩, ?_, rfl⟩
      show φ (restrictAdjoinEmptyOntoRange Y ⟨x, hKL x hxK⟩) = ψ (restrictAdjoinEmptyOntoRange Y ⟨x, hKL x hxK⟩)
      refine hA _ ⟨x, hxK⟩ hx ?_
      rw [coe_restrictAdjoinEmptyOntoRange_apply, restrictAdjoinEmpty_eq_embedding_of_coe_eq Y (IntermediateField.inclusion le_sup_left ⟨x, hxK⟩) _ rfl]; rfl
    · rintro x hx
      rcases hx with rfl | ⟨i, -⟩
      · refine ⟨⟨Y.u, huL⟩, ?_, rfl⟩
        show φ (restrictAdjoinEmptyOntoRange Y ⟨Y.u, huL⟩) = ψ (restrictAdjoinEmptyOntoRange Y ⟨Y.u, huL⟩)
        refine hu _ ?_
        rw [coe_restrictAdjoinEmptyOntoRange_apply, restrictAdjoinEmpty_eq_embedding_of_coe_eq Y ⟨Y.u, huA⟩ _ rfl, Y.Q_u ⟨Y.u, huA⟩ rfl]
      · exact Fin.elim0 i
  have hE : ∀ g : L₀, (g : Ω) ∈ A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω))) →
      φ (restrictAdjoinEmptyOntoRange Y g) = ψ (restrictAdjoinEmptyOntoRange Y g) := by
    intro g hg
    obtain ⟨g₁, hg₁, he⟩ := hB hg
    have : g₁ = g := Subtype.ext he
    rw [← this]; exact hg₁
  have hAff := isAffineModel_map_restrictAdjoinEmpty hw Y hY A₁ hA₁ hA₁R
  ext f
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, hf⟩ := (hAff.2.2 f).1 f.2
  have hfe : f = restrictAdjoinEmptyOntoRange Y g / restrictAdjoinEmptyOntoRange Y h := Subtype.ext (by rw [hf]; rfl)
  rw [hfe, map_div₀, map_div₀, hE g hg, hE h hh]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
