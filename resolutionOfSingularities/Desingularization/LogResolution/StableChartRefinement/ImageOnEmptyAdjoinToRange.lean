import Desingularization.LogResolution.StableChartRefinement.ValuationChartOfAffineModel
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
import Desingularization.LogResolution.ValuationCharts.ProductCharts
import Desingularization.LogResolution.StableChartRefinement.ImageOnEmptyAdjoin
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.Monomials
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def imageOnEmptyAdjoinToRange (Y : PushedValuation X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) →ₐ[k] (imageOnEmptyAdjoin Y).fieldRange :=
  (imageOnEmptyAdjoin Y).codRestrict (imageOnEmptyAdjoin Y).fieldRange.toSubalgebra (fun z => AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)

theorem coe_imageOnEmptyAdjoinToRange (Y : PushedValuation X) (z : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) : ((imageOnEmptyAdjoinToRange Y z : (imageOnEmptyAdjoin Y).fieldRange) : Ω) = imageOnEmptyAdjoin Y z :=
  rfl

theorem algHom_ext_of_eqOn_affineModel_gaussVariable (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (A₁ : Subalgebra k Ω) (hA₁ : IsAffineModel κg (normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A₁)
    (φ ψ : (imageOnEmptyAdjoin Y).fieldRange →ₐ[k] Ω)
    (hA : ∀ (z : (imageOnEmptyAdjoin Y).fieldRange) (x : K), (x : Ω) ∈ A₁ → (z : Ω) = imageOnBase Y x → φ z = ψ z)
    (hu : ∀ z : (imageOnEmptyAdjoin Y).fieldRange, (z : Ω) = Y.u → φ z = ψ z) : φ = ψ := by
  set L₀ := adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) with hL₀
  let E := AlgHom.equalizer (φ.comp (imageOnEmptyAdjoinToRange Y)) (ψ.comp (imageOnEmptyAdjoinToRange Y))
  have hKL : ∀ x ∈ K, x ∈ L₀ := fun x hx =>
    (le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx)
  have huA : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  have huL : Y.u ∈ L₀ := (le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) huA
  have hB : A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω))) ≤ E.map L₀.val := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_mem_centerRing X.C₁ hxR
      refine ⟨⟨x, hKL x hxK⟩, ?_, rfl⟩
      show φ (imageOnEmptyAdjoinToRange Y ⟨x, hKL x hxK⟩) = ψ (imageOnEmptyAdjoinToRange Y ⟨x, hKL x hxK⟩)
      refine hA _ ⟨x, hxK⟩ hx ?_
      rw [coe_imageOnEmptyAdjoinToRange, imageOnEmptyAdjoin_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨x, hxK⟩) _ rfl]; rfl
    · rintro x hx
      rcases hx with rfl | ⟨i, -⟩
      · refine ⟨⟨Y.u, huL⟩, ?_, rfl⟩
        show φ (imageOnEmptyAdjoinToRange Y ⟨Y.u, huL⟩) = ψ (imageOnEmptyAdjoinToRange Y ⟨Y.u, huL⟩)
        refine hu _ ?_
        rw [coe_imageOnEmptyAdjoinToRange, imageOnEmptyAdjoin_eq_embedding Y ⟨Y.u, huA⟩ _ rfl, Y.Q_u ⟨Y.u, huA⟩ rfl]
      · exact Fin.elim0 i
  have hE : ∀ g : L₀, (g : Ω) ∈ A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω))) →
      φ (imageOnEmptyAdjoinToRange Y g) = ψ (imageOnEmptyAdjoinToRange Y g) := by
    intro g hg
    obtain ⟨g₁, hg₁, he⟩ := hB hg
    have : g₁ = g := Subtype.ext he
    rw [← this]; exact hg₁
  have hAff := isAffineModel_map_imageOnEmptyAdjoin hw Y hY A₁ hA₁ hA₁R
  ext f
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, hf⟩ := (hAff.2.2 f).1 f.2
  have hfe : f = imageOnEmptyAdjoinToRange Y g / imageOnEmptyAdjoinToRange Y h := Subtype.ext (by rw [hf]; rfl)
  rw [hfe, map_div₀, map_div₀, hE g hg, hE h hh]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
