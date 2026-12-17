import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.PrincipalBlowupGoodUnitLocus
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame

universe u

theorem GoodLocusSpread.top_mem_model {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L}
    {sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)} (hsG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG) : (⊤ : Subalgebra kk L.formField) ∈ sG.𝒳 := by
  have htopX : (⊤ : Subalgebra kk L.formField) ∈ B₀.F.X := by
    obtain ⟨⟨s, -, ⟨A', hA'⟩, hch, hU⟩, -⟩ := B₀.F.var
    rw [hU]
    exact Set.mem_biUnion hA' ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).top (hch A' hA').2.1)
  exact hsG.full ⊤ htopX ⟨trivial, L.formUniformizer_ne_zero_of_form, trivial⟩

theorem isSeparatedVariety_goodLocusOfFrame {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L}
    {𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K} (hRef : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSemistableRefinement A L 𝔨) {sG : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A)} (hsG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodLocusSpread A L B₀ sG) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) := by
  obtain ⟨s, hfin, hch, hU⟩ := hRef.lev.1
  refine ⟨⟨s, hfin, ?_, fun A' h => (hch A' h).1, hU⟩,
    fun R hR R' hR' O hO h1 h2 => A.F.var.2 R hR.1 R' hR'.1 O hO h1 h2⟩
  by_contra hne
  obtain ⟨R, hR, -⟩ := sG.loc ⊤ hsG.top_mem_model (fun _ _ => trivial)
  rw [hU, Set.not_nonempty_iff_eq_empty.1 hne] at hR
  simp at hR

theorem existsLevelFormIdeal_of_isAlgClosed (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsLevelFormIdeal g := by
  intro A L B₀ φ₁ 𝔨 hin sG hsG
  have hGv := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isSeparatedVariety_goodLocusOfFrame hin.ref hsG
  obtain ⟨𝔍, h1, h2, h3⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelFormExists kk g A.K L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) sG 𝔨 hGv hin.ref.idl hin.ref.cos hin.ref.lev.2.1
  refine ⟨𝔍, h1, h2, h3, fun S hS => ?_⟩
  have hat := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt
    (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) sG.var) h1 hS
  have hle : Desingularization.LogRegularModels.spanIn S (𝔍 S ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S) ⊆ 𝔍 S := fun x hx =>
    hat.2.1 ▸ (Submodule.span_mono Set.inter_subset_left hx : x ∈ Desingularization.LogRegularModels.spanIn S (𝔍 S))
  unfold Desingularization.LogRegularModels.IsMonomialIdeal
  refine Set.Subset.antisymm ?_ hle
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨R, hR, hvR, rfl⟩ := sG.vert S hS hv
    have hdn : 𝔍 (L.comapSubalgebra R) = L.comapSet (𝔨 R) := (h3.1 R hR).2
    have hFF := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.finiteFieldOfDefinition kk g A.K L R (Or.inr ⟨hvR, sG.lev R hR hvR⟩)
      (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) (𝔍 (L.comapSubalgebra R) ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R)))
      (by simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_eq])
    intro y hy
    rw [← hFF]
    rw [hdn] at hy
    have hy' : L.incl y ∈ 𝔨 R := hy
    rw [hin.ref.lmono R hR] at hy'
    refine Submodule.span_mono (Set.image_mono ?_) hy'
    rintro m ⟨hm1, hm2⟩
    exact Submodule.subset_span ⟨by rw [hdn]; exact hm1, hm2⟩
  · have hp : L.formUniformizer ∈ S := sG.pin S hS
    have hu : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer := by
      by_contra hn
      exact hv ⟨hp, hn⟩
    have hm : (1 : L.formField) ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S := by
      refine ⟨S.one_mem, one_ne_zero, fun x hx => ?_⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hxS : r • L.formUniformizer ∈ S := S.mul_mem r.2 hp
      exact ⟨hxS, 1, Submodule.mem_span_singleton.2
        ⟨⟨r • L.formUniformizer, hxS⟩, by rw [pow_one, Subalgebra.smul_def]; exact mul_one _⟩⟩
    intro y hy
    have h4 : ((⟨y, hat.1 hy⟩ : S) • (1 : L.formField)) ∈ Submodule.span S (𝔍 S ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨h3.2 S hS hu, hm⟩)
    have h5 : ((⟨y, hat.1 hy⟩ : S) • (1 : L.formField)) = y := mul_one y
    rw [h5] at h4
    exact h4

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
