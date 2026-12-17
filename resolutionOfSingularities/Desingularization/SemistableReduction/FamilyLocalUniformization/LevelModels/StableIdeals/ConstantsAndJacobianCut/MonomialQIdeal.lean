import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.PrincipalHorizontalPullback
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.AttainedMaxAbsValue
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocus.GoodLocusSpace
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MonomialIdealClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.FrameSpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.UniformizerRadical
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.NormalizedBlowupLevel
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

section
variable (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
include p

theorem isAdmissibleIdeal_levelModel_of_isIdealForm (hTS : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties g.vE) {B : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g B.K} {B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L}
    (hB₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel B L B₀ (fun R => (R : Set B.K))) {sp : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L B.variety} (hX : B₀.F.X = sp.𝒳) {a₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE B.K}
    (hQ : B.F.IsAdmissibleIdeal B.variety a₁) {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal sp.𝒳 𝔍) (h𝔍c : Desingularization.LogRegularModels.IsCosupportedIn sp.𝒳 𝔍 L.uniformizerIdeal) (hdn : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm sp a₁ 𝔍) :
    B₀.F.IsAdmissibleIdeal B₀.F.X 𝔍 := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hId := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk
  have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE
  have h𝔍F : Desingularization.LogRegularModels.IsCoherentIdeal B₀.F.X 𝔍 := by rw [hX]; exact h𝔍
  refine ⟨h𝔍F, (hT.invIdl_iff B₀.c.isTor B₀.F.inv h𝔍F).2 fun S hS => ?_, fun R hR => ?_⟩
  · have hS' : S ∈ sp.𝒳 := hX ▸ hS
    by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
    · obtain ⟨R, hR, hV, rfl⟩ := sp.vert S hS' hv
      have hkR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto B.c.tor.τ (R : Set B.K) := hTS.keeps_sp B.c.isTor B.F.inv R hR
      have hEq : B.c.tor.PreservesSubalgebra R := fun f hf => hkR f hf
      have hk := (hTS.invIdl_iff B.c.isTor B.F.inv hQ.1).1 hQ.2.1 R hR
      rw [(hdn.1 R hR).2]
      exact (Desingularization.SemistableReduction.LevelSubrings.ideal_stable_iff_form_stable kk g B.K L B.c.tor B₀.c.tor R (a₁ R) hB₀.tor
        (Or.inr ⟨hV, sp.lev R hR hV⟩) hEq (hdn.1 R hR).1).1 hk
    · have hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer := by
        by_contra h; exact hv ⟨sp.pin S hS', h⟩
      have h1 := hdn.2 S hS' hU
      have hat := hId.at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) sp.var) h𝔍 hS'
      have e : 𝔍 S = (S : Set L.formField) := by
        refine Set.Subset.antisymm hat.1 fun y hy => ?_
        have h4 : ((⟨y, hy⟩ : S) • (1 : L.formField)) ∈ Submodule.span S (𝔍 S) :=
          Submodule.smul_mem _ _ (Submodule.subset_span h1)
        have h5 : ((⟨y, hy⟩ : S) • (1 : L.formField)) = y := mul_one y
        rw [h5] at h4
        exact hat.2.1 ▸ h4
      rw [e]
      exact hT.keeps_sp B₀.c.isTor B₀.F.inv S hS
  · rw [hId.pull_self B₀.F.var B₀.F.idl hR, B₀.hπ]
    exact h𝔍c R (hX ▸ hR)

theorem isMonomialIdeal_comap_of_levelMonomials {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s' : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V)
    {𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍' : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (h1 : Desingularization.LogRegularModels.IsCoherentIdeal s'.𝒳 𝔍') (h3 : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s' 𝔨 𝔍')
    (hlm : ∀ R ∈ V, 𝔨 R = L.spanImage R {m | L.incl m ∈ 𝔨 R ∧ m ∈ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R)}) :
    ∀ S ∈ s'.𝒳, Desingularization.LogRegularModels.IsMonomialIdeal L.uniformizerIdeal 𝔍' S := by
  intro S hS
  have hat := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk).at_pt (Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) s'.var) h1 hS
  have hle : Desingularization.LogRegularModels.spanIn S (𝔍' S ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S) ⊆ 𝔍' S := fun x hx =>
    hat.2.1 ▸ (Submodule.span_mono Set.inter_subset_left hx : x ∈ Desingularization.LogRegularModels.spanIn S (𝔍' S))
  unfold Desingularization.LogRegularModels.IsMonomialIdeal
  refine Set.Subset.antisymm ?_ hle
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨R, hR, hvR, rfl⟩ := s'.vert S hS hv
    have hdn : 𝔍' (L.comapSubalgebra R) = L.comapSet (𝔨 R) := (h3.1 R hR).2
    have hFF := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.finiteFieldOfDefinition kk g K L R (Or.inr ⟨hvR, s'.lev R hR hvR⟩)
      (Desingularization.LogRegularModels.spanIn (L.comapSubalgebra R) (𝔍' (L.comapSubalgebra R) ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal (L.comapSubalgebra R))) (by simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_eq])
    intro y hy
    rw [← hFF]
    rw [hdn] at hy
    have hy' : L.incl y ∈ 𝔨 R := hy
    rw [hlm R hR] at hy'
    refine Submodule.span_mono (Set.image_mono ?_) hy'
    rintro m ⟨hm1, hm2⟩
    exact Submodule.subset_span ⟨by rw [hdn]; exact hm1, hm2⟩
  · have hp : L.formUniformizer ∈ S := s'.pin S hS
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
    have h4 : ((⟨y, hat.1 hy⟩ : S) • (1 : L.formField)) ∈ Submodule.span S (𝔍' S ∩ Desingularization.LogRegularModels.monomials L.uniformizerIdeal S) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨h3.2 S hS hu, hm⟩)
    have h5 : ((⟨y, hat.1 hy⟩ : S) • (1 : L.formField)) = y := mul_one y
    rw [h5] at h4
    exact h4

theorem isAdmissibleIdeal_normalizedBlowup_of_isMonomialIdeal {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (B₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L) {𝔍 𝔍' : Desingularization.LogRegularModels.IdealSheaf kk L.formField} (hQ1 : B₀.F.IsAdmissibleIdeal B₀.F.X 𝔍)
    (h𝔍' : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) 𝔍') (h𝔍'c : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) 𝔍' L.uniformizerIdeal) (hm : ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍, Desingularization.LogRegularModels.IsMonomialIdeal L.uniformizerIdeal 𝔍' S) :
    B₀.F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) 𝔍' := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hStabilityProperties := Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stabilityProperties kk p 0 hE
  have hT := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE
  have hNV := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety kk) L.formField B₀.j B₀.F B₀.F.X 𝔍 B₀.F.var B₀.F.inv hQ1.1 hQ1.2.1
  have hop := Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.FrameTransport.isOpenSubspace_self (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) hNV.1
  let c₁ : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain B₀.F (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) :=
    ⟨B₀.c.tor, B₀.c.isTor, [], by simp, by simp, by simp, List.Pairwise.nil, by simp⟩
  have hpull : ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍, Desingularization.LogRegularModels.pullback B₀.F.X B₀.F.π S = L.uniformizerIdeal S := by
    intro S hS
    obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd⟩ := hS
    rw [B₀.hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates B₀.F.X L.formUniformizer S ⟨R₁, hR₁, hd⟩
  have hm' : ∀ S ∈ Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍, Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback B₀.F.X B₀.F.π) 𝔍' S := by
    intro S hS
    have h := hm S hS
    simp only [Desingularization.LogRegularModels.IsMonomialIdeal, Desingularization.LogRegularModels.monomials] at h ⊢
    rw [hpull S hS]; exact h
  have hs1 : Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.IsStrictlyStable c₁ (Desingularization.LogRegularModels.normalizedBlowup B₀.F.X 𝔍) 𝔍' :=
    hStabilityProperties.mono c₁ ⟨𝔍, hQ1, rfl⟩ hop hNV.2.1 _ 𝔍' hop h𝔍' hm'
  exact ⟨h𝔍', (hT.invIdl_iff B₀.c.isTor hNV.2.1 h𝔍').2 fun R hR => hs1.2 R hR _ (Or.inl rfl),
    fun S hS => by rw [hpull S hS]; exact h𝔍'c S hS⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
