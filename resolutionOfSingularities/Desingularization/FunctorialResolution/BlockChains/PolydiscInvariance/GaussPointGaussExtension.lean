import Desingularization.SemistableReduction.PolydiscInvariance.GaussPointGaussExtension
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeGaussPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.gaussPointIsGaussExtension_of_familyResults (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hWeightedBoundProperties : WeightedBoundProperties k) (hGE : GaussExtensionProperties k) (hW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWordsLift k)
    (hQ : BallFamilies.CubePointLiesOverUniquePoint k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.GaussPointIsGaussExtension k := by
  intro A B i ι _ v N hc z hz w η ζ hr hη hζ
  classical
  have hV : IsPureTranscendentalExtension i v := ⟨hc.indep, hc.gen⟩
  have hqv : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hXA : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hXB : Desingularization.LogRegularModels.IsNormalVariety B.space := B.F.var
  have hMB : B.F.IsNormalizedBlowupModel B.space := (hL.model.self B.F).1
  have hOB : Desingularization.LogRegularModels.IsOpenSubspace B.space B.space := CubeGaussPoints.isOpenSubspace_self hL.var hXB
  have hOA : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := CubeGaussPoints.isOpenSubspace_self hL.var hXA
  have hmc : ∀ S ∈ B.space, S ∈ cubeExtensionSpace i A.F.X A.F.π v N := fun S hS => by rw [← hc.X_eq]; exact hS
  have hζt : ζ ∈ B.F.tube B.space := ((hGaussPointUnique B.K B.j B.F B.space B.space B.c hMB hOB B.F.inv z hz).2 ζ hζ).1
  obtain ⟨R'', hR'', hζc''⟩ := hζt.2.2
  have hζζ : B.c.IsGaussPoint ζ ζ := (hFc.gaussPointProperties.inv B.c hMB hOB B.F.inv z hz ζ hζ).2.1
  have hζX : ζ.R ∈ B.space := hζt.1
  obtain ⟨R, hR, hwc, hRη, hηX, l, hl, hgη⟩ := hη
  have hζ' := hζ
  obtain ⟨R', hR', hzc, hR'ζ, -, -, -, -⟩ := hζ'
  obtain ⟨R₀, hR₀, hdom₀', -, -, -, hdomc₀, -, hg₀, -⟩ := hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp R' (hmc R' hR')
  have hRR : R₀ = R := hL.valuation_point.cen_uniq hXA hR₀ hR (RestrictVariables.hasCenter_of_isRestriction_of_dominates hr hzc hdomc₀) hwc
  have hdom₀ : Desingularization.LogRegularModels.Dominates R' (R.map i) := hRR ▸ hdom₀'
  have hiR : ∀ f ∈ R, i f ∈ R' := fun f hf => hdom₀.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
  obtain ⟨l₃, hl₃, e, e', he, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom₀ l hl
  have hg₃ := (hFc.gaussPointProperties.gen0 B.c hMB hOB B.F.inv z hz ζ hζ R' hR' R'' hR'' hzc hζc'' l₃ hl₃).1
  have hkeep : PreservesCoeffs (composeList l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hXA A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hMaxContactCover : ∀ f ∈ R, η.v f = ζ.v (i f) := by
    intro f hf
    rw [hgη f hf, hg₃ (i f) (hiR f hf), hτi,
      CubeGaussPoints.gaussNorm_rename_map_of_isRestriction hr e he (fun d => (hwc.2 _ (hkeep f hf d)).1)]
  obtain ⟨R₁, hR₁, hdom₁, hspec₁, -, -, -, -, hg₁, hone₁⟩ :=
    hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp ζ.R (hmc ζ.R hζX)
  have hπζ : (1 : B.K) ∈ pullAlong i A.space A.F.π ζ.R := by rw [← hc.π_eq ζ.R hζX]; exact hζt.2.1
  obtain ⟨h1R₁, hcomap₁⟩ := hone₁ hπζ
  obtain ⟨g, hgR₁⟩ := A.pp R₁ hR₁
  obtain ⟨hqeq, hva⟩ := hg₁ g hgR₁
  have hcX : ζ.R.comap i ∈ A.space := ((hL.var.gen hXA hR₁).1 hcomap₁).1
  have hRc : R ≤ ζ.R.comap i := fun f hf => hR'ζ (hiR f hf)
  have hcR : ζ.R.comap i ∈ Desingularization.LogRegularModels.spec R := (hL.var.gen hXA hR).2 ⟨hcX, hRc⟩
  have hηR : η.R ∈ Desingularization.LogRegularModels.spec R := (hL.var.gen hXA hR).2 ⟨hηX, hRη⟩
  have hηeq : η = CubeGaussPoints.comapPoint i ζ := hL.valuation_point.ext hηR hcR fun f hf => hMaxContactCover f hf
  have hres : IsRestriction i ζ η := by rw [hηeq]; exact CubeGaussPoints.isRestriction_comapPoint i ζ
  have hlocS : IsLocalizationOf R₁ η.R := by rw [hres.1]; exact (hL.base.spec_iff.1 hcomap₁).2
  have hpt₁ : IsPoint R₁ := by
    obtain ⟨chart, hA0, hRA0, -⟩ := hL.var.pt hXA hR₁
    exact ⟨chart, hA0, hRA0⟩
  have hgmem : g ∈ R₁ := (hL.idls.at_pt hOA A.F.idl hR₁).1
    (by rw [hgR₁]; exact CubeGaussPoints.subset_spanIn R₁ {g} rfl)
  obtain ⟨r, hr₁, hrg⟩ := CubeGaussPoints.mem_spanIn_singleton.1 (hgR₁ ▸ h1R₁)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hrg
  have hig : (i g)⁻¹ ∈ ζ.R := by
    have : (i g)⁻¹ = i r :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_comm, ← hrg, map_one])
    rw [this]; exact hdom₁.1 (Subalgebra.mem_map.2 ⟨r, hr₁, rfl⟩)
  have hvZ : ∀ a, Desingularization.LogRegularModels.IsUnitIn ζ.R (v a) := by
    intro a
    obtain ⟨hvR, hv0, hqR, -⟩ := hva a
    refine ⟨hvR, hv0, ?_⟩
    have hig0 : i g ≠ 0 := (map_ne_zero i).2 hg0
    have : (v a)⁻¹ = i g ^ N a / v a * ((i g)⁻¹) ^ N a := by
      rw [div_eq_mul_inv, mul_comm (i g ^ N a), mul_assoc, ← mul_pow, mul_inv_cancel₀ hig0, one_pow, mul_one]
    rw [this]; exact ζ.R.mul_mem hqR (ζ.R.pow_mem hig _)
  have hRZ : CubeGaussPoints.adjoinVars R₁ i v ≤ ζ.R := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hdom₁.1 (Subalgebra.mem_map.2 ⟨f, hf, rfl⟩)
    · exact (hva a).1
  have hE : Algebra.adjoin k ((R₁.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) ≤
      Algebra.adjoin k (i '' (R₁ : Set A.K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹) := by
    refine Algebra.adjoin_le ?_
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨f, hf, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · show i g ^ N a / v a ∈ _
      rw [div_eq_mul_inv]
      show i g ^ N a * (v a)⁻¹ ∈ Algebra.adjoin k (i '' (R₁ : Set A.K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹)
      refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) ?_
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨g, hgmem, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  have hZ : ζ.R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₁.map i : Set B.K) ∪ Set.range v ∪
      Set.range (fun a => i g ^ N a / v a)))) := by
    rw [hqeq] at hspec₁; exact hspec₁
  have hlocζ := CubeGaussPoints.isLocalizationOf_adjoinVars_of_mem_spec_normalization hL.base i v hV hpt₁ _ ζ.R hE hZ hvZ hRZ
  obtain ⟨R₂, hR₂, hdom₂, -⟩ := hQ i ι v N A.F.X A.F.π hqv hXA A.F.idl A.pp R'' (hmc R'' hR'')
  obtain ⟨l₂, hl₂⟩ := hFc.chainProperties.word_ex A.c hXA hR₂
  obtain ⟨l₄, hl₄, e₄, e₄', he₄, he₄', hdisj₄, hτi₄, hτv₄⟩ := hW A B i ι v N hc R'' hR'' R₂ hR₂ hdom₂ l₂ hl₂
  have hg₄ := (hFc.gaussPointProperties.gen0 B.c hMB hOB B.F.inv ζ hζt ζ hζζ R'' hR'' R'' hR'' hζc'' hζc'' l₄ hl₄).1
  obtain ⟨τh₄, hτh₄, hm₄⟩ := hFc.seriesExpansion_exists.word_hom l₄
  obtain ⟨τh₂, hτh₂, hm₂⟩ := hFc.seriesExpansion_exists.word_hom l₂
  have hfix₄ : IsInvariantUnderUnitPolydisc ζ τh₄ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isInvariant_composeList_of_toFun_eq_gaussNorm hL hFc hWeightedBoundProperties B ζ R'' hR'' hζc'' hζX l₄ hl₄ hg₄ τh₄ hτh₄ hm₄
  obtain ⟨θ, hθi, hθv, hθc⟩ := RestrictVariables.exists_seriesAlgHom_coeff_eq_coeff_mapDomain i v τh₂ τh₄ e₄ e₄' he₄ he₄' hdisj₄ hm₂
    (fun f => by rw [hτh₄, hτi₄, hτh₂]) (fun a => by rw [hτh₄, hτv₄])
  have hfixθ : IsInvariantUnderUnitPolydisc ζ θ := by
    intro f hf
    obtain ⟨h1, h2⟩ := hfix₄ f hf
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [hθc]; exact h1 _
    · rw [hθc, CubeGaussPoints.radiusPow_one hWeightedBoundProperties, mul_one]
      have := h2 (Finsupp.mapDomain e₄' n)
      rwa [CubeGaussPoints.radiusPow_one hWeightedBoundProperties, mul_one] at this
  have hG := hGE.ofTor θ R₁ hV hres hlocS hlocζ hθi hθv hfixθ
  obtain ⟨g₀, hg₀R⟩ := A.pp R₀ hR₀
  have hrad : ∀ a, ζ.v (v a) = z.v (v a) := by
    intro a
    have hvR' : v a ∈ R' := ((hg₀ g₀ hg₀R).2 a).1
    rw [hg₃ _ hvR', hτv]
    exact CubeGaussPoints.gaussNorm_C_mul_one_add_X z (hzc.1 hvR') (e' a)
  have hfun : (fun a => ζ.v (v a)) = fun a => z.v (v a) := funext hrad
  rw [hfun] at hG
  exact hG

end Desingularization.SemistableReduction.CubeTranslations
