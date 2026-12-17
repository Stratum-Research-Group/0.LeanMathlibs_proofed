import Desingularization.SemistableReduction.CubeCharts.ScaledDeformations
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.PresentationWordsOfCube
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_hasCenter_under_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') :
    ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ IsLocalSubalgebra (R'.comap i) ∧ Desingularization.LogRegularModels.Dominates (R'.comap i) R ∧ w.HasCenter R ∧
      (∀ J : Desingularization.LogRegularModels.IdealSheaf k A.K, pullAlong i A.space J R' = Desingularization.LogRegularModels.spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = Desingularization.LogRegularModels.spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R') := by
  have hR'm : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, hloc, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π ⟨hc.pos, hc.indep, hc.gen⟩ A.F.var A.F.idl A.pp R' hR'm
  refine ⟨R, hR, hd, hloc, hdom, hasCenter_of_dominates (hasCenter_comap_of_isRestriction i hr hc') hdom, hpull, fun g hπ a => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (hg g hπ).2 a
  exact ⟨h1, h2, h3⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.pullback_eq_spanIn_image_of_isCube (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenter R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Desingularization.LogRegularModels.Dominates S R')
    (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space J) S = Desingularization.LogRegularModels.spanIn S (i '' J R₃) := by
  obtain ⟨R, hR, -, -, -, hcR, hpull, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_hasCenter_under_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.principal_pullback_of_principal_pullback (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A₀ A₁ AU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {iU : A₀.K →ₐ[k] AU.K} {i : A₁.K →ₐ[k] AU.K} (hi : ∀ f, i (i₁ f) = iU f) {ι₁ ιU : Type} [Fintype ι₁]
    [Fintype ιU] {v : ι₁ → A₁.K} {u : ιU → AU.K} {N₁ : ι₁ → ℕ} {NU : ιU → ℕ} (hc₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v N₁)
    (hcU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ AU iU u NU) {η : A₀.Point} {η₁ : A₁.Point} {η' : AU.Point} (hr₁ : IsRestriction i₁ η₁ η)
    (hrU : IsRestriction iU η' η) {R R₁ : Subalgebra k A₁.K} {z R₀ : Subalgebra k AU.K} (hR₁ : R₁ ∈ A₁.space)
    (hRR₁ : Desingularization.LogRegularModels.Dominates R R₁) (hRc : η₁.HasCenter R) (hR₀ : R₀ ∈ AU.space) (hzR₀ : Desingularization.LogRegularModels.Dominates z R₀) (hzc : η'.HasCenter z)
    (hRz : ∀ x ∈ R, i x ∈ z) (J : Desingularization.LogRegularModels.IdealSheaf k A₀.K) (hP : IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space J)) R) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback AU.space (pullAlong iU A₀.space J)) z := by
  have hc₁' : η₁.HasCenter R₁ := hasCenter_of_dominates hRc hRR₁
  have hc₀ : η'.HasCenter R₀ := hasCenter_of_dominates hzc hzR₀
  obtain ⟨R₃, hR₃, -, -, -, hc₃, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_hasCenter_under_of_isCube hL hQ hc₁ hr₁ hR₁ hc₁'
  have e1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.pullback_eq_spanIn_image_of_isCube hL hQ hc₁ hr₁ hR₃ hc₃ hR₁ hc₁' (hL.valuation_point.cen_loc hRc) hRR₁ J
  have e2 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.pullback_eq_spanIn_image_of_isCube hL hQ hcU hrU hR₃ hc₃ hR₀ hc₀ (hL.valuation_point.cen_loc hzc) hzR₀ J
  obtain ⟨g, hg⟩ := hP
  refine ⟨i g, ?_⟩
  rw [e2]
  have e3 : iU '' J R₃ = i '' (i₁ '' J R₃) := by
    rw [Set.image_image]; exact Set.image_congr (fun x _ => (hi x).symm)
  rw [e3, ← spanIn_image_spanIn i hRz, ← e1, hg, spanIn_image_spanIn i hRz, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.preservesChart_movesVisibly_of_cellDecomposition (hS : DeformationExtensionProperties k) (hR : RegularChartLogCoordCorrespondence k) {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} {η : A₀.Point} {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} {Q : Set (ι → ℝ)} (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ AU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}
    (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K)
    (hgen₁ : IntermediateField.adjoin k (Set.range i₁ ∪ Set.range v) = ⊤) (iU : A₀.K →ₐ[k] AU.K) {sN : ℕ}
    (u : (X.Γ × ι) ⊕ Fin sN → AU.K) (hgenU : IntermediateField.adjoin k (Set.range iU ∪ Set.range u) = ⊤)
    (i : A₁.K →ₐ[k] AU.K) (hi1 : ∀ f, i (i₁ f) = iU f) (hiv : ∀ a, i (v a) = u (Sum.inl a)) (cs : Fin sN → ℝ)
    {η₁ : A₁.Point} (σ : X.Γ → LogCoordinateSystem η₁) (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k A₁.K Unit) (em : ∀ γ, (X.C γ).CoordinateIndex ↪ (σ γ).CoordinateIndex)
    (κ : X.Γ → (Ac.K →ₐ[k] A₁.K))
    (hκ : ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : SeriesAlgHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        ExtendsFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a)))
    (ℓ : ∀ γ, (σ γ).CoordinateIndex → Fin sN) (Fz : ∀ γ, (σ γ).CoordinateIndex → Prop)
    (hFz : ∀ γ, ∃ l, (fun γ a => a ∈ Set.range (em γ)) γ l ∧ Fz γ l ∧ X.D * cs (ℓ γ l) ≤ 1 ∧
      ∀ l', ¬ Fz γ l' → X.D ^ 2 * cs (ℓ γ l) ≤ cs (ℓ γ l'))
    {η' : AU.Point} (C : LogCoordinateSystem η') (g : AU.K) (hπ : AU.uniformizerIdeal C.R = Desingularization.LogRegularModels.spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ Desingularization.LogRegularModels.radical C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ Desingularization.LogRegularModels.radical C.R {g})
    (hax : ∀ γ l (α' : SeriesAlgHom k AU.K Unit), ExtendsFixing i (fun b => u (Sum.inr b)) (α γ l) α' →
      C.PreservesChart (rescaleSeries (fun _ => u (Sum.inr (ℓ γ l))) α') ∧
        (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleSeries (fun _ => u (Sum.inr (ℓ γ l))) α')))
    (γ : X.Γ) :
    let c : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs
    ∃ (cp : ι ↪ (X.Γ × ι) ⊕ Fin sN) (κ' : Ac.K →ₐ[k] AU.K) (ℓ' : (X.C γ).CoordinateIndex → (X.Γ × ι) ⊕ Fin sN)
      (Fz' : (X.C γ).CoordinateIndex → Prop),
      (∀ f, κ' (ic f) = iU f) ∧ (∀ b, κ' (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ' l ∉ Set.range cp) ∧
      (∃ l, Fz' l ∧ X.D * c (ℓ' l) ≤ 1 ∧ ∀ l', ¬ Fz' l' → X.D ^ 2 * c (ℓ' l) ≤ c (ℓ' l')) ∧
      ∀ l (αc : SeriesAlgHom k Ac.K Unit) (αU : SeriesAlgHom k AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        ExtendsFixing κ' (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        PreservesCoeffs (rescaleSeries (fun _ => u (ℓ' l)) αU) C.R ∧ (∀ m ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal C.R, MapsToUnitMultiple C.R (rescaleSeries (fun _ => u (ℓ' l)) αU) m) ∧
        (Fz' l → MovesVisibly C.R {m | ∃ a ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal C.R, ∃ b ∈ Desingularization.LogRegularModels.monomials AU.uniformizerIdeal C.R, m = a / b} (rescaleSeries (fun _ => u (ℓ' l)) αU)) := by
  intro c
  let cp : ι ↪ (X.Γ × ι) ⊕ Fin sN := ⟨fun b => Sum.inl (γ, b), fun b b' h => by simpa using h⟩
  have hcp : ∀ a, a ∈ Set.range cp ↔ ∃ b, a = Sum.inl (γ, b) := fun a => by
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, rfl⟩
  obtain ⟨hκ1, hκ2, hκ3⟩ := hκ γ
  refine ⟨cp, i.comp (κ γ), fun a => Sum.inr (ℓ γ (em γ a)), fun a => Fz γ (em γ a), fun f => ?_,
    fun b => ⟨?_, rfl⟩, fun l => ?_, ?_, ?_⟩
  · simp [hκ1, hi1]
  · show (i.comp (κ γ)) (μ b) = u (Sum.inl (γ, b)); rw [AlgHom.comp_apply, hκ2, hiv]
  · rw [hcp]; rintro ⟨b, hb⟩; cases hb
  · obtain ⟨l, ⟨a, rfl⟩, hz, h1, h2⟩ := hFz γ
    exact ⟨a, hz, h1, fun l' hl' => h2 _ hl'⟩
  · intro l αc αU hax' hU
    have hgenγ : IntermediateField.adjoin k (Set.range (κ γ) ∪
        Set.range (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x)) = ⊤ := by
      refine le_antisymm le_top (hgen₁ ▸ IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ (⟨f, rfl⟩ | ⟨x, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, hκ1 f⟩)
      · by_cases hx : x.1 = γ
        · refine IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ x.2, ?_⟩)
          rw [hκ2]; congr 1; ext <;> simp [hx]
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨x, hx⟩, rfl⟩)
    have hgenU' : IntermediateField.adjoin k (Set.range (i.comp (κ γ)) ∪
        Set.range (fun a : {a // a ∉ Set.range cp} => u a)) = ⊤ := by
      refine le_antisymm le_top (hgenU ▸ IntermediateField.adjoin_le_iff.2 ?_)
      rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, by simp [hκ1, hi1]⟩)
      · by_cases ha : a ∈ Set.range cp
        · obtain ⟨b, rfl⟩ := ha
          exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ b, by
            show (i.comp (κ γ)) (μ b) = u (Sum.inl (γ, b)); rw [AlgHom.comp_apply, hκ2, hiv]⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨a, ha⟩, rfl⟩)
    have hnl : ∀ x : {x : X.Γ × ι // x.1 ≠ γ}, Sum.inl x.1 ∉ Set.range cp := by
      intro x; rw [hcp]; rintro ⟨b, hb⟩; exact x.2 (congrArg Prod.fst (Sum.inl_injective hb))
    have hnr : ∀ b : Fin sN, (Sum.inr b : (X.Γ × ι) ⊕ Fin sN) ∉ Set.range cp := by
      intro b; rw [hcp]; rintro ⟨b', hb⟩; cases hb
    have hext : ExtendsFixing i (fun b => u (Sum.inr b)) (α γ (em γ l)) αU :=
      extendsFixing_of_extendsFixing_comp hS (κ γ) _ i (fun a : {a // a ∉ Set.range cp} => u a) (fun b => u (Sum.inr b)) hgenγ
        (fun x => ⟨⟨Sum.inl x.1, hnl x⟩, hiv x.1⟩) (fun b => ⟨⟨Sum.inr b, hnr b⟩, rfl⟩) αc _ αU (hκ3 l αc hax') hU
    have hmv : IsDeformation αU := isDeformation_of_extendsFixing hS _ _ hgenU' αc αU hax'.1 hU
    obtain ⟨hk1, hk2⟩ := hax γ (em γ l) αU hext
    obtain ⟨o1, o2, o3⟩ := preservesCoeffs_mapsToUnitMultiple_of_preservesChart hR C hπ hg hg1 hg2 (rescaleCompAlgHom (k := k) (fun _ => u (Sum.inr (ℓ γ (em γ l)))) αU)
      (isDeformation_scale (k := k) _ hmv) hk1
    exact ⟨o1, o2, fun hz => o3 (hk2 hz)⟩
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
