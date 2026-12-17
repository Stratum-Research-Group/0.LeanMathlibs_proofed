import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ExtensionFixingVariables
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra k K} (h1 : Dominates S R)
    (h2 : Dominates T S) : Dominates T R :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem exists_dominated_hasCenter_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') :
    ∃ R ∈ A.space, Dominates R' (R.map i) ∧ IsLocalSubalgebra (R'.comap i) ∧ Dominates (R'.comap i) R ∧ w.HasCenterOn R ∧
      (∀ J : IdealSheaf k A.K, pullbackIdeal i A.space J R' = spanIn R' (i '' J R)) ∧
      (∀ g, A.F.π R = spanIn R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R') := by
  have hR'm : R' ∈ monomialCube i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, hloc, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π ⟨hc.pos, hc.indep, hc.gen⟩ A.F.var A.F.idl A.pp R' hR'm
  refine ⟨R, hR, hd, hloc, hdom, hasCenter_of_dominates (hasCenter_comap i hr hc') hdom, hpull, fun g hπ a => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (hg g hπ).2 a
  exact ⟨h1, h2, h3⟩

theorem pullbackIdeal_eq_spanIn_image (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra k A.K} (hR₃ : R₃ ∈ A.space) (hc₃ : w.HasCenterOn R₃)
    {R' S : Subalgebra k B.K} (hR' : R' ∈ B.space) (hc' : w'.HasCenterOn R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R')
    (J : IdealSheaf k A.K) : pullback B.space (pullbackIdeal i A.space J) S = spanIn S (i '' J R₃) := by
  obtain ⟨R, hR, -, -, -, hcR, hpull, -⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, spanIn_spanIn_of_le hSR'.1]

theorem principal_pullback_of_isCube (hL : CommutativeAlgebraHypotheses k) (hQ : ExistsUniqueCenterOfMemMonomialCube k) {A₀ A₁ AU : LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K}
    {iU : A₀.K →ₐ[k] AU.K} {i : A₁.K →ₐ[k] AU.K} (hi : ∀ f, i (i₁ f) = iU f) {ι₁ ιU : Type} [Fintype ι₁]
    [Fintype ιU] {v : ι₁ → A₁.K} {u : ιU → AU.K} {N₁ : ι₁ → ℕ} {NU : ιU → ℕ} (hc₁ : IsCube A₀ A₁ i₁ v N₁)
    (hcU : IsCube A₀ AU iU u NU) {η : A₀.Point} {η₁ : A₁.Point} {η' : AU.Point} (hr₁ : IsRestriction i₁ η₁ η)
    (hrU : IsRestriction iU η' η) {R R₁ : Subalgebra k A₁.K} {z R₀ : Subalgebra k AU.K} (hR₁ : R₁ ∈ A₁.space)
    (hRR₁ : Dominates R R₁) (hRc : η₁.HasCenterOn R) (hR₀ : R₀ ∈ AU.space) (hzR₀ : Dominates z R₀) (hzc : η'.HasCenterOn z)
    (hRz : ∀ x ∈ R, i x ∈ z) (J : IdealSheaf k A₀.K) (hP : IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J)) R) :
    IsPrincipalAt (pullback AU.space (pullbackIdeal iU A₀.space J)) z := by
  have hc₁' : η₁.HasCenterOn R₁ := hasCenter_of_dominates hRc hRR₁
  have hc₀ : η'.HasCenterOn R₀ := hasCenter_of_dominates hzc hzR₀
  obtain ⟨R₃, hR₃, -, -, -, hc₃, -, -⟩ := exists_dominated_hasCenter_of_isCube hL hQ hc₁ hr₁ hR₁ hc₁'
  have e1 := pullbackIdeal_eq_spanIn_image hL hQ hc₁ hr₁ hR₃ hc₃ hR₁ hc₁' (hL.valuation_point.cen_loc hRc) hRR₁ J
  have e2 := pullbackIdeal_eq_spanIn_image hL hQ hcU hrU hR₃ hc₃ hR₀ hc₀ (hL.valuation_point.cen_loc hzc) hzR₀ J
  obtain ⟨g, hg⟩ := hP
  refine ⟨i g, ?_⟩
  rw [e2]
  have e3 : iU '' J R₃ = i '' (i₁ '' J R₃) := by
    rw [Set.image_image]; exact Set.image_congr (fun x _ => (hi x).symm)
  rw [e3, ← spanIn_image_spanIn i hRz, ← e1, hg, spanIn_image_spanIn i hRz, Set.image_singleton]

theorem isConstantCoeffSection_scale {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) {τ : K → MvPowerSeries σ K}
    (h : IsConstantCoeffSection τ) : IsConstantCoeffSection (rescaleFamily w τ) := by
  intro f
  show constantCoeff (rescale w (τ f)) = f
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, h f]
  simp

noncomputable def rescaleCompAlgHom {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) (τ : PowerSeriesHom k K σ) : PowerSeriesHom k K σ :=
  { (MvPowerSeries.rescale w).comp τ.toRingHom with
    commutes' := fun c => by
      classical
      ext d
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        MvPowerSeries.algebraMap_apply, coeff_rescale, coeff_C]
      split_ifs with h
      · subst h; simp
      · simp }

theorem preservesRingAndMonomials_scaled_of_cellData (hS : PowerSeriesHomExtensionLaws k) (hR : RegularChartLogCoord k) {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf k Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ AU : LocalizedFrame k}
    (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K)
    (hgen₁ : IntermediateField.adjoin k (Set.range i₁ ∪ Set.range v) = ⊤) (iU : A₀.K →ₐ[k] AU.K) {sN : ℕ}
    (u : (X.Γ × ι) ⊕ Fin sN → AU.K) (hgenU : IntermediateField.adjoin k (Set.range iU ∪ Set.range u) = ⊤)
    (i : A₁.K →ₐ[k] AU.K) (hi1 : ∀ f, i (i₁ f) = iU f) (hiv : ∀ a, i (v a) = u (Sum.inl a)) (cs : Fin sN → ℝ)
    {η₁ : A₁.Point} (σ : X.Γ → LogRegularLocalRing η₁) (α : ∀ γ, (σ γ).CoordinateIndex → PowerSeriesHom k A₁.K Unit) (em : ∀ γ, (X.C γ).CoordinateIndex ↪ (σ γ).CoordinateIndex)
    (κ : X.Γ → (Ac.K →ₐ[k] A₁.K))
    (hκ : ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : PowerSeriesHom k Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        IsExtensionFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a)))
    (ℓ : ∀ γ, (σ γ).CoordinateIndex → Fin sN) (Fz : ∀ γ, (σ γ).CoordinateIndex → Prop)
    (hFz : ∀ γ, ∃ l, (fun γ a => a ∈ Set.range (em γ)) γ l ∧ Fz γ l ∧ X.D * cs (ℓ γ l) ≤ 1 ∧
      ∀ l', ¬ Fz γ l' → X.D ^ 2 * cs (ℓ γ l) ≤ cs (ℓ γ l'))
    {η' : AU.Point} (C : LogRegularLocalRing η') (g : AU.K) (hπ : AU.boundaryIdeal C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g})
    (hax : ∀ γ l (α' : PowerSeriesHom k AU.K Unit), IsExtensionFixing i (fun b => u (Sum.inr b)) (α γ l) α' →
      C.PreservesRingAndMonomials (rescaleFamily (fun _ => u (Sum.inr (ℓ γ l))) α') ∧
        (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleFamily (fun _ => u (Sum.inr (ℓ γ l))) α')))
    (γ : X.Γ) :
    let c : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs
    ∃ (cp : ι ↪ (X.Γ × ι) ⊕ Fin sN) (κ' : Ac.K →ₐ[k] AU.K) (ℓ' : (X.C γ).CoordinateIndex → (X.Γ × ι) ⊕ Fin sN)
      (Fz' : (X.C γ).CoordinateIndex → Prop),
      (∀ f, κ' (ic f) = iU f) ∧ (∀ b, κ' (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ' l ∉ Set.range cp) ∧
      (∃ l, Fz' l ∧ X.D * c (ℓ' l) ≤ 1 ∧ ∀ l', ¬ Fz' l' → X.D ^ 2 * c (ℓ' l) ≤ c (ℓ' l')) ∧
      ∀ l (αc : PowerSeriesHom k Ac.K Unit) (αU : PowerSeriesHom k AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        IsExtensionFixing κ' (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        Preserves (rescaleFamily (fun _ => u (ℓ' l)) αU) C.R ∧ (∀ m ∈ monomials AU.boundaryIdeal C.R, IsUnitMultiple C.R (rescaleFamily (fun _ => u (ℓ' l)) αU) m) ∧
        (Fz' l → MovesVisibly C.R {m | ∃ a ∈ monomials AU.boundaryIdeal C.R, ∃ b ∈ monomials AU.boundaryIdeal C.R, m = a / b} (rescaleFamily (fun _ => u (ℓ' l)) αU)) := by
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
    have hext : IsExtensionFixing i (fun b => u (Sum.inr b)) (α γ (em γ l)) αU :=
      isExtensionFixing_of_comp hS (κ γ) _ i (fun a : {a // a ∉ Set.range cp} => u a) (fun b => u (Sum.inr b)) hgenγ
        (fun x => ⟨⟨Sum.inl x.1, hnl x⟩, hiv x.1⟩) (fun b => ⟨⟨Sum.inr b, hnr b⟩, rfl⟩) αc _ αU (hκ3 l αc hax') hU
    have hmv : IsConstantCoeffSection αU := isConstantCoeffSection_of_isExtensionFixing hS _ _ hgenU' αc αU hax'.1 hU
    obtain ⟨hk1, hk2⟩ := hax γ (em γ l) αU hext
    obtain ⟨o1, o2, o3⟩ := preserves_of_preservesRingAndMonomials_of_eq_spanIn hR C hπ hg hg1 hg2 (rescaleCompAlgHom (k := k) (fun _ => u (Sum.inr (ℓ γ (em γ l)))) αU)
      (isConstantCoeffSection_scale (k := k) _ hmv) hk1
    exact ⟨o1, o2, fun hz => o3 (hk2 hz)⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
