import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PresentationWord
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem dominates_trans {K : Type u} [Field K] [Algebra k K] {R S T : Subalgebra vk.integer K} (h1 : Dominates S R)
    (h2 : Dominates T S) : Dominates T R :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem exists_hasCenter_under_of_isCube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hc' : w'.HasCenter R') :
    ∃ R ∈ A.variety, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) ∧ Dominates (R'.comap (i.restrictScalars vk.integer)) R ∧ w.HasCenter R ∧
      (∀ J : IdealSheaf vk A.K, pullbackIdeal i A.variety J R' = span R' (i '' J R)) ∧
      (∀ g, A.F.π R = span R {g} → ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R') := by
  have hR'm : R' ∈ cubeModelSpace i A.F.X A.F.π v N := by rw [← hc.X_eq]; exact hR'
  obtain ⟨R, hR, hd, -, -, hloc, hdom, hpull, hg, -⟩ :=
    hQ i ι v N A.F.X A.F.π ⟨hc.pos, hc.indep, hc.gen⟩ A.F.var A.F.idl A.pp R' hR'm
  refine ⟨R, hR, hd, hloc, hdom, hasCenter_of_dominates (hasCenter_comap i hr hc') hdom, hpull, fun g hπ a => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := (hg g hπ).2 a
  exact ⟨h1, h2, h3⟩

theorem pullback_pullbackIdeal_eq_span_of_isCube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) {w : A.Point} {w' : B.Point} (hr : IsRestriction i w' w)
    {R₃ : Subalgebra vk.integer A.K} (hR₃ : R₃ ∈ A.variety) (hc₃ : w.HasCenter R₃)
    {R' S : Subalgebra vk.integer B.K} (hR' : R' ∈ B.variety) (hc' : w'.HasCenter R') (hS : IsLocalSubalgebra S) (hSR' : Dominates S R')
    (J : IdealSheaf vk A.K) : pullback B.variety (pullbackIdeal i A.variety J) S = span S (i '' J R₃) := by
  obtain ⟨R, hR, -, -, -, hcR, hpull, -⟩ := exists_hasCenter_under_of_isCube hL hQ hc hr hR' hc'
  have := hL.valuation_point.cen_uniq A.F.var hR hR₃ hcR hc₃
  subst this
  rw [hL.idls.pull_at B.F.var hR' hS hSR', hpull, span_span_of_le hSR'.1]

theorem isPrincipalAt_pullback_of_isCube (hL : AlgebraicLemmas vk) (hQ : CubePointLiesOverUniquePoint vk) {A₀ A₁ AU : LocalizedFrame vk} {i₁ : A₀.K →ₐ[k] A₁.K}
    {iU : A₀.K →ₐ[k] AU.K} {i : A₁.K →ₐ[k] AU.K} (hi : ∀ f, i (i₁ f) = iU f) {ι₁ ιU : Type} [Fintype ι₁]
    [Fintype ιU] {v : ι₁ → A₁.K} {u : ιU → AU.K} {N₁ : ι₁ → ℕ} {NU : ιU → ℕ} (hc₁ : IsCube A₀ A₁ i₁ v N₁)
    (hcU : IsCube A₀ AU iU u NU) {η : A₀.Point} {η₁ : A₁.Point} {η' : AU.Point} (hr₁ : IsRestriction i₁ η₁ η)
    (hrU : IsRestriction iU η' η) {R R₁ : Subalgebra vk.integer A₁.K} {z R₀ : Subalgebra vk.integer AU.K} (hR₁ : R₁ ∈ A₁.variety)
    (hRR₁ : Dominates R R₁) (hRc : η₁.HasCenter R) (hR₀ : R₀ ∈ AU.variety) (hzR₀ : Dominates z R₀) (hzc : η'.HasCenter z)
    (hRz : ∀ x ∈ R, i x ∈ z) (J : IdealSheaf vk A₀.K) (hP : IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety J)) R) :
    IsPrincipalAt (pullback AU.variety (pullbackIdeal iU A₀.variety J)) z := by
  have hc₁' : η₁.HasCenter R₁ := hasCenter_of_dominates hRc hRR₁
  have hc₀ : η'.HasCenter R₀ := hasCenter_of_dominates hzc hzR₀
  obtain ⟨R₃, hR₃, -, -, -, hc₃, -, -⟩ := exists_hasCenter_under_of_isCube hL hQ hc₁ hr₁ hR₁ hc₁'
  have e1 := pullback_pullbackIdeal_eq_span_of_isCube hL hQ hc₁ hr₁ hR₃ hc₃ hR₁ hc₁' (hL.valuation_point.cen_loc hRc) hRR₁ J
  have e2 := pullback_pullbackIdeal_eq_span_of_isCube hL hQ hcU hrU hR₃ hc₃ hR₀ hc₀ (hL.valuation_point.cen_loc hzc) hzR₀ J
  obtain ⟨g, hg⟩ := hP
  refine ⟨i g, ?_⟩
  rw [e2]
  have e3 : iU '' J R₃ = i '' (i₁ '' J R₃) := by
    rw [Set.image_image]; exact Set.image_congr (fun x _ => (hi x).symm)
  rw [e3, ← span_image_span i hRz, ← e1, hg, span_image_span i hRz, Set.image_singleton]

theorem isDeformationMap_rescaleBy {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) {τ : K → MvPowerSeries σ K}
    (h : IsDeformationMap τ) : IsDeformationMap (rescaleBy w τ) := by
  intro f
  show constantCoeff (rescale w (τ f)) = f
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, h f]
  simp

noncomputable def rescaleAlgHomComp {K : Type u} [Field K] [Algebra k K] {σ : Type} (w : σ → K) (τ : PowerSeriesHom vk K σ) : PowerSeriesHom vk K σ :=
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

theorem rescaled_axis_bound_at_cell (hS : PowerSeriesExtensionProperties vk) (hR : SemistableChartLogCoordinates vk) {A₀ Ac : LocalizedFrame vk} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K}
    {μ : ι → Ac.K} {η : A₀.Point} {Ξ : IdealSheaf vk Ac.K} {Q : Set (ι → ℝ)} (X : CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ AU : LocalizedFrame vk}
    (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K)
    (hgen₁ : IntermediateField.adjoin k (Set.range i₁ ∪ Set.range v) = ⊤) (iU : A₀.K →ₐ[k] AU.K) {sN : ℕ}
    (u : (X.Γ × ι) ⊕ Fin sN → AU.K) (hgenU : IntermediateField.adjoin k (Set.range iU ∪ Set.range u) = ⊤)
    (i : A₁.K →ₐ[k] AU.K) (hi1 : ∀ f, i (i₁ f) = iU f) (hiv : ∀ a, i (v a) = u (Sum.inl a)) (cs : Fin sN → ℝ)
    {η₁ : A₁.Point} (σ : X.Γ → FramedSemistableRing η₁) (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk A₁.K Unit) (em : ∀ γ, (X.C γ).CoordIndex ↪ (σ γ).CoordIndex)
    (κ : X.Γ → (Ac.K →ₐ[k] A₁.K))
    (hκ : ∀ γ, (∀ f, κ γ (ic f) = i₁ f) ∧ (∀ b, κ γ (μ b) = v (γ, b)) ∧
      ∀ a (αc : PowerSeriesHom vk Ac.K Unit), (X.C γ).IsCoordinateTranslation a αc →
        IsExtensionFixing (κ γ) (fun x : {x : X.Γ × ι // x.1 ≠ γ} => v x) αc (α γ (em γ a)))
    (ℓ : ∀ γ, (σ γ).CoordIndex → Fin sN) (Fz : ∀ γ, (σ γ).CoordIndex → Prop)
    (hFz : ∀ γ, ∃ l, (fun γ a => a ∈ Set.range (em γ)) γ l ∧ Fz γ l ∧ X.D * cs (ℓ γ l) ≤ 1 ∧
      ∀ l', ¬ Fz γ l' → X.D ^ 2 * cs (ℓ γ l) ≤ cs (ℓ γ l'))
    {η' : AU.Point} (C : FramedSemistableRing η') (g : AU.K) (hπ : AU.boundaryIdeal C.R = span C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radical C.R {algebraMap k AU.K C.ϖ * ∏ j, C.x' j}) (hg2 : algebraMap k AU.K C.ϖ * ∏ j, C.x' j ∈ radical C.R {g})
    (hax : ∀ γ l (α' : PowerSeriesHom vk AU.K Unit), IsExtensionFixing i (fun b => u (Sum.inr b)) (α γ l) α' →
      C.PreservesCoordinates (rescaleBy (fun _ => u (Sum.inr (ℓ γ l))) α') ∧
        (Fz γ l → MovesVisibly C.R {m | C.IsMonomial m} (rescaleBy (fun _ => u (Sum.inr (ℓ γ l))) α')))
    (γ : X.Γ) :
    let c : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs
    ∃ (cp : ι ↪ (X.Γ × ι) ⊕ Fin sN) (κ' : Ac.K →ₐ[k] AU.K) (ℓ' : (X.C γ).CoordIndex → (X.Γ × ι) ⊕ Fin sN)
      (Fz' : (X.C γ).CoordIndex → Prop),
      (∀ f, κ' (ic f) = iU f) ∧ (∀ b, κ' (μ b) = u (cp b) ∧ c (cp b) = X.r γ b) ∧ (∀ l, ℓ' l ∉ Set.range cp) ∧
      (∃ l, Fz' l ∧ X.D * c (ℓ' l) ≤ 1 ∧ ∀ l', ¬ Fz' l' → X.D ^ 2 * c (ℓ' l) ≤ c (ℓ' l')) ∧
      ∀ l (αc : PowerSeriesHom vk Ac.K Unit) (αU : PowerSeriesHom vk AU.K Unit), (X.C γ).IsCoordinateTranslation l αc →
        IsExtensionFixing κ' (fun a : {a // a ∉ Set.range cp} => u a) αc αU →
        MapsCoeffsInto (rescaleBy (fun _ => u (ℓ' l)) αU) C.R ∧ (∀ m ∈ monomials AU.boundaryIdeal C.R, ScalesByUnit C.R (rescaleBy (fun _ => u (ℓ' l)) αU) m) ∧
        (Fz' l → MovesVisibly C.R {m | ∃ a ∈ monomials AU.boundaryIdeal C.R, ∃ b ∈ monomials AU.boundaryIdeal C.R, m = a / b} (rescaleBy (fun _ => u (ℓ' l)) αU)) := by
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
    have hmv : IsDeformationMap αU := isDeformationMap_of_isExtensionFixing hS _ _ hgenU' αc αU hax'.1 hU
    obtain ⟨hk1, hk2⟩ := hax γ (em γ l) αU hext
    obtain ⟨o1, o2, o3⟩ := mapsCoeffsInto_and_scalesByUnit_of_preservesCoordinates hR C hπ hg hg1 hg2 (rescaleAlgHomComp (k := k) (fun _ => u (Sum.inr (ℓ γ (em γ l)))) αU)
      (isDeformationMap_rescaleBy (k := k) _ hmv) hk1
    exact ⟨o1, o2, fun hz => o3 (hk2 hz)⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
