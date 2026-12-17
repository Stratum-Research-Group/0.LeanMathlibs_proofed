import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ChartNormalization
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart

section
variable {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

noncomputable def sectionsToChart (U : X₀.Opens) (hU : ψ (genericPoint G) ∈ U) : Γ(X₀, U) →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToFieldRingHom ψ φ U hU).codRestrict (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU) (fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_mem_chart g ψ φ U hU a)

noncomputable def centerOnSections {U : X₀.Opens} {hU : ψ (genericPoint G) ∈ U} {S : Subalgebra g.vE.integer K} (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S)
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU ≤ S) : PrimeSpectrum Γ(X₀, U) :=
  ⟨(Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.comapMaximalIdeal h hS).comap (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionsToChart g ψ φ U hU), have := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.comapMaximalIdeal_isPrime h hS; inferInstance⟩

theorem mem_centerOnSections_iff {U : X₀.Opens} {hU : ψ (genericPoint G) ∈ U} {S : Subalgebra g.vE.integer K} (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S)
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU ≤ S) (a : Γ(X₀, U)) : a ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ hS h).asIdeal ↔ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a) :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_comapMaximalIdeal_iff h hS _

theorem chart_le_of_mem_spec_normalization {U : X₀.Opens} {hU : ψ (genericPoint G) ∈ U} {R : Subalgebra g.vE.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU))) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU ≤ R :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.le_normalization _).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR)

theorem exists_mem_spec_normalization_chart_of_center_mem {U U' : X₀.Opens} (hA : IsAffineOpen U) (hA' : IsAffineOpen U') {hU : ψ (genericPoint G) ∈ U}
    {R : Subalgebra g.vE.integer K} (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU)))
    (hc : hA.fromSpec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.chart_le_of_mem_spec_normalization g ψ φ hR)) ∈ U') :
    ∃ hU' : ψ (genericPoint G) ∈ U', R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U' hU')) := by
  set y := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.chart_le_of_mem_spec_normalization g ψ φ hR) with hy
  have hcU : hA.fromSpec y ∈ U := hA.range_fromSpec.subset ⟨y, rfl⟩
  obtain ⟨s, s', he, hs⟩ := exists_basicOpen_le_affine_inter hA hA' (hA.fromSpec y) ⟨hcU, hc⟩
  have h1 : y ∈ hA.fromSpec ⁻¹ᵁ X₀.basicOpen s := hs
  rw [hA.fromSpec_preimage_basicOpen] at h1
  have h2 : s ∉ y.asIdeal := h1
  rw [hy, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_centerOnSections_iff, not_not] at h2
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_spec_normalization_chart_of_basicOpen_eq g ψ φ hA hA' s s' he hU hR h2

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_forall_mem_or_inv_mem {𝒪 : Subalgebra vk.integer K} (h : ∀ z : K, z ∈ 𝒪 ∨ z⁻¹ ∈ 𝒪) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra 𝒪 := by
  intro x hx
  by_cases h0 : x = 0
  · right; rw [h0, sub_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  by_cases h1 : 1 - x = 0
  · left; rw [← sub_eq_zero.1 h1]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  rcases h (x / (1 - x)) with h2 | h2
  · right
    refine ⟨sub_mem (one_mem _) hx, h1, ?_⟩
    have : (1 - x)⁻¹ = x / (1 - x) + 1 := by field_simp; ring
    rw [this]; exact add_mem h2 (one_mem _)
  · left
    refine ⟨hx, h0, ?_⟩
    have : x⁻¹ = (x / (1 - x))⁻¹ + 1 := by rw [inv_div]; field_simp; ring
    rw [this]; exact add_mem h2 (one_mem _)

noncomputable def valuationSubringOfSubalgebra (𝒪 : Subalgebra vk.integer K) (h : ∀ z : K, z ∈ 𝒪 ∨ z⁻¹ ∈ 𝒪) : ValuationSubring K :=
  { 𝒪.toSubring with mem_or_inv_mem' := h }

end

section
variable {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] (φ : G.functionField →+* K)

noncomputable def sectionsToValuationSubring {U : X₀.Opens} (hU : ψ (genericPoint G) ∈ U) (V : ValuationSubring K) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ V) :
    Γ(X₀, U) →+* V := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToFieldRingHom ψ φ U hU).codRestrict V hV

noncomputable def functionFieldMapHom : G.functionField ⟶ CommRingCat.of K := CommRingCat.ofHom φ

noncomputable def specValuationSubringToScheme {U : X₀.Opens} (hA : IsAffineOpen U) (hU : ψ (genericPoint G) ∈ U) (V : ValuationSubring K)
    (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ V) : Spec (CommRingCat.of V) ⟶ X₀ :=
  Spec.map (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionsToValuationSubring ψ φ hU V hV)) ≫ hA.fromSpec

theorem specMap_comp_specValuationSubringToScheme {U : X₀.Opens} (hA : IsAffineOpen U) (hU : ψ (genericPoint G) ∈ U) (V : ValuationSubring K)
    (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ V) :
    Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA hU V hV =
      Spec.map (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.functionFieldMapHom φ) ≫ G.fromSpecStalk (genericPoint G) ≫ ψ := by
  have e : CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionsToValuationSubring ψ φ hU V hV) ≫ CommRingCat.ofHom (algebraMap V K) =
      X₀.presheaf.germ U (ψ (genericPoint G)) hU ≫ ψ.stalkMap (genericPoint G) ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.functionFieldMapHom φ := by
    ext a; rfl
  have e2 : Spec.map (X₀.presheaf.germ U (ψ (genericPoint G)) hU) ≫ hA.fromSpec = X₀.fromSpecStalk (ψ (genericPoint G)) :=
    hA.fromSpecStalk_eq_fromSpecStalk hU
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme, ← Category.assoc, ← Spec.map_comp, e, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, e2,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

theorem specValuationSubringToScheme_eq_of_isSeparated [X₀.IsSeparated] {U U' : X₀.Opens} (hA : IsAffineOpen U) (hA' : IsAffineOpen U') (hU : ψ (genericPoint G) ∈ U)
    (hU' : ψ (genericPoint G) ∈ U') (V : ValuationSubring K) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ V) (hV' : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U' hU' a ∈ V) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA hU V hV = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA' hU' V hV' := by
  let t : X₀ ⟶ ⊤_ Scheme := Limits.terminal.from X₀
  let sq : ValuativeCommSq t :=
    { R := V, K := K,
      i₁ := Spec.map (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.functionFieldMapHom φ) ≫ G.fromSpecStalk (genericPoint G) ≫ ψ,
      i₂ := Limits.terminal.from _,
      commSq := ⟨Limits.terminal.hom_ext _ _⟩ }
  have hu : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion t sq
  let Lx : sq.commSq.LiftStruct := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA hU V hV, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specMap_comp_specValuationSubringToScheme ψ φ hA hU V hV, Limits.terminal.hom_ext _ _⟩
  let Ly : sq.commSq.LiftStruct := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA' hU' V hV', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specMap_comp_specValuationSubringToScheme ψ φ hA' hU' V hV', Limits.terminal.hom_ext _ _⟩
  exact congrArg CommSq.LiftStruct.l (Subsingleton.elim Lx Ly)

end

section
variable {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

theorem specValuationSubringToScheme_closedPoint {U : X₀.Opens} (hA : IsAffineOpen U) (hU : ψ (genericPoint G) ∈ U) (𝒪 : Subalgebra g.vE.integer K)
    (h𝒪 : ∀ z : K, z ∈ 𝒪 ∨ z⁻¹ ∈ 𝒪) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU ≤ 𝒪) (hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme ψ φ hA hU (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪) hV (IsLocalRing.closedPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪)) = hA.fromSpec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isLocalSubalgebra_of_forall_mem_or_inv_mem h𝒪) h) := by
  show hA.fromSpec (Spec.map (CommRingCat.ofHom (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionsToValuationSubring ψ φ hU (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪) hV)) (IsLocalRing.closedPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪))) = _
  congr 1

theorem centerOnSections_eq_of_dominates {U : X₀.Opens} {hU : ψ (genericPoint G) ∈ U} {R S : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R) (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S)
    (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU ≤ R) (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates S R) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ hS (h.trans hd.1) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ hR h := by
  refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_centerOnSections_iff, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_centerOnSections_iff, not_iff_not]
  refine ⟨fun hu => ?_, fun hu => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hd.1 hu⟩
  by_contra hn
  exact (hd.2 ⟨h (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_mem_chart g ψ φ U hU a), hn⟩).2 hu

theorem eq_of_mem_spec_normalization_of_dominates [X₀.IsSeparated] {U U' : X₀.Opens} (hA : IsAffineOpen U) (hA' : IsAffineOpen U') {hU : ψ (genericPoint G) ∈ U}
    {hU' : ψ (genericPoint G) ∈ U'} {R R' 𝒪 : Subalgebra g.vE.integer K} (h𝒪 : ∀ z : K, z ∈ 𝒪 ∨ z⁻¹ ∈ 𝒪)
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU)))
    (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U' hU')))
    (hd : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates 𝒪 R) (hd' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates 𝒪 R') : R = R' := by
  have hc := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.chart_le_of_mem_spec_normalization g ψ φ hR
  have hc' := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.chart_le_of_mem_spec_normalization g ψ φ hR'
  have hV : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U hU a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪 := fun a => hd.1 (hc (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_mem_chart g ψ φ U hU a))
  have hV' : ∀ a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.sectionToField ψ φ U' hU' a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪 := fun a => hd'.1 (hc' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.sectionToField_mem_chart g ψ φ U' hU' a))
  have e := congrArg (fun l : Spec (CommRingCat.of (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪)) ⟶ X₀ => l (IsLocalRing.closedPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪)))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme_eq_of_isSeparated ψ φ hA hA' hU hU' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.valuationSubringOfSubalgebra 𝒪 h𝒪) hV hV')
  simp only [] at e
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme_closedPoint g ψ φ hA hU 𝒪 h𝒪 (hc.trans hd.1) hV, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.specValuationSubringToScheme_closedPoint g ψ φ hA' hU' 𝒪 h𝒪 (hc'.trans hd'.1) hV',
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections_eq_of_dominates g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isLocalSubalgebra_of_forall_mem_or_inv_mem h𝒪) hc hd] at e
  have hmem : hA.fromSpec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR).1 hc) ∈ U' := by
    rw [e]; exact hA'.range_fromSpec.subset ⟨_, rfl⟩
  obtain ⟨_, hR2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.exists_mem_spec_normalization_chart_of_center_mem g ψ φ hA hA' hR hmem
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isLocalSubalgebra_of_forall_mem_or_inv_mem h𝒪) ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR').trans hd'.1)).unique ⟨hR2, hd⟩ ⟨hR', hd'⟩

end

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
