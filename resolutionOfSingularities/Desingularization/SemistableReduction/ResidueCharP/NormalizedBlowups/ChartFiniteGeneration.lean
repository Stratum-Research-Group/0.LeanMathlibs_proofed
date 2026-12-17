import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.UniformizerSections
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationSpecDescent
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

variable {k : Type u} [Field k] {O : Type u} [CommRing O] (g : RankOneBase k) (ρ : O →+* g.Eb) {K : Type u} [Field K] [Algebra g.Eb K]
  {G X₀ : Scheme.{u}} [IsIntegral G] (f : X₀ ⟶ Spec (CommRingCat.of O)) (M : FunctionFieldModel G g.Eb K)
  (γ : G ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom ρ)))

theorem chart_fg_of_locallyOfFiniteType [LocallyOfFiniteType f] (hρ : ∀ c, g.vE (ρ c) ≤ 1) (hs : M.s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)))
    {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) :
    (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU).FG := by
  classical
  set ψ := γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hψ
  have e0 : U ≤ f ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have hft : (f.appLE ⊤ U e0).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hA⟩ e0
  let ι₀ : O →+* Γ(X₀, U) := (f.appLE ⊤ U e0).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom
  have hsurj : Function.Surjective (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom := fun t =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O)).hom.hom t, by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id]; rfl⟩
  have hι : ι₀.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ hsurj)
  letI : Algebra O Γ(X₀, U) := ι₀.toAlgebra
  haveI : Algebra.FiniteType O Γ(X₀, U) := hι
  obtain ⟨s, hs'⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra O Γ(X₀, U)).FG)
  refine ⟨s.image (sectionToField ψ M.φ U hU), le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact sectionToField_mem_chart g ψ M.φ U hU a
  · rintro _ ⟨a, rfl⟩
    have ha : a ∈ Algebra.adjoin O (s : Set Γ(X₀, U)) := by rw [hs']; trivial
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap c =>
      have : sectionToField ψ M.φ U hU (algebraMap O Γ(X₀, U) c) = algebraMap g.Eb K (ρ c) := sectionToField_appLE_eq_algebraMap g ρ f M γ hs U hU e0 c
      rw [this]; exact algebraMap_mem_of_valuation_le_one g _ (hρ c)
    | add x y _ _ hx hy => rw [← sectionsRingHom_apply, map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [← sectionsRingHom_apply, map_mul]; exact mul_mem hx hy

variable [IsClosedImmersion γ] (hs : M.s = γ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom ρ)))
  (hn : ∀ x, IsIntegrallyClosed (M.stalkSubalgebra x))
include hs hn

theorem isAffineOpen_preimage {U : X₀.Opens} (hA : IsAffineOpen U) :
    IsAffineOpen ((γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) ⁻¹ᵁ U) := by
  have : IsAffineHom (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) :=
    (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom ρ))).flip inferInstance
  exact hA.preimage _

theorem isAffineChart_sectionsSubalgebra_preimage {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) :
    Desingularization.LogRegularModels.IsAffineChart (SectionSubalgebras.sectionsSubalgebra M ((γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) ⁻¹ᵁ U) hU) :=
  SectionSubalgebras.isChart_sectionsSubalgebra M (isAffineOpen_preimage g ρ f M γ hs hn hA) hU fun x z hz => Normalization.mem_of_isIntegral_of_isIntegrallyClosed (Normalization.spansFractionField_stalkSubalgebra M x) (hn x) z hz

theorem exists_const_mul_mem_chart_of_mem_sectionsSubalgebra {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U)
    {y : K} (hy : y ∈ SectionSubalgebras.sectionsSubalgebra M ((γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) ⁻¹ᵁ U) hU) :
    ∃ d : g.Eb, d ≠ 0 ∧ g.vE d ≤ 1 ∧
      algebraMap g.Eb K d * y ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU :=
  exists_const_mul_mem_adjoin_of_mem_closure g (mem_closure_range_sectionToField_of_mem_sectionsSubalgebra ρ f M γ hs hA hU hy)

theorem hasFractionField_chart {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U) :
    HasFractionField (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (isAffineChart_sectionsSubalgebra_preimage g ρ f M γ hs hn hA hU).2.1 x
  obtain ⟨d, hd0, hd1, hd⟩ := exists_const_mul_mem_chart_of_mem_sectionsSubalgebra g ρ f M γ hs hn hA hU ha
  obtain ⟨e, he0, he1, he⟩ := exists_const_mul_mem_chart_of_mem_sectionsSubalgebra g ρ f M γ hs hn hA hU hb
  have hd0' : algebraMap g.Eb K d ≠ 0 := (map_ne_zero _).2 hd0
  have he0' : algebraMap g.Eb K e ≠ 0 := (map_ne_zero _).2 he0
  refine ⟨algebraMap g.Eb K e * (algebraMap g.Eb K d * a), mul_mem (algebraMap_mem_of_valuation_le_one g _ he1) hd,
    algebraMap g.Eb K d * (algebraMap g.Eb K e * b), mul_mem (algebraMap_mem_of_valuation_le_one g _ hd1) he, mul_ne_zero hd0' (mul_ne_zero he0' hb0), ?_⟩
  field_simp

theorem exists_eq_stalkSubalgebra_of_not_isVertical {U : X₀.Opens} (hA : IsAffineOpen U) (hU : (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) (genericPoint G) ∈ U)
    {R : Subalgebra g.vE.integer K}
    (hR : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g (γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ))) M.φ U hU)))
    (hv : ¬ IsVertical g R) : ∃ x : G, (R : Set K) = (M.stalkSubalgebra x : Set K) := by
  set ψ := γ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) with hψ
  have hπ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
    by_contra h
    exact hv ⟨algebraMap_mem_of_valuation_le_one g R g.π_lt.le, h⟩
  obtain ⟨hL, hle, hloc⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hR
  have hC := isAffineChart_sectionsSubalgebra_preimage g ρ f M γ hs hn hA hU
  set C := SectionSubalgebras.sectionsSubalgebra M (ψ ⁻¹ᵁ U) hU with hCdef
  let R' : Subalgebra g.Eb K := { R.toSubsemiring with algebraMap_mem' := fun c => algebraMap_mem_of_isUnitIn_uniformizer g hπ c }
  have hmem : ∀ x : K, x ∈ R' ↔ x ∈ R := fun _ => Iff.rfl
  have hchC : ∀ x ∈ Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU, x ∈ C := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact sectionToField_mem_sectionsSubalgebra M ψ U hU a
    | algebraMap r => exact C.algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hnC : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU), x ∈ C := by
    intro x hx
    have hi := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.1 hx
    refine hC.2.2 x ?_
    let j : Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU →+* C := (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU).val.toRingHom.codRestrict C (fun a => hchC a a.2)
    letI : Algebra (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU) C := j.toAlgebra
    haveI : IsScalarTower (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ M.φ U hU) C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact hi.tower_top
  have hCR : C ≤ R' := by
    intro y hy
    obtain ⟨d, hd0, -, hd⟩ := exists_const_mul_mem_chart_of_mem_sectionsSubalgebra g ρ f M γ hs hn hA hU hy
    have h1 : y = algebraMap g.Eb K d⁻¹ * (algebraMap g.Eb K d * y) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd0, map_one, one_mul]
    rw [h1]
    exact mul_mem (algebraMap_mem_of_isUnitIn_uniformizer g hπ _) (hle (le_normalization _ hd))
  have hspec : R' ∈ Desingularization.LogRegularModels.spec C := by
    refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.2 ⟨fun x hx => hL x hx, hCR, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    exact ⟨a, hnC a ha, b, hnC b hb, hu, rfl⟩
  obtain ⟨x, -, hx⟩ := SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec M (isAffineOpen_preimage g ρ f M γ hs hn hA) hU hspec
  exact ⟨x, by rw [hx]; rfl⟩

end Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
