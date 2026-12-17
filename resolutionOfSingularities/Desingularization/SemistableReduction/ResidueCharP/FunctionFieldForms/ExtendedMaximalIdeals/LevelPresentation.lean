import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.PresentationsOverForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.LevelFieldLinearIndependence
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem le_iff_subfield_le_and_fieldRange_le (L L' : FunctionFieldForm g K) : L ≤ L' ↔ L.E ≤ L'.E ∧ L.incl.fieldRange ≤ L'.incl.fieldRange := Iff.rfl

open Classical in
noncomputable def levelPreimage (L : FunctionFieldForm g K) (x : K) : L.FormField := if h : x ∈ Set.range L.incl then h.choose else 0

theorem inclusion_levelPreimage (L : FunctionFieldForm g K) {x : K} (h : x ∈ Set.range L.incl) : L.incl (levelPreimage L x) = x := by
  unfold levelPreimage
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) : MvPowerSeries σ L.FormField :=
  fun d => levelPreimage L (coeff d F)

theorem inclusion_coeff_levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) (h : IsSeriesOverForm L F) (d : σ →₀ ℕ) :
    L.incl (coeff d (levelSeries L F)) = coeff d F := inclusion_levelPreimage L (h d)

theorem map_inclusion_levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) (h : IsSeriesOverForm L F) :
    MvPowerSeries.map L.incl (levelSeries L F) = F := by
  ext d
  rw [coeff_map, inclusion_coeff_levelSeries L F h]

theorem map_inclusion_injective (L : FunctionFieldForm g K) (σ : Type) :
    Function.Injective (MvPowerSeries.map (σ := σ) L.incl) := fun a b h => by
  ext d
  apply L.incl.injective
  have := congrArg (coeff d) h
  simpa [coeff_map] using this

theorem coeff_equivMapDomain_finCongr_refl (n : ℕ) (F : MvPowerSeries (Fin n) K) (d : Fin n →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (finCongr (rfl : n = n)) d) F = coeff d F := by
  simp

noncomputable def levelMove (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : IsPresentationOverForm L p) :
    L.FormField →ₐ[L.E] MvPowerSeries (Fin p.N) L.FormField :=
  have hm : ∀ y : L.FormField, IsSeriesOverForm L (p.τ (L.incl y)) := hp.1
  {
  toFun y := levelSeries L (p.τ (L.incl y))
  map_one' := map_inclusion_injective L _ (by rw [map_inclusion_levelSeries L _ (hm 1), map_one, map_one, map_one])
  map_mul' a b := map_inclusion_injective L _ (by
    rw [map_inclusion_levelSeries L _ (hm (a * b)), map_mul (MvPowerSeries.map L.incl), map_inclusion_levelSeries L _ (hm a), map_inclusion_levelSeries L _ (hm b),
      map_mul L.incl, map_mul p.τ])
  map_zero' := map_inclusion_injective L _ (by rw [map_inclusion_levelSeries L _ (hm 0), map_zero, map_zero, map_zero])
  map_add' a b := map_inclusion_injective L _ (by
    rw [map_inclusion_levelSeries L _ (hm (a + b)), map_add (MvPowerSeries.map L.incl), map_inclusion_levelSeries L _ (hm a), map_inclusion_levelSeries L _ (hm b),
      map_add L.incl, map_add p.τ])
  commutes' c := map_inclusion_injective L _ (by
    rw [map_inclusion_levelSeries L _ (hm _), L.compat, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    simp only [MvPowerSeries.map_C, L.compat]) }

theorem map_inclusion_levelMove (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : IsPresentationOverForm L p) (y : L.FormField) :
    MvPowerSeries.map L.incl (levelMove L p hp y) = p.τ (L.incl y) := map_inclusion_levelSeries L _ (hp.1 y)

private theorem isFieldOfDefinition_top (L : FunctionFieldForm g K) : Desingularization.SemistableReduction.TerminalPresentations.IsFieldOfDefinition L.valuation (⊤ : Subfield L.FormField) where
  fg := by
    obtain ⟨S, hS⟩ := L.fg
    refine ⟨S, ?_⟩
    have h1 := congrArg IntermediateField.toSubfield hS
    rw [IntermediateField.adjoin_toSubfield] at h1
    rw [show Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ L.valuation = ⊤ from rfl, Subfield.coe_top, Set.image_univ, h1]
    rfl
  gen := eq_top_iff.2 fun x _ => Subfield.subset_closure (Or.inl trivial)
  ld := fun _ _ c _ hc h => ⟨c, fun _ => trivial, hc, h⟩

noncomputable def levelPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : IsPresentationOverForm L p) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField where
  N := p.N
  τ := levelMove L p hp
  id0 f := L.incl.injective (by
    have := congrArg constantCoeff (map_inclusion_levelMove L p hp f)
    simp only [MvPowerSeries.constantCoeff_map] at this
    rw [this, p.id0])
  T := levelPreimage L p.T
  ε := p.ε
  expansion_radius := map_inclusion_injective L _ (by
    rw [map_inclusion_levelMove, inclusion_levelPreimage L hp.2, p.expansion_radius, MvPowerSeries.map_C, inclusion_levelPreimage L hp.2])
  lev := ⟨⊤, isFieldOfDefinition_top L, fun _ _ _ => trivial⟩

theorem isRestrictedPresentation_levelPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : IsPresentationOverForm L p) :
    IsRestrictedPresentation L p (levelPresentation L p hp) := by
  refine ⟨rfl, inclusion_levelPreimage L hp.2, fun i => rfl, fun y d => ?_⟩
  exact (inclusion_coeff_levelSeries L _ (hp.1 y) d).trans (coeff_equivMapDomain_finCongr_refl p.N _ d).symm
end

theorem presentationOverFormMonotone_of_fieldFormSpanned (hK : FieldFormSpannedByLevelField.{u}) : PresentationOverFormMonotone.{u} := by
  intro kk _ g K _ _ L p hp
  refine ⟨fun L' hLL' => ?_, levelPresentation L p hp, isRestrictedPresentation_levelPresentation L p hp⟩
  have hle := ((le_iff_subfield_le_and_fieldRange_le L L').mp hLL').2
  have hsub : ∀ x, x ∈ Set.range L.incl → x ∈ L'.incl.fieldRange := fun x hx =>
    hle (RingHom.mem_fieldRange.mpr hx)
  have back : ∀ x, x ∈ L'.incl.fieldRange → x ∈ Set.range L'.incl := fun x hx => RingHom.mem_fieldRange.mp hx
  refine ⟨fun y' d => back _ ?_, back _ (hsub _ hp.2)⟩
  obtain ⟨n, c, f, hc, he⟩ := hK kk g K L L' hLL' y'
  rw [he, map_sum, map_sum]
  refine Subfield.sum_mem _ fun i _ => ?_
  rw [map_mul, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul]
  refine Subfield.mul_mem _ ?_ (hsub _ (hp.1 (f i) d))
  obtain ⟨z, hz⟩ := L'.exists_inclusion_eq_algebraMap_of_mem_subfield (c i) (hc i)
  exact RingHom.mem_fieldRange.mpr ⟨z, hz⟩

end Desingularization.SemistableReduction.LevelIdeals
