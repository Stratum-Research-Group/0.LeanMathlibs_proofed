import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LinearDisjointness
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem functionFieldForm_le_iff (L L' : FunctionFieldForm g K) : L ≤ L' ↔ L.E ≤ L'.E ∧ L.incl.fieldRange ≤ L'.incl.fieldRange := Iff.rfl

open Classical in
noncomputable def levelPreimage (L : FunctionFieldForm g K) (x : K) : L.formField := if h : x ∈ Set.range L.incl then h.choose else 0

theorem embedding_levelPreimage (L : FunctionFieldForm g K) {x : K} (h : x ∈ Set.range L.incl) : L.incl (levelPreimage L x) = x := by
  unfold levelPreimage
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) : MvPowerSeries σ L.formField :=
  fun d => levelPreimage L (coeff d F)

theorem embedding_coeff_levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) (h : SeriesIsOfLevel L F) (d : σ →₀ ℕ) :
    L.incl (coeff d (levelSeries L F)) = coeff d F := embedding_levelPreimage L (h d)

theorem map_embedding_levelSeries (L : FunctionFieldForm g K) {σ : Type} (F : MvPowerSeries σ K) (h : SeriesIsOfLevel L F) :
    MvPowerSeries.map L.incl (levelSeries L F) = F := by
  ext d
  rw [coeff_map, embedding_coeff_levelSeries L F h]

theorem map_embedding_injective (L : FunctionFieldForm g K) (σ : Type) :
    Function.Injective (MvPowerSeries.map (σ := σ) L.incl) := fun a b h => by
  ext d
  apply L.incl.injective
  have := congrArg (coeff d) h
  simpa [coeff_map] using this

theorem coeff_equivMapDomain_finCongr_refl (n : ℕ) (F : MvPowerSeries (Fin n) K) (d : Fin n →₀ ℕ) :
    coeff (Finsupp.equivMapDomain (finCongr (rfl : n = n)) d) F = coeff d F := by
  simp

noncomputable def levelTaylorMove (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : PresentationIsOfLevel L p) :
    L.formField →ₐ[kk] MvPowerSeries (Fin p.N) L.formField :=
  have hm : ∀ y : L.formField, SeriesIsOfLevel L (p.τ (L.incl y)) := hp.1
  {
  toFun y := levelSeries L (p.τ (L.incl y))
  map_one' := map_embedding_injective L _ (by rw [map_embedding_levelSeries L _ (hm 1), map_one, map_one, map_one])
  map_mul' a b := map_embedding_injective L _ (by
    rw [map_embedding_levelSeries L _ (hm (a * b)), map_mul (MvPowerSeries.map L.incl), map_embedding_levelSeries L _ (hm a), map_embedding_levelSeries L _ (hm b),
      map_mul L.incl, map_mul p.τ])
  map_zero' := map_embedding_injective L _ (by rw [map_embedding_levelSeries L _ (hm 0), map_zero, map_zero, map_zero])
  map_add' a b := map_embedding_injective L _ (by
    rw [map_embedding_levelSeries L _ (hm (a + b)), map_add (MvPowerSeries.map L.incl), map_embedding_levelSeries L _ (hm a), map_embedding_levelSeries L _ (hm b),
      map_add L.incl, map_add p.τ])
  commutes' c := map_embedding_injective L _ (by
    rw [map_embedding_levelSeries L _ (hm _), L.compat, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    simp only [MvPowerSeries.map_C, L.compat]) }

theorem map_embedding_levelTaylorMove (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : PresentationIsOfLevel L p) (y : L.formField) :
    MvPowerSeries.map L.incl (levelTaylorMove L p hp y) = p.τ (L.incl y) := map_embedding_levelSeries L _ (hp.1 y)

noncomputable def levelPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : PresentationIsOfLevel L p) : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk L.formField where
  N := p.N
  τ := levelTaylorMove L p hp
  id0 f := L.incl.injective (by
    have := congrArg constantCoeff (map_embedding_levelTaylorMove L p hp f)
    simp only [MvPowerSeries.constantCoeff_map] at this
    rw [this, p.id0])
  T := levelPreimage L p.T
  ε := p.ε
  expand_radius := map_embedding_injective L _ (by
    rw [map_embedding_levelTaylorMove, embedding_levelPreimage L hp.2, p.expansion_radius, MvPowerSeries.map_C, embedding_levelPreimage L hp.2])

theorem isLevelFormPresentation_levelPresentation (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (hp : PresentationIsOfLevel L p) :
    IsLevelFormPresentation L p (levelPresentation L p hp) := by
  refine ⟨rfl, embedding_levelPreimage L hp.2, fun i => rfl, fun y d => ?_⟩
  exact (embedding_coeff_levelSeries L _ (hp.1 y) d).trans (coeff_equivMapDomain_finCongr_refl p.N _ d).symm
end

theorem presentationLevelMonotoneAndHasLevelForm_of_formEqBaseChangeOfLE (hK : FormEqBaseChangeOfLE.{u}) : PresentationLevelMonotoneAndHasLevelForm.{u} := by
  intro kk _ g K _ _ L p hp
  refine ⟨fun L' hLL' => ?_, levelPresentation L p hp, isLevelFormPresentation_levelPresentation L p hp⟩
  have hle := ((functionFieldForm_le_iff L L').mp hLL').2
  have hsub : ∀ x, x ∈ Set.range L.incl → x ∈ L'.incl.fieldRange := fun x hx =>
    hle (RingHom.mem_fieldRange.mpr hx)
  have back : ∀ x, x ∈ L'.incl.fieldRange → x ∈ Set.range L'.incl := fun x hx => RingHom.mem_fieldRange.mp hx
  refine ⟨fun y' d => back _ ?_, back _ (hsub _ hp.2)⟩
  obtain ⟨n, c, f, hc, he⟩ := hK kk g K L L' hLL' y'
  rw [he, map_sum, map_sum]
  refine Subfield.sum_mem _ fun i _ => ?_
  rw [map_mul, AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul]
  refine Subfield.mul_mem _ ?_ (hsub _ (hp.1 (f i) d))
  obtain ⟨z, hz⟩ := L'.base (c i) (hc i)
  exact RingHom.mem_fieldRange.mpr ⟨z, hz⟩

end Desingularization.SemistableReduction.LevelSubrings
