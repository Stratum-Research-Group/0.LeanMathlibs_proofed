import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFunctionField
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u

namespace RestrictedLocalization
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {K : Type u} [Field K] [Algebra k K]

theorem exists_residueMap (R : Subalgebra vk.integer K) [IsLocalRing R] (hc : ∀ c : k, algebraMap k K c ∈ R) :
    ∃ (TargetResidueField : Type u) (_ : Field TargetResidueField) (_ : Algebra k TargetResidueField) (ρ : R →ₐ[vk.integer] TargetResidueField), Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap R ρ := by
  let cR : k →+* R := (algebraMap k K).codRestrict R hc
  let iA : Algebra k (Desingularization.SemistableReduction.LevelSubrings.BareResidueField R) := ((Desingularization.SemistableReduction.LevelSubrings.bareResidue _).comp cR).toAlgebra
  let ρ : R →ₐ[vk.integer] Desingularization.SemistableReduction.LevelSubrings.BareResidueField R := { (Desingularization.SemistableReduction.LevelSubrings.bareResidue R) with commutes' := fun c => rfl }
  refine ⟨Desingularization.SemistableReduction.LevelSubrings.BareResidueField R, inferInstance, iA, ρ, Desingularization.SemistableReduction.LevelSubrings.bareResidue_surjective _, fun f => ?_⟩
  show IsLocalRing.residue _ f = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
  exact not_congr ⟨fun h => ⟨f.2, h⟩, fun h => h.2⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_restrictSubalgebra_iff (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (x : L.FormField) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) x ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).2 h2, ?_⟩
    rw [← map_inv₀]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero L.incl).1 h2, ?_⟩
    show L.incl x⁻¹ ∈ R
    rw [map_inv₀]; exact h3

theorem mem_nonunitsIn_restrictSubalgebra_iff (L : FunctionFieldFormOver g B K) (R : Subalgebra g.vE.integer K) (x : L.FormField) :
    x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R) ↔ L.incl x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R :=
  ⟨fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L R x).2 hu)⟩,
    fun h => ⟨h.1, fun hu => h.2 ((isUnitIn_restrictSubalgebra_iff L R x).1 hu)⟩⟩

theorem isUnitIn_uniformizerForm_of_isUnitIn_uniformizer (L : FunctionFieldFormOver g B K) {R : Subalgebra g.vE.integer K} (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.restrictSubalgebra R) L.uniformizerForm := by
  have hconst := algebraMap_mem_of_isUnitIn_uniformizer R hU
  rw [isUnitIn_restrictSubalgebra_iff, show L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ from L.compat L.subfieldUniformizer]
  exact ⟨hconst _, (map_ne_zero _).2 L.ne, by rw [← map_inv₀]; exact hconst _⟩

theorem isLocalRing_restrictSubalgebra_localizationAt (L : FunctionFieldFormOver g B K) {A : Subalgebra g.vE.integer K} {p : Ideal A} (hp : p.IsPrime) :
    IsLocalRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
  have key : ∀ a : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), a ∈ nonunits _ →
      L.incl (a : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
    intro a ha
    refine ⟨a.2, fun hu => ha ((_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ a).mpr ⟨fun h0 => hu.2.1 (by rw [h0, map_zero]), ?_⟩)⟩
    show L.incl (a : L.FormField)⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
    rw [map_inv₀]; exact hu.2.2
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have h := add_mem_nonunitsIn_localizationAt hp (key a ha) (key b hb)
  intro hu
  obtain ⟨h0, hi⟩ := (_root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem _ (a + b)).mp hu
  refine h.2 ⟨h.1, ?_, ?_⟩
  · rw [← map_add]; exact (map_ne_zero L.incl).mpr h0
  · rw [← map_add, ← map_inv₀]; exact hi

theorem eq_top_of_restrictSubalgebra_eq_top (L : FunctionFieldFormOver g B K) {R : Subalgebra g.vE.integer K} (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π))
    (h : L.restrictSubalgebra R = ⊤) : R = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  refine Subalgebra.sum_mem _ fun i _ => R.mul_mem (algebraMap_mem_of_isUnitIn_uniformizer R hU _) ?_
  have : f i ∈ L.restrictSubalgebra R := h ▸ Algebra.mem_top
  exact this
end
end RestrictedLocalization
end Desingularization.SemistableReduction.LevelIdeals
