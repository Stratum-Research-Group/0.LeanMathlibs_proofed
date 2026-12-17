import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalizationAtPoint
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable {A : Subalgebra g.vE.integer K} {p : Ideal A}

theorem funField_residueField_of_fg {TargetResidueField : Type u} [Field TargetResidueField] [Algebra g.Eb TargetResidueField] (hp : p.IsPrime) (hFG : A.FG)
    (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField) (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ρ) : IsFunctionField g TargetResidueField := by
  classical
  obtain ⟨t, ht⟩ := hFG
  refine ⟨t.image (extendByZero ρ), ?_⟩
  set F := IntermediateField.adjoin g.Eb ((t.image (extendByZero ρ) : Finset TargetResidueField) : Set TargetResidueField) with hF
  have hAR : ∀ a, a ∈ Algebra.adjoin g.vE.integer (t : Set K) → a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    fun a ha => mem_localizationAt_of_mem p (ht ▸ ha)
  have hsub : ∀ a, a ∈ Algebra.adjoin g.vE.integer (t : Set K) → extendByZero ρ a ∈ F := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap r =>
      have h : algebraMap g.vE.integer K r ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := Subalgebra.algebraMap_mem _ r
      rw [extendByZero_apply_of_mem ρ h, show (⟨algebraMap g.vE.integer K r, h⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = algebraMap g.vE.integer _ r from rfl, ρ.commutes]
      exact F.algebraMap_mem (r : g.Eb)
    | add x y hx hy ihx ihy =>
      rw [extendByZero_apply_of_mem ρ (hAR x hx)] at ihx
      rw [extendByZero_apply_of_mem ρ (hAR y hy)] at ihy
      rw [extendByZero_apply_of_mem ρ (add_mem (hAR x hx) (hAR y hy)),
        show (⟨x + y, add_mem (hAR x hx) (hAR y hy)⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨x, hAR x hx⟩ + ⟨y, hAR y hy⟩ from rfl]
      change ρ.toRingHom (_ + _) ∈ F
      rw [RingHom.map_add]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [extendByZero_apply_of_mem ρ (hAR x hx)] at ihx
      rw [extendByZero_apply_of_mem ρ (hAR y hy)] at ihy
      rw [extendByZero_apply_of_mem ρ (mul_mem (hAR x hx) (hAR y hy)),
        show (⟨x * y, mul_mem (hAR x hx) (hAR y hy)⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = ⟨x, hAR x hx⟩ * ⟨y, hAR y hy⟩ from rfl, map_mul]
      exact mul_mem ihx ihy
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨x, rfl⟩ := hρ.1 z
  obtain ⟨a, b, hb, hxb⟩ := exists_mul_eq_of_mem_localizationAt hp x.2
  have ha' : (a : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := mem_localizationAt_of_mem p a.2
  have hb' : (b : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := mem_localizationAt_of_mem p b.2
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hρb : ρ ⟨b, hb'⟩ ≠ 0 := fun h => ((hρ.2 ⟨b, hb'⟩).1 h) ⟨hb', hb0, inv_mem_localizationAt hb⟩
  have hmul : ρ x * ρ ⟨b, hb'⟩ = ρ ⟨a, ha'⟩ := by
    rw [← map_mul]; exact congrArg ρ (Subtype.ext hxb)
  have hx : ρ x = ρ ⟨a, ha'⟩ / ρ ⟨b, hb'⟩ := by rw [← hmul, mul_div_cancel_right₀ _ hρb]
  rw [hx, ← extendByZero_apply_of_mem ρ ha', ← extendByZero_apply_of_mem ρ hb']
  exact div_mem (hsub a (ht ▸ a.2)) (hsub b (ht ▸ b.2))

theorem exists_residueMap_funField_of_isUnitIn_uniformizer (hp : p.IsPrime) (hFG : A.FG) (hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)) :
    ∃ (TargetResidueField : Type u) (_ : Field TargetResidueField) (_ : Algebra g.Eb TargetResidueField) (ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] TargetResidueField),
      Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ρ ∧ IsFunctionField g TargetResidueField := by
  haveI := isLocalRing_localizationAt hp
  let cR : g.Eb →+* Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := (algebraMap g.Eb K).codRestrict (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap_mem_of_isUnitIn_uniformizer _ hU)
  letI iA : Algebra g.Eb (Desingularization.SemistableReduction.LevelSubrings.BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := ((Desingularization.SemistableReduction.LevelSubrings.bareResidue _).comp cR).toAlgebra
  let ρ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p →ₐ[g.vE.integer] Desingularization.SemistableReduction.LevelSubrings.BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
    { (Desingularization.SemistableReduction.LevelSubrings.bareResidue (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) with commutes' := fun c => rfl }
  have hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) ρ := by
    refine ⟨Desingularization.SemistableReduction.LevelSubrings.bareResidue_surjective _, fun f => ?_⟩
    show IsLocalRing.residue _ f = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.SemistableReduction.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem]
    exact not_congr ⟨fun h => ⟨f.2, h⟩, fun h => h.2⟩
  exact ⟨Desingularization.SemistableReduction.LevelSubrings.BareResidueField (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), inferInstance, iA, ρ, hρ, funField_residueField_of_fg hp hFG ρ hρ⟩
end

theorem isUnitIn_uniformizer_of_one_mem_boundaryIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {ξ : Subalgebra g.vE.integer A.K} (hξ : ξ ∈ A.variety)
    (h1 : (1 : A.K) ∈ A.F.π ξ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (algebraMap g.Eb A.K g.π) := by
  rw [A.F.const ξ hξ] at h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have hr' : (r : A.K) * algebraMap g.Eb A.K A.F.ϖ = 1 := hr
  have hv : g.vE g.π = g.vE A.F.ϖ := NNReal.coe_injective (g.nrm.trans A.F.nrm.symm)
  have hϖ0 : A.F.ϖ ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at hr'; exact zero_ne_one hr'
  have hvϖ : g.vE A.F.ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ0
  have hu : g.vE (A.F.ϖ / g.π) ≤ 1 := by rw [map_div₀, hv, div_self hvϖ]
  have hπ0 : algebraMap g.Eb A.K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
  refine ⟨ξ.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), hπ0, ?_⟩
  have he : (algebraMap g.Eb A.K g.π)⁻¹ = (r : A.K) * algebraMap g.Eb A.K (A.F.ϖ / g.π) := by
    rw [map_div₀, ← mul_div_assoc, hr', one_div]
  rw [he]
  exact ξ.mul_mem r.2 (ξ.algebraMap_mem (⟨_, hu⟩ : g.vE.integer))

end Desingularization.SemistableReduction.LevelIdeals
