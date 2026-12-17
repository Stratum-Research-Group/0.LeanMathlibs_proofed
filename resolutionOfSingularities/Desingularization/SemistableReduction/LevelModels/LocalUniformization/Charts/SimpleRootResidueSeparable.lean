import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r c s : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω}

theorem exists_residue_mem_of_mem_adjoin {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ] (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ)
    {M : Subring κ} (hM : ∀ c, algebraMap (groundValuationRing k w) κ c ∈ M) {t : Set Ω}
    (ht : ∀ z ∈ t, ∃ hz : w z ≤ 1, ρ ⟨z, hz⟩ ∈ M) {g : Ω} (hg : g ∈ Algebra.adjoin (groundValuationRing k w) t) :
    ∃ hg : w g ≤ 1, ρ ⟨g, hg⟩ ∈ M := by
  induction hg using Algebra.adjoin_induction with
  | mem a ha => exact ht a ha
  | algebraMap a =>
    refine ⟨(valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).algebraMap_mem a, ?_⟩
    have : ρ ⟨algebraMap (groundValuationRing k w) Ω a, (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).algebraMap_mem a⟩ = algebraMap (groundValuationRing k w) κ a := ρ.commutes a
    rw [this]; exact hM a
  | add a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    refine ⟨(valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).add_mem ha1 hb1, ?_⟩
    have := add_mem ha2 hb2; rwa [← map_add] at this
  | mul a b _ _ ha hb =>
    obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
    refine ⟨(valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).mul_mem ha1 hb1, ?_⟩
    have := mul_mem ha2 hb2; rwa [← map_mul] at this

theorem isSeparable_residue_of_isSimpleRoot {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ] (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ)
    (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1) {F : Type u} [Field F] [Algebra F κ]
    {θ : Ω} {G : Polynomial Ω} (hθ1 : w θ ≤ 1)
    (hGc : ∀ n, ∃ h : w (G.coeff n) ≤ 1, ρ ⟨G.coeff n, h⟩ ∈ Set.range (algebraMap F κ))
    (hG0 : G.eval θ = 0) (hG1 : w ((derivative G).eval θ) = 1) : IsSeparable F (ρ ⟨θ, hθ1⟩) := by
  let θv : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := ⟨θ, hθ1⟩
  have hl : G ∈ Polynomial.lifts ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, (hGc n).1⟩, rfl⟩
  obtain ⟨Gv, hGv0⟩ := hl
  have hGv : Gv.map ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω) = G := hGv0
  have hl2 : Gv.map (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) ∈ Polynomial.lifts (algebraMap F κ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n
    obtain ⟨h, h2⟩ := hGc n
    have e : Gv.coeff n = ⟨G.coeff n, h⟩ := Subtype.ext (show (Gv.coeff n : Ω) = G.coeff n by rw [← hGv, coeff_map]; rfl)
    rw [coeff_map, e]; exact h2
  obtain ⟨q, hq0⟩ := hl2
  have hq : q.map (algebraMap F κ) = Gv.map (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) := hq0
  have hcoe : ∀ P : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)[X], ((P.eval θv : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) =
      (P.map ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω)).eval θ := fun P =>
    (Polynomial.eval_map_apply ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω).val : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* Ω) θv).symm
  refine ResidueSeparability.isSeparable_of_aeval_derivative_ne_zero q (ρ θv) ?_ ?_
  · rw [aeval_def, ← eval_map, hq]
    have h0 : Gv.eval θv = 0 := Subtype.ext (by rw [hcoe, hGv]; exact hG0)
    have := Polynomial.eval_map_apply (p := Gv) (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) θv
    rw [h0, map_zero] at this; exact this
  · rw [aeval_def, ← eval_map, ← derivative_map, hq, derivative_map]
    have e := Polynomial.eval_map_apply (p := derivative Gv) (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) θv
    intro h0
    have h2 : ρ ((derivative Gv).eval θv) = 0 := e.symm.trans h0
    have := (hρ _).mp h2
    rw [hcoe, ← derivative_map, hGv, hG1] at this
    exact lt_irrefl _ this

theorem residueSeparableOver_of_isSimpleRoot {x0 θ : Ω} {G : Polynomial Ω}
    (hx0lt : w x0 < 1) (hxlt : ∀ i, w (x i) < 1) (hylt : ∀ j, w (y j) < 1) (hW : ResiduesAlgebraicIndependent k w W) (hθ1 : w θ ≤ 1)
    (hGc : ∀ n, G.coeff n ∈ Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))
    (hG0 : G.eval θ = 0) (hG1 : w ((derivative G).eval θ) = 1) :
    ResidueSeparableOver w (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w)
      (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))))) W := by
  set T := Sum.elim x (Sum.elim y W) with hTdef
  set B := Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range T)))
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hW i).le
  have hB1 : ∀ g ∈ B, w g ≤ 1 :=
    ValuationLeOneSubalgebra.valuation_le_one_of_mem_adjoin (by rintro z (rfl | rfl | ⟨i, rfl⟩); exacts [hθ1, hx0lt.le, hT1 i])
  have hR : localizationAtCenterSubalgebra w B ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := fun f hf => valuation_le_one_of_mem_centerSubalgebra hB1 f hf
  obtain ⟨κ, _, _, ρ, -, hρ⟩ := exists_residue_algHom (k := k) (w := w)
  let Wv : Fin s → (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := fun l => ⟨W l, (ResidueIndependence.valuation_eq_one hW l).le⟩
  let θv : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := ⟨θ, hθ1⟩
  set E := IntermediateField.adjoin (baseResidueField ρ hρ) (Set.range fun l => ρ (Wv l))
  have hcE : ∀ c, algebraMap (groundValuationRing k w) κ c ∈ E := fun c => E.algebraMap_mem (⟨_, c, rfl⟩ : baseResidueField ρ hρ)
  have hsE : ∀ z ∈ insert x0 (Set.range T), ∃ hz : w z ≤ 1, ρ ⟨z, hz⟩ ∈ E := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact ⟨hx0lt.le, by rw [(hρ _).mpr hx0lt]; exact zero_mem _⟩
    · refine ⟨hT1 i, ?_⟩
      rcases i with i | i | i
      · rw [(hρ _).mpr (hxlt i)]; exact zero_mem _
      · rw [(hρ _).mpr (hylt i)]; exact zero_mem _
      · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hsep : IsSeparable E (ρ θv) := isSeparable_residue_of_isSimpleRoot ρ hρ hθ1 (fun n => by
    obtain ⟨h, h2⟩ := exists_residue_mem_of_mem_adjoin ρ (M := E.toSubfield.toSubring) hcE hsE (hGc n)
    exact ⟨h, ⟨⟨_, h2⟩, rfl⟩⟩) hG0 hG1
  set L := IntermediateField.adjoin E {ρ θv}
  have hgen : ∀ g ∈ B, ∃ hg : w g ≤ 1, ρ ⟨g, hg⟩ ∈ L := fun g hg =>
    exists_residue_mem_of_mem_adjoin ρ (M := L.toSubfield.toSubring) (fun c => L.algebraMap_mem (⟨_, hcE c⟩ : E)) (by
      rintro z (rfl | hz)
      · exact ⟨hθ1, IntermediateField.mem_adjoin_simple_self E _⟩
      · obtain ⟨h, h2⟩ := hsE z hz
        exact ⟨h, L.algebraMap_mem (⟨_, h2⟩ : E)⟩) hg
  refine (residueSeparableOver_iff ρ hρ hR Wv).mpr fun f hf => ?_
  have hmem : ρ ⟨f, hR hf⟩ ∈ L := by
    have hf' := hf
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf'
    obtain ⟨hg1, hgL⟩ := hgen g hg
    obtain ⟨hh1', hhL⟩ := hgen h hh
    have hh0 : ρ ⟨h, hh1'⟩ ≠ 0 := fun h0 => by
      have := (hρ _).mp h0; simp only [hh1] at this; exact lt_irrefl _ this
    have hne : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    have e : (⟨g / h, hR hf⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) * ⟨h, hh1'⟩ = ⟨g, hg1⟩ :=
      Subtype.ext (by show g / h * h = g; field_simp)
    have e2 : ρ ⟨g / h, hR hf⟩ = ρ ⟨g, hg1⟩ / ρ ⟨h, hh1'⟩ := by
      rw [eq_div_iff hh0, ← map_mul, e]
    rw [e2]; exact div_mem hgL hhL
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E κ).mpr hsep
  have h1 : IsSeparable E (⟨_, hmem⟩ : L) := Algebra.IsSeparable.isSeparable E _
  unfold IsSeparable at h1 ⊢
  rwa [← minpoly.algHom_eq L.val Subtype.val_injective] at h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
