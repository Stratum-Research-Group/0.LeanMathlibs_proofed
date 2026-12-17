import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.AlgebraicResidueLiftIdeal
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem isAlgebraic_mono {E F : IntermediateField k κ} (hle : E ≤ F) {x : κ} (h : IsAlgebraic E x) :
    IsAlgebraic F x := by
  let : Algebra E F := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E F κ := .of_algebraMap_eq fun _ => rfl
  exact h.extendScalars (IntermediateField.inclusion_injective hle)

theorem isAlgebraic_trans {E F : IntermediateField k κ} (hle : E ≤ F) (hF : ∀ a ∈ F, IsAlgebraic E a)
    {x : κ} (h : IsAlgebraic F x) : IsAlgebraic E x := by
  let : Algebra E F := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E F κ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E F := ⟨fun a =>
    (isAlgebraic_algebraMap_iff (algebraMap F κ).injective).1 (hF a a.2)⟩
  exact IsAlgebraic.restrictScalars (R := E) (S := F) h

theorem isSeparable_mono {E F : IntermediateField k κ} (hle : E ≤ F) {x : κ} (h : IsSeparable E x) :
    IsSeparable F x := by
  let : Algebra E F := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E F κ := .of_algebraMap_eq fun _ => rfl
  exact h.tower_top F

theorem algebraicIndependent_snoc_iff {n : ℕ} (x : Fin n → κ) (a : κ) :
    AlgebraicIndependent k (Fin.snoc (α := fun _ => κ) x a) ↔
      AlgebraicIndependent k x ∧ Transcendental (Algebra.adjoin k (Set.range x)) a := by
  rw [← AlgebraicIndependent.option_iff]
  have e : (fun o : Option (Fin n) => o.elim a x) ∘ (finSuccEquiv' (Fin.last n)) =
      Fin.snoc (α := fun _ => κ) x a := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [finSuccEquiv'_at]
    · simp [finSuccEquiv'_last_apply_castSucc]
  exact (algebraicIndependent_equiv' _ e).trans Iff.rfl
end

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

theorem exists_reduction_eval_eq {H : Polynomial Ω} (hH : ∀ i, w (H.coeff i) ≤ 1) {z : Ω} (hz : w z ≤ 1) :
    ∃ Q : Polynomial κ, (∀ n, Q.coeff n = ρ ⟨H.coeff n, hH n⟩) ∧ Q.degree ≤ H.degree ∧
      ∃ hv : w (H.eval z) ≤ 1, ρ ⟨H.eval z, hv⟩ = Q.eval (ρ ⟨z, hz⟩) := by
  obtain ⟨Hv, hmap, hdeg⟩ := exists_degree_eq_of_mem_lifts
    ((lifts_iff_coeff_lifts H).2 fun n => ⟨⟨_, hH n⟩, rfl⟩ : H ∈ lifts (algebraMap ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) Ω))
  have hc : ∀ n, Hv.coeff n = ⟨H.coeff n, hH n⟩ := fun n =>
    Subtype.ext (by show (Hv.coeff n : Ω) = H.coeff n; rw [← hmap, coeff_map]; rfl)
  have he : H.eval z = ((Hv.eval ⟨z, hz⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) : Ω) := by
    rw [← hmap, eval_map]
    exact eval₂_hom (algebraMap ((valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) Ω) (⟨z, hz⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω))
  refine ⟨Hv.map (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ), fun n => by rw [coeff_map, hc]; rfl,
    degree_map_le.trans hdeg.le, by rw [he]; exact (Hv.eval _).2, ?_⟩
  have : (⟨H.eval z, by rw [he]; exact (Hv.eval _).2⟩ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) = Hv.eval ⟨z, hz⟩ :=
    Subtype.ext he
  rw [this, eval_map]
  exact (eval₂_hom (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →+* κ) _).symm

include hρ in
theorem exists_aeval_residue_eq_zero_of_valuation_eval_lt_one {F0 : Type u} [Field F0] [Algebra F0 κ] {R : Subalgebra (groundValuationRing k w) Ω} (hR : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω))
    (hF : ∀ f (hf : f ∈ R), ρ ⟨f, hR hf⟩ ∈ Set.range (algebraMap F0 κ)) {z : Ω} (hz : w z ≤ 1)
    {H : Polynomial Ω} (hH : ∀ i, H.coeff i ∈ R) (h1 : w (H.eval z) < 1) :
    ∃ q : Polynomial F0, aeval (ρ ⟨z, hz⟩) q = 0 ∧ q.degree ≤ H.degree ∧
      (q = 0 → ∀ i, w (H.coeff i) < 1) := by
  obtain ⟨Q, hQc, hQd, hv, hQe⟩ := exists_reduction_eval_eq ρ (fun i => hR (hH i)) hz
  obtain ⟨q, hqm, hqd⟩ := exists_degree_eq_of_mem_lifts
    ((lifts_iff_coeff_lifts Q).2 fun n => by rw [hQc]; exact hF _ (hH n) : Q ∈ lifts (algebraMap F0 κ))
  refine ⟨q, ?_, hqd.le.trans hQd, fun h0 i => ?_⟩
  · rw [aeval_def, ← eval_map, hqm, ← hQe]
    exact (hρ _).2 h1
  · have := hQc i
    rw [← hqm, h0, Polynomial.map_zero, coeff_zero] at this
    exact (hρ _).1 this.symm

noncomputable def subalgebraResidueField (R : Subalgebra (groundValuationRing k w) Ω) : IntermediateField (baseResidueField ρ hρ) κ :=
  IntermediateField.adjoin (baseResidueField ρ hρ) (ρ '' {f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ R})

include hρ in
theorem mem_subalgebraResidueField_iff {R : Subalgebra (groundValuationRing k w) Ω} (hR : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) (hc : localizationAtCenterSubalgebra w R = R) {a : κ} :
    a ∈ subalgebraResidueField ρ hρ R ↔ ∃ f, ∃ hf : f ∈ R, ρ ⟨f, hR hf⟩ = a := by
  unfold subalgebraResidueField
  rw [mem_intermediateField_adjoin_residue_iff ρ hρ]
  have hs : Subtype.val '' {f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ R} = (R : Set Ω) := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hR hf⟩, hf, rfl⟩
  rw [hs, Algebra.adjoin_eq, hc]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hR hf⟩, hf, rfl⟩

theorem residue_mem_subalgebraResidueField {R : Subalgebra (groundValuationRing k w) Ω} (hR : R ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω)) {f : Ω} (hf : f ∈ R) :
    ρ ⟨f, hR hf⟩ ∈ subalgebraResidueField ρ hρ R :=
  IntermediateField.subset_adjoin _ _ ⟨⟨f, hR hf⟩, hf, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions
