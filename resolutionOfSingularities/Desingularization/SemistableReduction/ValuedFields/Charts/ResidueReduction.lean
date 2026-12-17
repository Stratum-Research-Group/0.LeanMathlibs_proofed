import Desingularization.SemistableReduction.ValuedFields.Charts.DivisionWithRemainder
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts.AlgebraicExtension
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem isAlgebraic_mono {E F : IntermediateField k κ} (hle : E ≤ F) {x : κ} (h : IsAlgebraic E x) :
    IsAlgebraic F x := by
  let : Algebra E F := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E F κ := .of_algebraMap_eq fun _ => rfl
  exact h.extendScalars (IntermediateField.inclusion_injective hle)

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
  {κ : Type u} [Field κ] [Algebra (valuationRing k w) κ]
  (ρ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) →ₐ[valuationRing k w] κ) (hρ : ∀ f : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

theorem reduction_eval {H : Polynomial Ω} (hH : ∀ i, w (H.coeff i) ≤ 1) {z : Ω} (hz : w z ≤ 1) :
    ∃ Q : Polynomial κ, (∀ n, Q.coeff n = ρ ⟨H.coeff n, hH n⟩) ∧ Q.degree ≤ H.degree ∧
      ∃ hv : w (H.eval z) ≤ 1, ρ ⟨H.eval z, hv⟩ = Q.eval (ρ ⟨z, hz⟩) := by
  obtain ⟨Hv, hmap, hdeg⟩ := exists_degree_eq_of_mem_lifts
    ((lifts_iff_coeff_lifts H).2 fun n => ⟨⟨_, hH n⟩, rfl⟩ : H ∈ lifts (algebraMap ((valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) Ω))
  have hc : ∀ n, Hv.coeff n = ⟨H.coeff n, hH n⟩ := fun n =>
    Subtype.ext (by show (Hv.coeff n : Ω) = H.coeff n; rw [← hmap, coeff_map]; rfl)
  have he : H.eval z = ((Hv.eval ⟨z, hz⟩ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) : Ω) := by
    rw [← hmap, eval_map]
    exact eval₂_hom (algebraMap ((valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) Ω) (⟨z, hz⟩ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω))
  refine ⟨Hv.map (ρ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) →+* κ), fun n => by rw [coeff_map, hc]; rfl,
    degree_map_le.trans hdeg.le, by rw [he]; exact (Hv.eval _).2, ?_⟩
  have : (⟨H.eval z, by rw [he]; exact (Hv.eval _).2⟩ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) = Hv.eval ⟨z, hz⟩ := Subtype.ext he
  rw [this, eval_map]
  exact (eval₂_hom (ρ : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) →+* κ) _).symm

include hρ in
theorem exists_reduction {F0 : Type u} [Field F0] [Algebra F0 κ] {R : Subalgebra (valuationRing k w) Ω} (hR : R ≤ (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω))
    (hF : ∀ f (hf : f ∈ R), ρ ⟨f, hR hf⟩ ∈ Set.range (algebraMap F0 κ)) {z : Ω} (hz : w z ≤ 1)
    {H : Polynomial Ω} (hH : ∀ i, H.coeff i ∈ R) (h1 : w (H.eval z) < 1) :
    ∃ q : Polynomial F0, aeval (ρ ⟨z, hz⟩) q = 0 ∧ q.degree ≤ H.degree ∧
      (q = 0 → ∀ i, w (H.coeff i) < 1) := by
  obtain ⟨Q, hQc, hQd, hv, hQe⟩ := reduction_eval ρ (fun i => hR (hH i)) hz
  obtain ⟨q, hqm, hqd⟩ := exists_degree_eq_of_mem_lifts
    ((lifts_iff_coeff_lifts Q).2 fun n => by rw [hQc]; exact hF _ (hH n) : Q ∈ lifts (algebraMap F0 κ))
  refine ⟨q, ?_, hqd.le.trans hQd, fun h0 i => ?_⟩
  · rw [aeval_def, ← eval_map, hqm, ← hQe]
    exact (hρ _).2 h1
  · have := hQc i
    rw [← hqm, h0, Polynomial.map_zero, coeff_zero] at this
    exact (hρ _).1 this.symm

noncomputable def residueField (R : Subalgebra (valuationRing k w) Ω) : IntermediateField (Desingularization.SemistableReduction.RegularModels.LocalUniformization.residueField ρ hρ) κ :=
  IntermediateField.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.residueField ρ hρ) (ρ '' {f : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) | (f : Ω) ∈ R})

include hρ in
theorem mem_residueField {R : Subalgebra (valuationRing k w) Ω} (hR : R ≤ (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) (hc : center w R = R) {a : κ} :
    a ∈ residueField ρ hρ R ↔ ∃ f, ∃ hf : f ∈ R, ρ ⟨f, hR hf⟩ = a := by
  unfold residueField
  rw [residue_eq_of_center ρ hρ]
  have hs : Subtype.val '' {f : (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω) | (f : Ω) ∈ R} = (R : Set Ω) := by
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

theorem residueField_mem {R : Subalgebra (valuationRing k w) Ω} (hR : R ≤ (valuationOnAlgebra : Subalgebra (valuationRing k w) Ω)) {f : Ω} (hf : f ∈ R) :
    ρ ⟨f, hR hf⟩ ∈ residueField ρ hρ R :=
  IntermediateField.subset_adjoin _ _ ⟨⟨f, hR hf⟩, hf, rfl⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts.AlgebraicExtension
