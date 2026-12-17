import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LimitOfElements
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def limitClosure (F : IntermediateField k Ω) : IntermediateField k Ω :=
  { carrier := {x | IsLimitOfElements F x}
    mul_mem' := fun hx hy => isLimitOfElements_mul hx hy
    one_mem' := isLimitOfElements_of_mem F.one_mem
    add_mem' := fun hx hy => isLimitOfElements_add hx hy
    zero_mem' := isLimitOfElements_of_mem F.zero_mem
    algebraMap_mem' := fun r => isLimitOfElements_of_mem (F.algebraMap_mem r)
    inv_mem' := fun _ hx => isLimitOfElements_inv hx }

theorem mem_limitClosure_iff {F : IntermediateField k Ω} {x : Ω} : x ∈ limitClosure F ↔ IsLimitOfElements F x := Iff.rfl

noncomputable def henselizationField (F : IntermediateField k Ω) : IntermediateField k Ω :=
  (separableClosure F Ω).restrictScalars k ⊓ limitClosure F

theorem mem_henselizationField_iff {F : IntermediateField k Ω} {x : Ω} : x ∈ henselizationField F ↔ x ∈ henselization (normValuation Ω) F := by
  rw [mem_henselization_iff, ← mem_separableClosure_iff, ← mem_limitClosure_iff]
  exact Iff.rfl

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : x ∈ henselization (normValuation Ω) F :=
  mem_henselization_iff.2 ⟨isSeparable_algebraMap (F := F) (K := Ω) ⟨x, hx⟩, isLimitOfElements_of_mem hx⟩

theorem le_henselizationField (F : IntermediateField k Ω) : F ≤ henselizationField F := fun _ hx => mem_henselizationField_iff.2 (mem_henselization_of_mem hx)

theorem isSeparable_of_forall_mem_of_isSeparable {K₀ : Type u} [Field K₀] [Algebra K₀ Ω] {F' : IntermediateField k Ω} {E : IntermediateField K₀ Ω}
    (hFE : ∀ y ∈ F', y ∈ E) {x : Ω} (hx : IsSeparable F' x) : IsSeparable E x := by
  set q : Polynomial Ω := (minpoly F' x).map (algebraMap F' Ω) with hq
  have hc : (q.coeffs : Set Ω) ⊆ E.toSubring := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    rw [hq, Polynomial.coeff_map]
    exact hFE _ (Subtype.property _)
  set r : Polynomial E := q.toSubring E.toSubring hc
  have hr : r.map (algebraMap E Ω) = q := q.map_toSubring E.toSubring hc
  have hqs : q.Separable := Polynomial.Separable.map hx
  have hrs : r.Separable := (Polynomial.separable_map (algebraMap E Ω)).1 (by rw [hr]; exact hqs)
  have h0 : aeval x r = 0 := by
    rw [aeval_def, ← eval_map, hr, hq, eval_map, ← aeval_def, minpoly.aeval]
  exact hrs.of_dvd (minpoly.dvd E x h0)

theorem henselization_subset_of_forall_mem {F F' : IntermediateField k Ω} (h : ∀ y ∈ F', y ∈ henselization (normValuation Ω) F) :
    henselization (normValuation Ω) F' ⊆ henselization (normValuation Ω) F := by
  intro x hx
  obtain ⟨hs, hl⟩ := mem_henselization_iff.1 hx
  have hs' : IsSeparable (separableClosure F Ω) x :=
    isSeparable_of_forall_mem_of_isSeparable (fun y hy => mem_separableClosure_iff.2 (mem_henselization_iff.1 (h y hy)).1) hs
  refine mem_henselization_iff.2
    ⟨IsSeparable.of_algebra_isSeparable_of_isSeparable (F := F) (E := separableClosure F Ω) hs', ?_⟩
  intro ε hε
  obtain ⟨c, hc, h1⟩ := hl ε hε
  obtain ⟨d, hd, h2⟩ := (mem_henselization_iff.1 (h c hc)).2 ε hε
  refine ⟨d, hd, ?_⟩
  have e : x - d = (x - c) + (c - d) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem mem_henselization_map (h : Ω ≃ₐ[k] Ω) (hiso : ∀ z, ‖h z‖ = ‖z‖) {F : IntermediateField k Ω} {x : Ω}
    (hx : x ∈ henselization (normValuation Ω) F) : h x ∈ henselization (normValuation Ω) (F.map (h : Ω →ₐ[k] Ω)) := by
  obtain ⟨hs, hl⟩ := mem_henselization_iff.1 hx
  refine mem_henselization_iff.2 ⟨?_, fun ε hε => ?_⟩
  · exact IsSeparable.of_equiv_equiv (IntermediateField.equivMap F (h : Ω →ₐ[k] Ω)).toRingEquiv
      h.toRingEquiv (by ext y; rfl) hs
  · obtain ⟨c, hc, h1⟩ := hl ε hε
    refine ⟨h c, (IntermediateField.mem_map F).2 ⟨c, hc, rfl⟩, ?_⟩
    rw [← map_sub, hiso]
    exact h1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
