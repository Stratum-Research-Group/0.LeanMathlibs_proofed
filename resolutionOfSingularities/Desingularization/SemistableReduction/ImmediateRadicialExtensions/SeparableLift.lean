import Desingularization.SemistableReduction.ImmediateRadicialExtensions.CompletionEmbedding
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {F : Type*} [Field F] {H : Type*} [Field H] [Algebra k H]

theorem exists_map_eq_and_isSeparable (jH : H →+* F) (σ : Ω →+* F) (L : IntermediateField k Ω)
    (E : IntermediateField k H) (hE : ∀ e ∈ E, ∃ x ∈ L, σ x = jH e) (y : H) (hy : IsSeparable E y) :
    ∃ x : Ω, σ x = jH y ∧ IsSeparable L x := by
  classical
  have hσi : Function.Injective σ := σ.injective
  let ψf : E → L := fun e => ⟨(hE e e.2).choose, (hE e e.2).choose_spec.1⟩
  have hψ : ∀ e : E, σ (ψf e : Ω) = jH e := fun e => (hE e e.2).choose_spec.2
  let ψ : E →+* L :=
    { toFun := ψf
      map_one' := Subtype.ext (hσi (by rw [hψ]; simp))
      map_mul' := fun a b => Subtype.ext (hσi (by
        rw [hψ]; simp only [MulMemClass.coe_mul, map_mul, hψ]))
      map_zero' := Subtype.ext (hσi (by rw [hψ]; simp))
      map_add' := fun a b => Subtype.ext (hσi (by
        rw [hψ]; simp only [AddMemClass.coe_add, map_add, hψ])) }
  set f := minpoly E y
  have hf0 : f ≠ 0 := minpoly.ne_zero hy.isIntegral
  set g := f.map ψ
  have hg0 : g.map (algebraMap L Ω) ≠ 0 :=
    Polynomial.map_ne_zero (Polynomial.map_ne_zero hf0)
  have hmap : (g.map (algebraMap L Ω)).map σ = f.map (jH.comp (algebraMap E H)) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext e
    exact hψ e
  have hz : ((g.map (algebraMap L Ω)).map σ).eval (jH y) = 0 := by
    rw [hmap, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval,
      map_zero]
  obtain ⟨x, hx⟩ := mem_range_of_eval_map_eq_zero σ _ hg0 hz
  refine ⟨x, hx, ?_⟩
  have hgx : Polynomial.aeval x g = 0 := by
    apply hσi
    have h1 := Polynomial.hom_eval₂ (g.map (algebraMap L Ω)) (RingHom.id Ω) σ x
    rw [RingHom.comp_id, ← Polynomial.eval_map, hx] at h1
    rw [Polynomial.map_id] at h1
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact h1.trans ((Polynomial.eval_map σ (jH y)).symm.trans hz)
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map (show f.Separable from hy))
    (minpoly.dvd L x hgx)

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields
