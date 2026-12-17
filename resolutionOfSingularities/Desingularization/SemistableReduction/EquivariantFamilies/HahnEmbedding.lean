import Desingularization.SemistableReduction.EquivariantFamilies.RealHahnSeriesEmbedding
import Desingularization.HahnEmbedding.HahnEmbedding
import Desingularization.SemistableReduction.AbhyankarInequality.SpectralValuation
open Set
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding
universe u

theorem not_isRkFinite_algebraicClosure_mvPolynomial (k : Type u) [Field k] :
    ¬ (AlgebraicIndependent.matroid k
      (AlgebraicClosure (FractionRing (MvPolynomial ℕ k)))).IsRkFinite univ := by
  intro h
  let R := MvPolynomial ℕ k
  let Q := FractionRing R
  let κ := AlgebraicClosure Q
  have h1 := (MvPolynomial.algebraicIndependent_X ℕ k).map'
    (f := IsScalarTower.toAlgHom k R Q) (IsFractionRing.injective R Q)
  have h2 := h1.map' (f := IsScalarTower.toAlgHom k Q κ) (algebraMap Q κ).injective
  have hind : (AlgebraicIndependent.matroid k κ).Indep (range _) := h2.to_subtype_range
  have hfin := hind.finite_of_subset_isRkFinite (subset_univ _) h
  exact (infinite_range_of_injective h2.injective) hfin

end Desingularization.SemistableReduction.EquivariantActions.HahnSeriesEmbedding

namespace Desingularization.SemistableReduction.EquivariantActions
universe u

theorem existsHahnEmbedding : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u} := by
  intro k _
  refine ⟨AlgebraicClosure (FractionRing (MvPolynomial ℕ k)), inferInstance, inferInstance,
    inferInstance, HahnSeriesEmbedding.not_isRkFinite_algebraicClosure_mvPolynomial k, ?_⟩
  intro K _ _ htr v hv
  obtain ⟨S, _, _, _, _, f, hf⟩ := Desingularization.NonarchimedeanAnalysis.Amalgamation.existsIsometricCompleteAlgClosed (ImmediateExtensions.AlgClosedValuationExtension.ValuedWithAbs v)
  let g : K →+* S := f.comp (WithAbs.equiv (ImmediateExtensions.AlgClosedValuationExtension.toAbsoluteValue v)).symm.toRingHom
  have hg : ∀ a, ‖g a‖ = v a := fun a => by
    simp only [g, RingHom.comp_apply, hf, ImmediateExtensions.AlgClosedValuationExtension.norm_valuedWithAbs]
    rfl
  letI : Algebra k S := (g.comp (algebraMap k K)).toAlgebra
  let gA : K →ₐ[k] S := { g with commutes' := fun c => rfl }
  have hS : ∀ c : k, c ≠ 0 → ‖algebraMap k S c‖ = 1 := fun c hc => by
    change ‖g (algebraMap k K c)‖ = 1
    rw [hg, hv c hc]; rfl
  let e : K →ₐ[k] gA.fieldRange := gA.codRestrict gA.fieldRange.toSubalgebra (fun a => ⟨a, rfl⟩)
  have he : Function.Surjective e := by
    rintro ⟨y, a, rfl⟩; exact ⟨a, rfl⟩
  have hE₀ : Algebra.trdeg k gA.fieldRange < Cardinal.aleph0 :=
    (trdeg_le_of_surjective e he).trans_lt htr
  obtain ⟨σ, hσ⟩ := HahnSeriesEmbedding.exists_isometric_algHom_realHahnSeries (HahnSeriesEmbedding.not_isRkFinite_algebraicClosure_mvPolynomial k) hS gA.fieldRange hE₀
  refine ⟨σ.comp e, fun a => ?_⟩
  apply NNReal.coe_injective
  rw [coe_nnnorm]
  change ‖σ (e a)‖ = (v a : ℝ)
  rw [hσ]
  exact hg a

end Desingularization.SemistableReduction.EquivariantActions
