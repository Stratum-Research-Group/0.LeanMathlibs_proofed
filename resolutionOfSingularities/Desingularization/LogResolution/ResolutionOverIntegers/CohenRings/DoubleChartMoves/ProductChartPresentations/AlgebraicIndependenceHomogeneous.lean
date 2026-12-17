import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.HomogeneousPart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
namespace HomogeneousParts
universe u

section
variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {j : ℕ}

theorem map_mem_homogeneousPart (Gb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k Kb j) (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (ι : Kb →ₐ[k] K)
    (R : Subalgebra k Kb) (A : Subalgebra k K) (hι : ∀ l f, f ∈ Gb.pc l → ι f ∈ G.pc l)
    (hRA : ∀ x ∈ R, ι x ∈ A) (hR : Gb.IsHomogeneous R) {x : Kb} (hx : x ∈ R) : ι x ∈ homogeneousPart G A := by
  have hx' : x ∈ ⨆ l, Gb.pc l ⊓ Subalgebra.toSubmodule R :=
    hR ((Subalgebra.mem_toSubmodule R).2 hx)
  refine Submodule.iSup_induction (motive := fun x => ι x ∈ homogeneousPart G A) _ hx' ?_ (by simp) ?_
  · intro l y hy
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
    exact mem_homogeneousPart_of_mem_component G A l (hι l y h1) (hRA y ((Subalgebra.mem_toSubmodule R).1 h2))
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem aeval_map_ne_zero_of_algebraicIndependent (ι : Kb →ₐ[k] K) {N : ℕ} (β : Fin N → K) (hind : AlgebraicIndependent ι.fieldRange β)
    (R : Subalgebra k Kb) (H : MvPolynomial (Fin N) R) (hH : H ≠ 0) :
    MvPolynomial.aeval β (MvPolynomial.map (ι.toRingHom.comp R.val.toRingHom) H) ≠ 0 := by
  let g : R →+* ι.fieldRange := RingHom.codRestrict (ι.toRingHom.comp R.val.toRingHom) ι.fieldRange
    (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hg : Function.Injective g := by
    intro a b hab
    have h : ι (a : Kb) = ι (b : Kb) := congrArg Subtype.val hab
    exact Subtype.ext (ι.toRingHom.injective h)
  have hQ : MvPolynomial.map g H ≠ 0 := by
    intro h0
    apply hH
    apply MvPolynomial.map_injective g hg
    rw [h0, map_zero]
  have heq : MvPolynomial.aeval β (MvPolynomial.map (ι.toRingHom.comp R.val.toRingHom) H) =
      MvPolynomial.aeval β (MvPolynomial.map g H) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_map]
    rfl
  rw [heq]
  intro h0
  exact hQ (hind.eq_zero_of_aeval_eq_zero _ h0)

theorem aeval_map_mem_adjoin (ι : Kb →ₐ[k] K) {N : ℕ} (β : Fin N → K) (R : Subalgebra k Kb)
    (H : MvPolynomial (Fin N) R) :
    MvPolynomial.aeval β (MvPolynomial.map (ι.toRingHom.comp R.val.toRingHom) H) ∈
      Algebra.adjoin k ((ι '' (R : Set Kb)) ∪ Set.range β) := by
  classical
  rw [MvPolynomial.as_sum H, map_sum, map_sum]
  refine sum_mem fun d _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, Algebra.algebraMap_self,
    RingHom.id_apply]
  have h1 : ι ((H.coeff d : R) : Kb) ∈ Algebra.adjoin k ((ι '' (R : Set Kb)) ∪ Set.range β) :=
    Algebra.subset_adjoin (Set.mem_union_left _ ⟨_, (H.coeff d).2, rfl⟩)
  refine mul_mem h1 ?_
  unfold Finsupp.prod
  refine prod_mem fun i _ => pow_mem ?_ _
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)

theorem spanIn_image_spanIn_singleton (ι : Kb →ₐ[k] K) (R : Subalgebra k K) (x : Kb) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (ι '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R.comap ι) {x}) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {ι x} := by
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (SetLike.mem_coe.1 hy)
    have ha : ι (a : Kb) ∈ R := a.2
    refine Submodule.mem_span_singleton.2 ⟨⟨_, ha⟩, ?_⟩
    change ι (a : Kb) * ι x = ι ((a : Kb) * x)
    rw [map_mul]
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span ⟨x, Submodule.subset_span (Set.mem_singleton x), rfl⟩))
end

end HomogeneousParts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
