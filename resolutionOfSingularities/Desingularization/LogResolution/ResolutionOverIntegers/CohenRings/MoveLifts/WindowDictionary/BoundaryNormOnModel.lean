import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartComap
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

section
variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}

theorem adjoin_union_singleton_eq_of_mem {S : Set K} {c : K} (hc : c ∈ Algebra.adjoin k S) :
    Algebra.adjoin k (S ∪ {c}) = Algebra.adjoin k S :=
  le_antisymm
    (Algebra.adjoin_le (Set.union_subset Algebra.subset_adjoin (Set.singleton_subset_iff.2 hc)))
    (Algebra.adjoin_mono Set.subset_union_left)

theorem productChart_zero_eq_one (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) :
    productChart ι β A 0 = productChart ι β A 1 := by
  unfold productChart
  rw [inv_zero, inv_one, adjoin_union_singleton_eq_of_mem (zero_mem _), adjoin_union_singleton_eq_of_mem (one_mem _)]

theorem aeval_map_mem_adjoinVars (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb)
    (P : MvPolynomial (Fin N) Kb)
    (hP : ∀ d, P.coeff d ∈ A) :
    MvPolynomial.aeval β (MvPolynomial.map ι.toRingHom P) ∈ WeightedProductChart.adjoinVars ι β A := by
  unfold WeightedProductChart.adjoinVars
  have hβ : ∀ i, β i ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β) := fun i =>
    Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Subalgebra.sum_mem
  intro d _
  apply Subalgebra.mul_mem
  · rw [MvPolynomial.coeff_map, Algebra.algebraMap_self, RingHom.id_apply]
    exact Algebra.subset_adjoin (Or.inl ⟨_, hP d, rfl⟩)
  · apply Subalgebra.prod_mem
    intro i _
    exact Subalgebra.pow_mem _ (hβ i) _

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
end

theorem boundaryNormEqMonomialOnModel : BoundaryNormEqMonomialOnModel.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy z ζ τP hζ hzw hτr
  classical
  set g : yy.tiltData.Kb := ∏ i, yy.tiltData.tiltCoord i ^ yy.tiltData.α i with hg
  have key : ∀ R ∈ yy.A.F.X, ζ.HasCenterOn R →
      yy.ib g ∈ yy.A.F.π R ∧ ∀ f ∈ yy.A.F.π R, ζ.v f ≤ ζ.v (yy.ib g) := by
    intro R hR hc
    obtain ⟨i, hi⟩ := yy.D.cover R hR
    rw [yy.prod.A_eq i] at hi
    obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
    have hDC := yy.prod.tiltChart_mem i
    have hcomap : R.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.prod.tiltChart i).Rb := by
      by_cases h0 : yy.prod.hh i = 0
      · rw [h0, productChart_zero_eq_one] at hi
        exact WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ (one_mem _) one_ne_zero hi
      · exact WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _
          (hP0 ▸ aeval_map_mem_adjoinVars _ _ _ P0 hP0c) h0 hi
    have hRb : R.comap yy.ib ∈ yy.tiltData.T.Fb.X := (yy.tiltData.T.chRb _ hDC).2.1 hcomap
    have h7 := yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ hRb
    obtain ⟨-, ⟨e, -, hxX⟩, -⟩ :=
      yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hDC
    have hXb : ∀ a, yy.ib (yy.tiltData.tiltCoord a) ∈ R := fun a => by
      rw [show yy.tiltData.tiltCoord a = _ from (hxX a).2.1.symm]
      exact le_of_mem_spec hi
        (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, ((yy.prod.tiltChart i).XRb (e a)).2, rfl⟩)))
    have hgR : yy.ib g ∈ R := by
      rw [hg, map_prod]
      exact prod_mem fun a _ => by rw [map_pow]; exact pow_mem (hXb a) _
    have hπ : yy.A.F.π R =
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R.comap yy.ib) {g}) := by
      rw [yy.prod.π_eq R hR, h7]
    rw [hπ]
    refine ⟨Submodule.subset_span ⟨g, Submodule.subset_span rfl, rfl⟩, fun f hf => ?_⟩
    have hsub : ∀ y ∈ yy.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R.comap yy.ib) {g},
        y ∈ Submodule.span R {yy.ib g} := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine Submodule.mem_span_singleton.2 ⟨⟨yy.ib r, r.2⟩, ?_⟩
      simp [Subalgebra.smul_def, map_mul]
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.span_le.2 hsub hf)
    rw [Subalgebra.smul_def, smul_eq_mul, ζ.mul _ (hc.1 r.2) _ (hc.1 hgR)]
    exact mul_le_of_le_one_left (ζ.nonneg _) (hc.2 r r.2).1
  have hval : ζ.v (yy.ib g) = τP.seminorm g := by
    obtain ⟨-, hzv⟩ := hzw
    obtain ⟨hτR, hτη⟩ := hτr
    rw [hzv]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    by_cases hgm : g ∈ τP.R
    · have hg' : yy.ib g ∈ z.1.R := by rw [hτR] at hgm; exact hgm
      rw [dif_pos hg', dif_pos hgm, hτη g hgm hg']
    · have hg' : yy.ib g ∉ z.1.R := fun h => hgm (by rw [hτR]; exact h)
      rw [dif_neg hg', dif_neg hgm]
  obtain ⟨-, -, R0, hR0, hc0⟩ := hζ
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm _ _ ζ = _
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm
  rw [← hval]
  apply IsGreatest.csSup_eq
  refine ⟨⟨R0, hR0, hc0, _, (key R0 hR0 hc0).1, rfl⟩, ?_⟩
  rintro t ⟨R, hR, hc, f, hf, rfl⟩
  exact (key R hR hc).2 f hf

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
