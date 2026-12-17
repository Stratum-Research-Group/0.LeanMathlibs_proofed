import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdealLiftsOfRefinedTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartComap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem globalSeminorm_zero (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem mem_and_globalSeminorm_le_of_mem_spanIn (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {S : Set K}
    (hSR : S ⊆ R) (M : ℝ) (hM0 : 0 ≤ M) (hb : ∀ s ∈ S, w.v s ≤ M) :
    ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S, f ∈ R ∧ w.v f ≤ M := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact ⟨hSR hy, hb y hy⟩
  | zero => exact ⟨R.zero_mem, by rw [globalSeminorm_zero]; exact hM0⟩
  | add y z _ _ ihy ihz =>
    exact ⟨R.add_mem ihy.1 ihz.1, (w.add _ (hc.1 ihy.1) _ (hc.1 ihz.1)).trans (max_le ihy.2 ihz.2)⟩
  | smul c y _ ih =>
    change (c : K) * y ∈ R ∧ w.v ((c : K) * y) ≤ M
    refine ⟨R.mul_mem c.2 ih.1, ?_⟩
    rw [w.mul _ (hc.1 c.2) _ (hc.1 ih.1)]
    have h1 := (hc.2 c c.2).1
    nlinarith [w.nonneg (c : K), w.nonneg y]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem localSeminorm_zero (w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

theorem mem_and_localSeminorm_le_of_mem_spanIn (w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) {R : Subalgebra k K} (hc : w.IsCentredAt R) {S : Set K}
    (hSR : S ⊆ R) (M : ℝ) (hM0 : 0 ≤ M) (hb : ∀ s ∈ S, w.v s ≤ M) :
    ∀ f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S, f ∈ R ∧ w.v f ≤ M := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact ⟨hSR hy, hb y hy⟩
  | zero => exact ⟨R.zero_mem, by rw [localSeminorm_zero]; exact hM0⟩
  | add y z _ _ ihy ihz =>
    exact ⟨R.add_mem ihy.1 ihz.1, (w.add _ (hc.1 ihy.1) _ (hc.1 ihz.1)).trans (max_le ihy.2 ihz.2)⟩
  | smul c y _ ih =>
    change (c : K) * y ∈ R ∧ w.v ((c : K) * y) ≤ M
    refine ⟨R.mul_mem c.2 ih.1, ?_⟩
    rw [w.mul _ (hc.1 c.2) _ (hc.1 ih.1)]
    have h1 := (hc.2 c c.2).1
    nlinarith [w.nonneg (c : K), w.nonneg y]

theorem isCentredAt_of_dominates (w : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) {R R₁ : Subalgebra k K} (hc : w.IsCentredAt R)
    (hd : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R₁) : w.IsCentredAt R₁ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hU
    exact h ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro h hU
    exact (hd.2 ⟨hf, h⟩).2 hU

theorem idealNorm_congr {W : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {w w' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K}
    (hR : w.R = w'.R) (hv : ∀ f, w.v f = w'.v f) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w' := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm.IsCentredAt
  simp only [hR, hv]
end

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

theorem isUnitIn_comap_iff (ib : Kb →ₐ[kb] K) (R : Subalgebra kb K) (x : Kb) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (R.comap ib) x ↔ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (ib x) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero_iff ib ib.toRingHom.injective]

def restrictSeminormPoint (ib : Kb →ₐ[kb] K) (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm kb Kb where
  R := ζ.R.comap ib
  v := fun f => ζ.v (ib f)
  junk := fun x hx => ζ.junk _ hx
  nonneg := fun x => ζ.nonneg _
  one := by simp only [map_one]; exact ζ.one
  mul := fun x hx y hy => by simp only [map_mul]; exact ζ.mul _ hx _ hy
  add := fun x hx y hy => by simp only [map_add]; exact ζ.add _ hx _ hy
  triv := fun c => by simp only [AlgHom.commutes]; exact ζ.triv c
  supp := fun x hx => by
    exact (ζ.supp _ hx).trans (not_congr (isUnitIn_comap_iff ib ζ.R x).symm)

theorem hasCenterOn_restrictSeminormPoint_comap (ib : Kb →ₐ[kb] K) (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K) {R : Subalgebra kb K} (hc : ζ.HasCenterOn R) :
    (restrictSeminormPoint ib ζ).IsCentredAt (R.comap ib) := by
  refine ⟨fun x hx => hc.1 hx, fun f hf => ⟨(hc.2 _ hf).1, ?_⟩⟩
  exact ((hc.2 _ hf).2).trans (not_congr (isUnitIn_comap_iff ib R f).symm)

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
section
variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ}
theorem adjoin_union_singleton_eq_of_mem {S : Set K} {c : K} (hc : c ∈ Algebra.adjoin k S) :
    Algebra.adjoin k (S ∪ {c}) = Algebra.adjoin k S :=
  le_antisymm (Algebra.adjoin_le (Set.union_subset Algebra.subset_adjoin (Set.singleton_subset_iff.2 hc)))
    (Algebra.adjoin_mono Set.subset_union_left)

theorem productChart_zero_eq_one (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) :
    productChart ι β A 0 = productChart ι β A 1 := by
  unfold productChart
  rw [inv_zero, inv_one, adjoin_union_singleton_eq_of_mem (zero_mem _), adjoin_union_singleton_eq_of_mem (one_mem _)]

theorem aeval_map_mem_adjoin_of_coeff_mem (ι : Kb →ₐ[k] K) (β : Fin N → K) (A : Subalgebra k Kb) (P : MvPolynomial (Fin N) Kb)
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

end
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}
theorem comap_mem_tiltFrame_space (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) {R : Subalgebra kb yy.A.K} (hR : R ∈ yy.A.F.X) :
    R.comap yy.ib ∈ yy.tiltData.T.Fb.X := by
  obtain ⟨i, hi⟩ := yy.D.cover R hR
  rw [yy.prod.A_eq i] at hi
  obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
  refine (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)).2.1 ?_
  by_cases h0 : yy.prod.hh i = 0
  · rw [h0] at hi
    replace hi : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb 0) := hi
    rw [productChart_zero_eq_one] at hi
    exact WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ (one_mem _) one_ne_zero hi
  · exact WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ (hP0 ▸ aeval_map_mem_adjoin_of_coeff_mem _ _ _ P0 hP0c) h0 hi
end

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
