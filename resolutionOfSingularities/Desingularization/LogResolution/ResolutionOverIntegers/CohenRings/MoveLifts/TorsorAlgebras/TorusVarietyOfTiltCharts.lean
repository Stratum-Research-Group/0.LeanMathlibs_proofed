import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorusWeightAtlas
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ChartDataOfInput
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CoordinateSystem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RationalModuloPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusVarietyExistence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace TiltChartMixedData

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem pullback_pullback_of_mem (W W' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (J : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) {R : Subalgebra k K} (hR : R ∈ W') :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J) R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback W J R := by
  apply Set.Subset.antisymm
  · unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    refine Submodule.span_le.2 ?_
    rintro f ⟨R1, -, ⟨hle, hnu⟩, hf⟩
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span R {f | ∃ R2 ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R2 ∧
      f ∈ J R2}) ?_ ?_ ?_ ?_ hf
    · rintro x ⟨R2, hR2, ⟨hle2, hnu2⟩, hx⟩
      exact Submodule.subset_span ⟨R2, hR2, ⟨hle2.trans hle, hnu2.trans hnu⟩, hx⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h : a • x = (⟨a, hle a.2⟩ : R) • x := rfl
      rw [h]
      exact Submodule.smul_mem _ _ hx
  · unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
    refine Submodule.span_le.2 ?_
    intro f hf
    exact Submodule.subset_span ⟨R, hR, ⟨le_refl R, subset_refl _⟩, Submodule.subset_span hf⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem productChart_id_fin_zero_one (A : Subalgebra k K) (β : Fin 0 → K) : productChart (AlgHom.id k K) β A 1 = A := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x ((⟨y, hy, rfl⟩ | ⟨b, -⟩) | hx)
    · exact hy
    · exact Fin.elim0 b
    · rw [Set.mem_singleton_iff, inv_one] at hx
      rw [hx]
      exact A.one_mem
  · intro x hx
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

theorem comap_algHom_id (R : Subalgebra k K) : R.comap (AlgHom.id k K) = R := Subalgebra.ext fun _ => Iff.rfl

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S := by
  show (Submodule.span R (Submodule.span R S : Set K) : Set K) = _
  rw [Submodule.span_eq]
  rfl

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV}

theorem isGradedSubalgebra_of_component_le (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb TD.Kb (j + TD.r)) (hpc : ∀ l f, f ∈ TD.T.Fb.G.pc l → f ∈ G.pc l)
    {A : Subalgebra kb TD.Kb} (hA : TD.T.Fb.G.IsHomogeneous A) : G.IsGradedSubalgebra A :=
  le_trans hA (iSup_mono fun l => inf_le_inf_right _ (fun f hf => hpc l f hf))

theorem boundaryIdeal_tiltFrame_eq_spanIn_prod [Desingularization.LogResolution.FFiniteCharPos kb] {R : Subalgebra kb TD.Kb} (hR : R ∈ TD.T.Fb.X) :
    TD.T.Fb.π R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {∏ i, TD.tiltCoord i ^ TD.α i} := by
  obtain ⟨-, -, -, -, -, -, -, h6, -, -, -, -, -, -, h13, -, h15, -⟩ := TD.clauses
  obtain ⟨F0, hF0X, -, -⟩ := existsTorusVarietyWithSameBoundary kb TD.Kb TD.T.Fb
  obtain ⟨S, -, -, -, hS⟩ := TD.T.Fb.idl TD.AAb h13 (h15 ▸ le_rfl)
  have hset : {f | ∃ R' ∈ TD.T.Fb.X, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R' ∧ f ∈ TD.T.Fb.π R'} = TD.T.Fb.π R := by
    ext f
    refine ⟨?_, fun hf => ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩⟩
    rintro ⟨R', hR', hd, hf⟩
    rwa [TiltFrameReduction.ChartRadius.eq_of_dominates F0.var (hF0X ▸ hR) (hF0X ▸ hR') hd]
  rw [← h6 R hR]
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback
  rw [hset, hS R (h15 ▸ hR)]
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [Submodule.span_eq]

theorem exists_torusVarietyWithBoundary_of_tiltCharts [Desingularization.LogResolution.FFiniteCharPos kb] {ek : IsSurjectiveReductionWithKernel p red t} {m : ℕ} (CD : Fin m → TiltChart TD ek)
    (hm : 0 < m) :
    ∃ F' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb TD.Kb (j + TD.r),
      (∀ R ∈ F'.X, ∃ a, R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb) ∧ (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb ⊆ F'.X) ∧
      (∀ l f, f ∈ TD.T.Fb.G.pc l → f ∈ F'.G.pc l) ∧
      (∀ R ∈ F'.X, F'.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {∏ i, TD.tiltCoord i ^ TD.α i}) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F' := by
  classical
  obtain ⟨F0, hF0X, hF0π, hF0pc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsTorusVarietyWithSameBoundary kb TD.Kb TD.T.Fb
  set S : Finset (Subalgebra kb TD.Kb × TD.Kb) := Finset.univ.image (fun a => ((CD a).D.Rb, (1 : TD.Kb))) with hS
  have hmemS : ∀ Ah ∈ S, ∃ a, ((CD a).D.Rb, (1 : TD.Kb)) = Ah := by
    intro Ah h
    obtain ⟨a, -, h⟩ := Finset.mem_image.1 h
    exact ⟨a, h⟩
  have hRbX : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD a).D.Rb ⊆ TD.T.Fb.X := fun a => (TD.T.chRb _ (CD a).mem).2.1
  obtain ⟨F', hX', hpc', -, hπ', hpp⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChartsFormBoundaryVariety kb TD.Kb TD.Kb F0 (AlgHom.id kb TD.Kb)
    (Fin.elim0 : Fin 0 → TD.Kb) (Fin.elim0 : Fin 0 → Fin (j + TD.r) → ℤ) S algebraicIndependent_empty_type
    (eq_top_iff.2 fun x _ => IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩))
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hm⟩)⟩ (by
      intro Ah hAh
      obtain ⟨a, rfl⟩ := hmemS Ah hAh
      refine ⟨(TD.T.chRb _ (CD a).mem).1,
        le_trans (CD a).invRb (iSup_mono fun l => inf_le_inf_right _ (le_of_eq (hF0pc l).symm)),
        hF0X ▸ hRbX a, one_ne_zero, Subalgebra.one_mem _, 1, by simp, ?_⟩
      intro d _
      refine ⟨0, ?_, by simp⟩
      rw [MvPolynomial.coeff_one]
      split_ifs
      · exact F0.G.one
      · exact zero_mem _)
  have hX : ∀ R ∈ F'.X, ∃ a, R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb := by
    intro R hR
    rw [hX'] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨Ah, hAh, hR⟩ := hR
    obtain ⟨a, rfl⟩ := hmemS Ah hAh
    exact ⟨a, by rwa [productChart_id_fin_zero_one] at hR⟩
  have hπ : ∀ R ∈ F'.X, F'.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {∏ i, TD.tiltCoord i ^ TD.α i} := by
    intro R hR
    obtain ⟨a, ha⟩ := hX R hR
    rw [(hπ' R hR).2, comap_algHom_id, AlgHom.coe_id, Set.image_id, hF0π, boundaryIdeal_tiltFrame_eq_spanIn_prod (hRbX a ha), spanIn_spanIn]
  refine ⟨F', hX, ?_, fun l f hf => hpc' l f (by rw [hF0pc]; exact hf), hπ, hpp ?_⟩
  · intro a R hR
    rw [hX', Set.mem_iUnion₂]
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a), by rwa [productChart_id_fin_zero_one]⟩
  · intro R hR
    rw [hF0X] at hR
    exact ⟨_, by rw [hF0π, boundaryIdeal_tiltFrame_eq_spanIn_prod hR]; rfl⟩

end TiltChartMixedData

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
