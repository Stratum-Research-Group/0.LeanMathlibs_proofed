import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartAndTiltExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedChartsAtPoints
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GoodCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation MonicPolynomialsHaveRoots)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_le_spanIn_of_le {R₁ R : Subalgebra k K} (h : R₁ ≤ R) (S : Set K) : spanIn R₁ S ⊆ spanIn R S := by
  intro x hx
  change x ∈ Submodule.span R₁ S at hx
  change x ∈ Submodule.span R S
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨(a : K), h a.2⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem dominates_trans {R₂ R₁ R₀ : Subalgebra k K} (h₂ : Dominates R₂ R₁) (h₁ : Dominates R₁ R₀) :
    Dominates R₂ R₀ :=
  ⟨le_trans h₁.1 h₂.1, fun _ hx => h₂.2 (h₁.2 hx)⟩

theorem pullback_pullback {V W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ V) :
    pullback V (pullback W J) R = pullback W J R := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ Submodule.span R _ at hx
    have key : Submodule.span R {f | ∃ R₁ ∈ V, Dominates R R₁ ∧ f ∈ pullback W J R₁} ≤
        Submodule.span R {f | ∃ R₂ ∈ W, Dominates R R₂ ∧ f ∈ J R₂} := by
      rw [Submodule.span_le]
      rintro f ⟨R₁, -, hd, hf⟩
      refine spanIn_le_spanIn_of_le hd.1 _ (spanIn_mono ?_ hf)
      rintro g ⟨R₂, h2, hd2, hg⟩
      exact ⟨R₂, h2, dominates_trans hd hd2, hg⟩
    exact key hx
  · intro x hx
    exact Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hx⟩

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact le_localizationAt A q

theorem isUnitIn_of_isUnit {A R : Subalgebra k K} (h : R ∈ spec A) {u : A} (hu : IsUnit u) :
    IsUnitIn R (u : K) := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw' : (u : K) * (w : K) = 1 := by simpa using congrArg (fun z : A => (z : K)) hw
  have hne : (u : K) ≠ 0 := left_ne_zero_of_mul_eq_one hw'
  refine ⟨le_of_mem_spec h u.2, hne, ?_⟩
  rw [inv_eq_of_mul_eq_one_right hw']
  exact le_of_mem_spec h w.2

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def zariskiChartOfSubset {q : ℕ} {π π' : IdealSheaf k K} {U U' : PointSpace k K} (c : ZariskiChart q π U)
    (hU : U ⊆ U') (hπ : ∀ R ∈ spec c.A, π' R = π R) : ZariskiChart q π' U' where
  n := c.n
  S := c.S
  C := c.C
  A := c.A
  chart := c.chart
  sub := c.sub.trans hU
  xA := c.xA
  fch := c.fch
  hx := c.hx
  pi := fun R hR => (hπ R hR).trans (c.pi R hR)
end

section
variable {p : ℕ} [Fact p.Prime] {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀]
  [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}

def IsGoodChart {kb : Type u} [CommRing kb] (red : Λ →+* kb) (FV : EquivariantBoundaryVariety Λ KV l) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (zc : ZariskiChart p (pullback FV.X FV.π) FV.X) (R₀ : Subalgebra Λ KV) : Prop :=
  ∃ D : NaturalChartAtPoint p F₀ N X' V R₀, IsMonomialBaseLift D.B ∧ (∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : KV) ∈ nonUnitsIn R₀) ∧
    DenominatorHasWeightZero p D ∧ (KerLeKerReduction red zc → KerLeKerReduction red D.c) ∧ (∀ i ∈ zc.C.xs, ((zc.xA i : zc.A) : KV) ∈ nonUnitsIn R₀) ∧
    ∃ (eS : D.c.S ≃+* zc.S) (hn : D.c.n = zc.n), (∀ i, eS (D.c.C.coord i) = zc.C.coord (Fin.cast hn i)) ∧
      (∀ i, zc.C.α (Fin.cast hn i) = D.c.C.α i) ∧ D.c.A = zc.A ∧
      (∀ (a : D.c.A) (a' : zc.A) (s : D.c.S), (a : KV) = a' → D.c.fch.ι a = Ideal.Quotient.mk _ s →
        zc.fch.ι a' = Ideal.Quotient.mk _ (eS s)) ∧ (∀ i, i ∈ D.c.C.xs ↔ Fin.cast hn i ∈ zc.C.xs)

theorem pullback_boundaryIdeal_eq (FV : EquivariantBoundaryVariety Λ KV l) (F₀ : EquivariantBoundaryVariety Λ K₀ 0) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV) (V : PointSpace Λ KV)
    (hX : FV.X = V) (hπ : FV.π = pullback X'.F.X X'.F.π) {R₀ : Subalgebra Λ KV} (hR : R₀ ∈ V) :
    pullback FV.X FV.π R₀ = pullback X'.F.X X'.F.π R₀ := by
  rw [hX, hπ]
  exact pullback_pullback hR

theorem exists_isGoodChart_of_one_not_mem_pullback {kb : Type u} [CommRing kb] (red : Λ →+* kb) (FV : EquivariantBoundaryVariety Λ KV l) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV)
    (V : PointSpace Λ KV) (hX : FV.X = V) (hG : FV.G = X'.F.G) (hπ : FV.π = pullback X'.F.X X'.F.π)
    (hNaturalChartsCoverBoundary : NaturalChartsCoverBoundaryWithWeightZero p F₀ N X' V) :
    ∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : ZariskiChart p (pullback FV.X FV.π) FV.X, IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ IsGoodChart red FV F₀ N X' V zc R₀ := by
  intro R₀ hR h1
  have hRV : R₀ ∈ V := hX ▸ hR
  rw [pullback_boundaryIdeal_eq FV _ X' V hX hπ hRV] at h1
  obtain ⟨D, hm, hxs, hh⟩ := hNaturalChartsCoverBoundary R₀ hRV h1
  refine ⟨zariskiChartOfSubset D.c (by rw [hX]) (fun R hR' => pullback_boundaryIdeal_eq FV _ X' V hX hπ (D.c.sub hR')), ?_, D.mem, D, hm, hxs, hh, id, hxs,
    RingEquiv.refl _, rfl, fun i => rfl, fun i => rfl, rfl, fun a a' s h h' => ?_, fun i => Iff.rfl⟩
  · rw [IsHomogeneousZariskiChart, hG]
    exact ⟨D.inv, D.𝒢, D.hwt, D.hσ⟩
  · rw [← show a = a' from Subtype.ext h]
    exact h'
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GoodCharts
