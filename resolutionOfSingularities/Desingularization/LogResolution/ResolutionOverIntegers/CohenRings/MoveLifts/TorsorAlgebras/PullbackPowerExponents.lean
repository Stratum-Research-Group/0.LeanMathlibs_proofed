import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartLiftsOfMoves
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DictionaryInput
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltDictionary
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV}

theorem coordinate_mem_nonUnitsIn_basePoint [FaithfulSMul Λ KV] {ek : IsSurjectiveReductionWithKernel p red t} {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV]
    {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (k : Fin L.doubleChart.zc.n) (hk : k ∈ L.doubleChart.P.J) :
    ((L.doubleChart.zc.xA k : L.doubleChart.zc.A) : KV) ∈ nonUnitsIn L.doubleChart.R0 := by
  have hk' : k ∈ L.doubleChart.zc.C.xs := L.hJ ▸ hk
  have hc : Fin.cast L.hn (Fin.cast L.hn.symm k) = k := Fin.ext rfl
  have h1 := L.tauData.xsR _ ((L.hxs _).mpr (hc.symm ▸ hk'))
  let a' : L.doubleChart.zc.A := ⟨(L.tauData.c.xA (Fin.cast L.hn.symm k) : KV), L.hA.le (L.tauData.c.xA (Fin.cast L.hn.symm k)).2⟩
  have h2 := L.hσ _ a' _ rfl (L.tauData.c.hx (Fin.cast L.hn.symm k))
  rw [L.ht, hc, ← L.doubleChart.zc.hx] at h2
  have h3 := (L.doubleChart.zc.fch.modπ 1).2 (a' - L.doubleChart.zc.xA k) ⟨0, by rw [map_sub, h2, sub_self, mul_zero, map_zero]⟩
  rw [pow_one] at h3
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h3
  have hle : L.doubleChart.zc.A ≤ L.doubleChart.R0 := le_of_mem_spec L.doubleChart.R0_mem
  have : IsLocalRing L.doubleChart.R0 := by
    obtain ⟨q, hq, e⟩ := L.doubleChart.R0_mem
    exact e ▸ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hq)
  have hπ : (((∏ i, L.doubleChart.zc.xA i ^ L.doubleChart.zc.C.α i : L.doubleChart.zc.A)) : KV) ∈ nonUnitsIn L.doubleChart.R0 :=
    ⟨hle (Subtype.property _), fun hu => L.doubleChart.R0_bd (by
      rw [L.doubleChart.zc.pi _ L.doubleChart.R0_mem]; exact one_mem_span_of_mem_span_of_isUnitIn (Submodule.subset_span rfl) hu)⟩
  refine ⟨hle (Subtype.property _), fun hu => one_not_mem_spanIn_of_subset_nonUnitsIn (R := L.doubleChart.R0)
    (S := {(a' : KV), (((∏ i, L.doubleChart.zc.xA i ^ L.doubleChart.zc.C.α i : L.doubleChart.zc.A)) : KV)}) ?_ (one_mem_span_of_mem_span_of_isUnitIn ?_ hu)⟩
  · rintro x (rfl | rfl)
    exacts [h1, hπ]
  · have e : ((L.doubleChart.zc.xA k : L.doubleChart.zc.A) : KV) = (a' : KV) - (⟨c, hle c.2⟩ : L.doubleChart.R0) •
        (((∏ i, L.doubleChart.zc.xA i ^ L.doubleChart.zc.C.α i : L.doubleChart.zc.A)) : KV) := by
      have := congrArg Subtype.val hc
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] at this
      rw [show ((⟨c, hle c.2⟩ : L.doubleChart.R0) : KV) = c from rfl, this]; ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))

theorem exists_exponent_eq_mul_of_pullback_eq_pow (F : EquivariantBoundaryVariety Λ KV l) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (hr : 0 < r₀)
    (hTv : ∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback F.X F.π R = spanIn R {g ^ r₀}) (hX : FV.X = V)
    (hπ : FV.π = pullback F.X F.π) : ∃ γ : Fin TD.r → ℕ, ∀ a, TD.α a = r₀ * γ a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := TD.clauses
  obtain ⟨γ, hγ, -⟩ := h Tv r₀ hr (by
    intro R hR
    rw [hX] at hR
    obtain ⟨g, h1, h2⟩ := hTv R hR
    exact ⟨g, h1, by rw [hX, hπ, pullback_pullback_of_mem hR]; exact h2⟩)
  exact ⟨γ, hγ⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.DictionaryInput
