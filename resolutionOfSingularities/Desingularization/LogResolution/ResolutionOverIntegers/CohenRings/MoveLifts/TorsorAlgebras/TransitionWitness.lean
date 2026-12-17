import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartAlgebraInclusion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem mem_span_monomial_of_reduction_eq_zero (c : ZariskiChart p π U) {r : c.A} (h : reductionModPMonomial c r = 0) : r ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} := by
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (c.fch.ι r)
  have h1 : (Ideal.Quotient.mk (Ideal.span {(p : c.S), ∏ i, c.C.coord i ^ c.C.α i}) z) = 0 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_eq_quotient_mk_of_eq c hz]; exact h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h1
  obtain ⟨u, v, huv⟩ := h1
  have h2 := (c.fch.modπ 1).2 r ⟨u * c.C.g + v, ?_⟩
  · simpa using h2
  · rw [← hz, ← huv, pow_one, Ideal.Quotient.eq]
    have e : u * (p : c.S) + v * ∏ i, c.C.coord i ^ c.C.α i - c.C.monomial * (u * c.C.g + v) = u * c.C.definingEquation p := by
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]; ring
    rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem exists_homogeneous_subalgebra_lift (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {w : Fin l → ℤ} {s : L.tauData.c.S} (hs : s ∈ L.tauData.𝒢.𝒜 w) :
    ∃ a : L.tauData.c.A, ((a : L.tauData.c.A) : KV) ∈ X'.F.G.pc w ∧
      (Ideal.Quotient.mk _ s : QuotientPMonomial p L.tauData.c.C) = reductionModPMonomial L.tauData.c a := by
  obtain ⟨a, ha, y, hy⟩ := L.tauData.hσ.2 w s hs 1
  refine ⟨a, ha, ?_⟩
  have h0 : (Ideal.Quotient.mk (Ideal.span {(p : L.tauData.c.S), ∏ i, L.tauData.c.C.coord i ^ L.tauData.c.C.α i})
      (L.tauData.c.C.monomial ^ 1 * y)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (by rw [pow_one]; exact Ideal.subset_span (Or.inr rfl)))
  have e := congrArg (factorToModPMonomial p L.tauData.c.C) hy
  rw [map_sub] at e
  have e1 : factorToModPMonomial p L.tauData.c.C (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ s := rfl
  have e2 : factorToModPMonomial p L.tauData.c.C (Ideal.Quotient.mk _ (L.tauData.c.C.monomial ^ 1 * y)) = Ideal.Quotient.mk _ (L.tauData.c.C.monomial ^ 1 * y) := rfl
  rw [e1, e2, h0, sub_eq_zero] at e
  exact e

theorem mk_quotientPMonomial_map_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {s s' : L.tauData.c.S}
    (h : (Ideal.Quotient.mk _ s : QuotientPMonomial p L.tauData.c.C) = Ideal.Quotient.mk _ s') :
    (Ideal.Quotient.mk _ (L.eS s) : QuotientPMonomial p L.doubleChart.zc.C) = Ideal.Quotient.mk _ (L.eS s') := by
  rw [Ideal.Quotient.eq] at h ⊢
  have h3 := Ideal.mem_map_of_mem L.eS h
  have ex : L.eS (∏ i, L.tauData.c.C.coord i ^ L.tauData.c.C.α i) = ∏ i, L.doubleChart.zc.C.coord i ^ L.doubleChart.zc.C.α i :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.monomial_image_eq_prod_pow L
  rw [Ideal.map_span, Set.image_pair, map_natCast, ex, map_sub] at h3
  exact h3

theorem reduction_eq_of_reduction_eq (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {a a' : L.tauData.c.A} (h : reductionModPMonomial L.tauData.c a = reductionModPMonomial L.tauData.c a') :
    reductionModPMonomial L.doubleChart.zc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L a) = reductionModPMonomial L.doubleChart.zc (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L a') := by
  obtain ⟨s₀, hs₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L.tauData.c a
  obtain ⟨s₁, hs₁⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L.tauData.c a'
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_toZariskiChart_eq L (y := 0) (by rw [mul_zero, sub_zero, hs₀]),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_toZariskiChart_eq L (y := 0) (by rw [mul_zero, sub_zero, hs₁])]
  refine mk_quotientPMonomial_map_eq L ?_
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_eq_quotient_mk_of_eq _ hs₀, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_eq_quotient_mk_of_eq _ hs₁, h]

theorem residueMap_eq_of_mk_eq_reduction (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {s : L.tauData.c.S} {a : L.tauData.c.A}
    (h : (Ideal.Quotient.mk _ s : QuotientPMonomial p L.tauData.c.C) = reductionModPMonomial L.tauData.c a) :
    L.residueMapOnChartRing s = L.doubleChart.q (ofChartAlgebra p L.doubleChart.zc L.doubleChart.P.J L.doubleChart.P.numUnmatched (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L a)) := by
  obtain ⟨s₀, hs₀⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.exists_quotient_mk_eq_toQuotient L.tauData.c a
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_toZariskiChart_eq L (y := 0) (by rw [mul_zero, sub_zero, hs₀])
  have h2 : (Ideal.Quotient.mk _ s : QuotientPMonomial p L.tauData.c.C) = Ideal.Quotient.mk _ s₀ :=
    h.trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.reduction_eq_quotient_mk_of_eq _ hs₀)
  have h4 := mk_quotientPMonomial_map_eq L h2
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.residueMapOnChartRing, ofChartRing, ofChartAlgebra, h1, h4]

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem mul_mem_nonUnitsIn {R : Subalgebra Λ TD.Kh} [IsLocalRing R] {x y : TD.Kh} (hx : x ∈ R) (hy : y ∈ nonUnitsIn R) :
    x * y ∈ nonUnitsIn R := by
  refine ⟨mul_mem hx hy.1, fun hU => hy.2 ?_⟩
  have u := isUnit_of_isUnitIn (x := ⟨_, mul_mem hx hy.1⟩) hU
  have e : (⟨_, mul_mem hx hy.1⟩ : R) = ⟨x, hx⟩ * ⟨y, hy.1⟩ := rfl
  rw [e] at u
  exact isUnitIn_of_isUnit (x := ⟨y, hy.1⟩) (isUnit_of_mul_isUnit_right u)

theorem embedding_monomial_mem_nonUnitsIn (CD : TiltChart TD ek) {Q : Ideal TD.AA} (hQ : Q.IsPrime) (hXQ : chartMonomial TD ∈ Q)
    {R₁ : Subalgebra Λ KV} (hR₁ : R₁ ∈ spec CD.zc.A)
    (d₁ : (∀ x ∈ R₁, TD.ι x ∈ localizationAt TD.AA Q) ∧ ∀ x ∈ nonUnitsIn R₁, TD.ι x ∈ nonUnitsIn (localizationAt TD.AA Q)) :
    TD.ι (((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A)) : KV) ∈ nonUnitsIn (localizationAt TD.AA Q) := by
  obtain ⟨-, -, -, -, -, -, hpullA, -, hpullι, -, -, -, -, hXA, -⟩ := TD.clauses
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt (k := Λ) hQ
  have hR : localizationAt TD.AA Q ∈ TD.T.F.X := by rw [hXA]; exact ⟨Q, hQ, rfl⟩
  have hx : (((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A)) : KV) ∈ pullback FV.X FV.π R₁ := by
    rw [CD.zc.pi R₁ hR₁]; exact Submodule.subset_span rfl
  have hι : TD.ι (((∏ i, CD.zc.xA i ^ CD.zc.C.α i : CD.zc.A)) : KV) ∈ pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA Q) := by
    rw [hpullι _ hR R₁ (CD.zc.sub hR₁) d₁.1 d₁.2]; exact Submodule.subset_span ⟨_, hx, rfl⟩
  rw [hpullA _ hR] at hι
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show _ ∈ Submodule.span _ _ from hι)
  rw [← hc, Subalgebra.smul_def]
  refine mul_mem_nonUnitsIn c.2 ⟨(show (∏ i, ((TD.XA i : TD.AA) : TD.Kh) ^ TD.α i) ∈ localizationAt TD.AA Q by
    rw [← coe_chartMonomial]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt TD.AA Q (chartMonomial TD).2), ?_⟩
  rw [← coe_chartMonomial]
  exact fun hU => (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ (chartMonomial TD)).1 hU hXQ

theorem isUnitIn_localizationAt_of_reduction_eq (CD : TiltChart TD ek) {Q : Ideal TD.AA} (hQ : Q.IsPrime) (hXQ : chartMonomial TD ∈ Q)
    {R₁ : Subalgebra Λ KV} (hR₁ : R₁ ∈ spec CD.zc.A)
    (d₁ : (∀ x ∈ R₁, TD.ι x ∈ localizationAt TD.AA Q) ∧ ∀ x ∈ nonUnitsIn R₁, TD.ι x ∈ nonUnitsIn (localizationAt TD.AA Q))
    {au ah : CD.zc.A} (h : reductionModPMonomial CD.zc ah = reductionModPMonomial CD.zc au) (hU : IsUnitIn R₁ (au : KV)) :
    IsUnitIn (localizationAt TD.AA Q) (TD.ι (ah : KV)) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt (k := Λ) hQ
  have hk : reductionModPMonomial CD.zc (ah - au) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (mem_span_monomial_of_reduction_eq_zero CD.zc hk)
  have e0 : ah = au + c * ∏ i, CD.zc.xA i ^ CD.zc.C.α i := by rw [hc]; ring
  have hcR : (c : KV) ∈ R₁ := by
    obtain ⟨P, -, rfl⟩ := hR₁
    exact Algebra.subset_adjoin (Or.inl c.2)
  have hN := mul_mem_nonUnitsIn (R := localizationAt TD.AA Q) (d₁.1 _ hcR) (embedding_monomial_mem_nonUnitsIn CD hQ hXQ hR₁ d₁)
  have hUu : IsUnitIn (localizationAt TD.AA Q) (TD.ι (au : KV)) := by
    refine ⟨d₁.1 _ hU.1, by rw [map_ne_zero]; exact hU.2.1, ?_⟩
    rw [← map_inv₀]; exact d₁.1 _ hU.2.2
  have hmem : TD.ι (ah : KV) ∈ localizationAt TD.AA Q := by
    rw [e0, Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]
    exact add_mem hUu.1 hN.1
  refine isUnitIn_of_isUnit (x := ⟨_, hmem⟩) ?_
  by_contra hn
  have h2 : ¬ IsUnit (-(⟨_, hN.1⟩ : localizationAt TD.AA Q)) := by
    rw [IsUnit.neg_iff]; exact fun hu => hN.2 (isUnitIn_of_isUnit hu)
  apply IsLocalRing.nonunits_add hn h2
  have e : (⟨_, hmem⟩ : localizationAt TD.AA Q) + -(⟨_, hN.1⟩ : localizationAt TD.AA Q) = ⟨_, hUu.1⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_neg]
    rw [e0, Subalgebra.coe_add, Subalgebra.coe_mul, map_add, map_mul]; ring
  rw [e]; exact isUnit_of_isUnitIn hUu

end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

structure TransitionWitness (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (wa : Fin (l + TD.r) → ℤ) : Type u where
  d : L₁.tauData.c.S
  Jn : Matrix (Fin L₂.tauData.cB.n) (Fin L₁.tauData.cB.n) L₁.tauData.c.S
  m : ℕ
  w : Fin l → ℤ
  hJ : IsBaseTransitionMatrix L₁.tauData L₂.tauData d Jn m
  n : ℕ
  B : TD.AAb
  hBw : (B : TD.Kb) ∈ TD.T.Fb.G.pc (extendWeight l TD.r w + n • wa)
  hBq : L₁.residueMapOnChartRing d * Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L₁.doubleChart L₁.doubleChart.hb) ^ n = Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L₁.doubleChart B)
  n' : ℕ
  matrixLift : Matrix (Fin L₂.tauData.cB.n) (Fin L₁.tauData.cB.n) TD.AAb
  hNBw : ∀ i k, (matrixLift i k : TD.Kb) ∈ TD.T.Fb.G.pc (extendWeight l TD.r (m • w) + n' • wa)
  hNBq : ∀ i k, L₁.residueMapOnChartRing (Jn i k) * Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L₁.doubleChart L₁.doubleChart.hb) ^ n' =
    Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L₁.doubleChart (matrixLift i k))

def HasLocalTransitionMatrix (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Prop :=
  ∀ R : Subalgebra Λ KV, R ∈ spec L₁.tauData.c.A → R ∈ spec L₂.tauData.c.A → (1 : KV) ∉ pullback X'.F.X X'.F.π R →
    ∃ (d : L₁.tauData.c.S) (Jn : Matrix (Fin L₂.tauData.cB.n) (Fin L₁.tauData.cB.n) L₁.tauData.c.S) (m : ℕ) (w : Fin l → ℤ),
      d ∈ L₁.tauData.𝒢.𝒜 w ∧
      (∃ a : L₁.tauData.c.A, (Ideal.Quotient.mk _ d : QuotientPMonomial p L₁.tauData.c.C) = reductionModPMonomial L₁.tauData.c a ∧ IsUnitIn R (a : KV)) ∧
      (∀ i k, Jn i k ∈ L₁.tauData.𝒢.𝒜 (m • w)) ∧ IsBaseTransitionMatrix L₁.tauData L₂.tauData d Jn m

theorem exists_homogeneous_numerator_chartRing (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (hG : FV.G = X'.F.G) {wa : Fin (l + TD.r) → ℤ}
    (hwa : (L.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wa) {w : Fin l → ℤ} {s : L.tauData.c.S} (hs : s ∈ L.tauData.𝒢.𝒜 w) :
    ∃ (n : ℕ) (B : TD.AAb), (B : TD.Kb) ∈ TD.T.Fb.G.pc (extendWeight l TD.r w + n • wa) ∧
      L.residueMapOnChartRing s * Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L.doubleChart L.doubleChart.hb) ^ n = Ideal.Quotient.mk _ (tiltChartAlgebraInclusion L.doubleChart B) := by
  obtain ⟨a, haw, had⟩ := exists_homogeneous_subalgebra_lift L hs
  obtain ⟨n, -, B, hw, -, hq, -⟩ := exists_homogeneous_numerator L.doubleChart hwa (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L a) (l := w) (by rw [hG]; exact haw)
  exact ⟨n, B, hw, by rw [residueMap_eq_of_mk_eq_reduction L had]; exact hq⟩

set_option maxHeartbeats 1600000 in
theorem exists_witness_not_mem_prime (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa : Fin (l + TD.r) → ℤ}
    (hwa : (L₁.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wa) (hG : FV.G = X'.F.G) (hπ : FV.π = pullback X'.F.X X'.F.π)
    (hJL : HasLocalTransitionMatrix L₁ L₂) (Pb : Ideal TD.AAb) (hPb : Pb.IsPrime)
    (hx : tiltChartMonomial TD ∈ Pb) (h₁ : L₁.doubleChart.hb ∉ Pb) (h₂ : L₂.doubleChart.hb ∉ Pb) :
    ∃ W : TransitionWitness L₁ L₂ wa, W.B ∉ Pb := by
  classical
  obtain ⟨Q, hQ, hcorr, hg₁, -, hXQ, R₁, hR₁a, hR₁b, hbd, d₁⟩ := exists_common_boundary_point_of_isPrime L₁.doubleChart L₂.doubleChart Pb hPb hx h₁ h₂
  have hRa : R₁ ∈ spec L₁.tauData.c.A := by rw [L₁.hA]; exact hR₁a
  have hRb : R₁ ∈ spec L₂.tauData.c.A := by rw [L₂.hA]; exact hR₁b
  obtain ⟨d, Jn, m, w, hd, ⟨au, hdu, hUu⟩, hJn, hJ⟩ := hJL R₁ hRa hRb (by rw [← hπ]; exact hbd)
  obtain ⟨ah, haw, hdh⟩ := exists_homogeneous_subalgebra_lift L₁ hd
  obtain ⟨n, A', B, hBw, hκB, hBq, hA'⟩ :=
    exists_homogeneous_numerator L₁.doubleChart hwa (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L₁ ah) (l := w) (by rw [hG]; exact haw)
  have hU' : IsUnitIn (localizationAt TD.AA Q) (TD.ι ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ReductionModUniformizer.toZariskiSubalgebra L₁ ah : L₁.doubleChart.zc.A) : KV)) :=
    isUnitIn_localizationAt_of_reduction_eq L₁.doubleChart hQ hXQ hR₁a d₁ (reduction_eq_of_reduction_eq L₁ (hdh.symm.trans hdu)) hUu
  have hBP : B ∉ Pb := fun h => hA' Q hQ hg₁ hXQ hU' ((hcorr A' B hκB).2 h)
  have hJn' := fun i k => exists_homogeneous_numerator_chartRing L₁ hG hwa (hJn i k)
  choose nn BB hBBw hBBq using hJn'
  let n' := Finset.univ.sup (fun ik : Fin L₂.tauData.cB.n × Fin L₁.tauData.cB.n => nn ik.1 ik.2)
  have hle : ∀ i k, nn i k ≤ n' := fun i k =>
    Finset.le_sup (f := fun ik : Fin L₂.tauData.cB.n × Fin L₁.tauData.cB.n => nn ik.1 ik.2) (Finset.mem_univ (i, k))
  refine ⟨⟨d, Jn, m, w, hJ, n, B, hBw, by rw [residueMap_eq_of_mk_eq_reduction L₁ hdh]; exact hBq, n',
    fun i k => BB i k * L₁.doubleChart.hb ^ (n' - nn i k), ?_, ?_⟩, hBP⟩
  · intro i k
    have := TD.T.Fb.G.mul _ _ _ _ (hBBw i k) (pow_mem_piece _ hwa (n' - nn i k))
    rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' (hle i k)] at this
    simpa using this
  · intro i k
    have e : n' = nn i k + (n' - nn i k) := (Nat.add_sub_cancel' (hle i k)).symm
    rw [e, pow_add, ← mul_assoc, hBBq i k, map_mul, map_pow, map_mul, map_pow, Nat.add_sub_cancel_left]
end

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem prod_tiltCoord_pow_mem_piece : ∏ i, TD.tiltCoord i ^ TD.α i ∈ TD.T.Fb.G.pc (monomialWeight TD) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hXw, -⟩ := TD.clauses
  unfold monomialWeight
  induction (Finset.univ : Finset (Fin TD.r)) using Finset.induction_on with
  | empty => simpa using TD.T.Fb.G.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact TD.T.Fb.G.mul _ _ _ _ (pow_mem_piece _ (hXw i).2 _) ih

def TransitionWitness.denominatorLiftWeight {L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V} {wa : Fin (l + TD.r) → ℤ} (W : TransitionWitness L₁ L₂ wa) : Fin (l + TD.r) → ℤ :=
  extendWeight l TD.r W.w + W.n • wa

set_option maxHeartbeats 1600000 in
theorem exists_homogeneous_partition_of_unity (L₁ L₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {wa wb : Fin (l + TD.r) → ℤ}
    (hwa : (L₁.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wa) (hwb : (L₂.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc wb)
    (hG : FV.G = X'.F.G) (hπ : FV.π = pullback X'.F.X X'.F.π) (hJL : HasLocalTransitionMatrix L₁ L₂) :
    ∃ (K : ℕ) (s : Finset (TransitionWitness L₁ L₂ wa)) (c₀ : TD.AAb) (c : TransitionWitness L₁ L₂ wa → TD.AAb),
      (∀ W, (c W : TD.Kb) ∈ TD.T.Fb.G.pc (K • (wa + wb) - (W.m + ∑ i, TD.α i) • W.denominatorLiftWeight)) ∧
      (L₁.doubleChart.hb * L₂.doubleChart.hb) ^ K = c₀ * tiltChartMonomial TD + ∑ W ∈ s, c W * W.B ^ (W.m + ∑ i, TD.α i) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAAbinv, -⟩ := TD.clauses
  set M := ∑ i, TD.α i
  let F : TransitionWitness L₁ L₂ wa → TD.AAb := fun W => W.B ^ (W.m + M)
  let I : Ideal TD.AAb := Ideal.span (insert (tiltChartMonomial TD) (Set.range F))
  have hrad : L₁.doubleChart.hb * L₂.doubleChart.hb ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (Pb : Ideal TD.AAb) ⟨hIP, hPb⟩
    by_contra hn
    have h1 : L₁.doubleChart.hb ∉ Pb := fun h => hn (Ideal.mul_mem_right _ Pb h)
    have h2 : L₂.doubleChart.hb ∉ Pb := fun h => hn (Ideal.mul_mem_left Pb _ h)
    obtain ⟨W, hW⟩ := exists_witness_not_mem_prime L₁ L₂ hwa hG hπ hJL Pb hPb
      (hIP (Ideal.subset_span (Set.mem_insert _ _))) h1 h2
    exact hW (hPb.mem_of_pow_mem _ (hIP (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨W, rfl⟩))))
  obtain ⟨K, hK⟩ := hrad
  obtain ⟨a, z, hz, hzeq⟩ := Ideal.mem_span_insert.1 hK
  obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
  let y : Option (TransitionWitness L₁ L₂ wa) → TD.Kb := fun o => o.elim (tiltChartMonomial TD : TD.Kb) (fun W => (F W : TD.Kb))
  let e : Option (TransitionWitness L₁ L₂ wa) → Fin (l + TD.r) → ℤ := fun o => o.elim (monomialWeight TD) (fun W => (W.m + M) • W.denominatorLiftWeight)
  let cc : Option (TransitionWitness L₁ L₂ wa) → TD.Kb := fun o => o.elim (a : TD.Kb) (fun W => (cf W : TD.Kb))
  have hy : ∀ o ∈ Finset.insertNone cf.support, y o ∈ TD.T.Fb.G.pc (e o) := by
    rintro (_ | W) -
    · show ((tiltChartMonomial TD : TD.AAb) : TD.Kb) ∈ _
      rw [coe_tiltChartMonomial]; exact prod_tiltCoord_pow_mem_piece
    · show ((W.B ^ (W.m + M) : TD.AAb) : TD.Kb) ∈ _
      push_cast; exact pow_mem_piece _ W.hBw _
  have hcc : ∀ o ∈ Finset.insertNone cf.support, cc o ∈ TD.AAb := by
    rintro (_ | W) - <;> simp [cc]
  have hh : (((L₁.doubleChart.hb * L₂.doubleChart.hb) ^ K : TD.AAb) : TD.Kb) ∈ TD.T.Fb.G.pc (K • (wa + wb)) := by
    push_cast; exact pow_mem_piece _ (TD.T.Fb.G.mul _ _ _ _ hwa hwb) K
  have hrel : (((L₁.doubleChart.hb * L₂.doubleChart.hb) ^ K : TD.AAb) : TD.Kb) = ∑ o ∈ Finset.insertNone cf.support, cc o * y o := by
    rw [Finset.sum_insertNone, hzeq, ← hcf, Finsupp.sum]
    simp only [cc, y, Option.elim, smul_eq_mul]
    push_cast
    rfl
  obtain ⟨c', hc', hrel'⟩ := exists_homogeneous_coeffs_of_eq_sum TD.T.Fb.G (Finset.insertNone cf.support) hAAbinv y e hy cc hcc hh hrel
  refine ⟨K, cf.support, ⟨c' none, (hc' none).1⟩, fun W => ⟨c' (some W), (hc' (some W)).1⟩,
    fun W => (hc' (some W)).2, ?_⟩
  apply Subtype.ext
  rw [hrel', Finset.sum_insertNone]
  simp only [y, F, Option.elim, tiltChartMonomial]
  push_cast
  rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
