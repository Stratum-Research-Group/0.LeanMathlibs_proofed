import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ZariskiChartLocalizationGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside (coe_ne_zero_of_not_mem mem_localizationAt_iff le_localizationAt)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV}
  {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {ek : IsSurjectiveReductionWithKernel p red t}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]
  (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) {R : Subalgebra kb KY} [IsLocalRing R] {hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R}

theorem denominator_not_mem_comapTiltPrime (hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i → b ∈ comapMaximalIdeal G R hAAb) {c : Fin G.m}
    (hc : G.A c ≤ R) : (G.L c).doubleChart.g ∉ comapTiltPrime TD (comapMaximalIdeal G R hAAb) := by
  rw [mem_comapTiltPrime_iff hX (G.L c).doubleChart.hκ, mem_comapMaximalIdeal_iff, not_not]
  have hbinv : ((G.L c).doubleChart.hb : TD.Kb)⁻¹ ∈ (G.L c).doubleChart.D.Rb := by
    rw [(G.L c).doubleChart.hRb]; exact ChartCoordinates.inv_mem_adjoinInverse _ _
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hc (G.hRb c ⟨_, hbinv⟩)⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
  rw [← map_mul, mul_inv_cancel₀ (G.L c).doubleChart.hb_ne, map_one]

def pointOnChart (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (R : Subalgebra kb KY) [IsLocalRing R]
    (hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R) (c : Fin G.m) : Subalgebra Λ KV :=
  localizationAt (G.L c).doubleChart.zc.A (comapZariskiChart (G.L c).doubleChart.P (idealAway (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (G.L c).doubleChart.g (G.L c).doubleChart.g_ne (G.L c).doubleChart.hR))

variable (hL : ExistsFractionOfGaussContent.{u}) (hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i → b ∈ comapMaximalIdeal G R hAAb)
include hL hX

theorem mem_localizationAt_comapTiltPrime_iff {c : Fin G.m} (hc : G.A c ≤ R) (y : KV) : y ∈ pointOnChart G R hAAb c ↔ MemLocalization (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (TD.ι y) :=
  mem_localizationAt_comap_iff hL (G.L c).doubleChart.P (isPrime_comapTiltPrime (isPrime_comapMaximalIdeal G hAAb) hX) (denominator_not_mem_comapTiltPrime G hX hc) y

theorem isPrime_comap_idealAway_comapTiltPrime {c : Fin G.m} (hc : G.A c ≤ R) :
    (comapZariskiChart (G.L c).doubleChart.P (idealAway (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (G.L c).doubleChart.g (G.L c).doubleChart.g_ne (G.L c).doubleChart.hR)).IsPrime :=
  isPrime_comap _ (isPrime_idealAway (isPrime_comapTiltPrime (isPrime_comapMaximalIdeal G hAAb) hX) (denominator_not_mem_comapTiltPrime G hX hc))

omit hL in
theorem isUnit_lift_apply_of_not_mem_comap {c : Fin G.m} (hc : G.A c ≤ R) {gR : R} {u : (G.L c).CoordAlgebra →+* R ⧸ Ideal.span {gR}}
    (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hc (G.πA c) (G.sE c) gR u) {b : (G.L c).doubleChart.zc.A}
    (hb : b ∉ comapZariskiChart (G.L c).doubleChart.P (idealAway (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (G.L c).doubleChart.g (G.L c).doubleChart.g_ne (G.L c).doubleChart.hR))
    {d : (G.L c).doubleChart.zc.A} (hd : d = b) :
    IsUnit (u (ofChartAlgebra p (G.L c).doubleChart.zc (G.L c).doubleChart.P.J (G.L c).doubleChart.P.numUnmatched d)) :=
  isUnit_lift_apply_of_not_mem_comapTiltPrime G hAAb hX hc hu d (embeddingZariskiChart (G.L c).doubleChart.P b) (by rw [← hd]; rfl)
    (fun _ _ ha => not_mem_of_not_mem_idealAway (hg0 := (G.L c).doubleChart.g_ne) (hD := (G.L c).doubleChart.hR) hb ha)

theorem exists_mul_eq_of_memLocalization {c : Fin G.m} (hc : G.A c ≤ R) {gR : R} {u : (G.L c).CoordAlgebra →+* R ⧸ Ideal.span {gR}}
    (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hc (G.πA c) (G.sE c) gR u) (y : KV) (hy : MemLocalization (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (TD.ι y)) :
    ∃ s d, IsUnit (u (ofChartAlgebra p (G.L c).doubleChart.zc (G.L c).doubleChart.P.J (G.L c).doubleChart.P.numUnmatched d)) ∧
      y * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L c).doubleChart.zc d = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L c).doubleChart.zc s := by
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (isPrime_comap_idealAway_comapTiltPrime G hL hX hc)).1 ((mem_localizationAt_comapTiltPrime_iff G hL hX hc y).2 hy)
  exact ⟨a, b, isUnit_lift_apply_of_not_mem_comap G hX hc hu hb rfl, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV}
  {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {ek : IsSurjectiveReductionWithKernel p red t}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

theorem compatiblePoint_of_liftsTo (hL : ExistsFractionOfGaussContent.{u}) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) {i i' : Fin G.m}
    {R : Subalgebra kb KY} (hi : G.A i ≤ R) (hi' : G.A i' ≤ R) (hR : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (G.A i))
    (hπ : ¬ IsUnit (⟨G.πA i, hi (G.πA i).2⟩ : R))
    {u : (G.L i).CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}}
    {u' : (G.L i').CoordAlgebra →+* R ⧸ Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}}
    (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi (G.πA i) (G.sE i) _ u) (hu' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hi' (G.πA i') (G.sE i') _ u') :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatiblePointClauses (G.L i).doubleChart.zc (G.L i').doubleChart.zc (G.L i).doubleChart.P.J (G.L i').doubleChart.P.J (G.L i).doubleChart.P.componentLabel (G.L i').doubleChart.P.componentLabel u u' := by
  have : IsLocalRing R := by
    obtain ⟨P0, hP0, rfl⟩ := hR
    exact isLocalRing_localizationAt hP0
  have hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R := fun y => by
    have hy : (y : TD.Kb) ∈ (G.L i).doubleChart.D.Rb := by
      rw [(G.L i).doubleChart.hRb]; exact ChartCoordinates.le_adjoinInverse _ _ y.2
    exact hi (G.hRb i ⟨_, hy⟩)
  have hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ k, TD.tiltCoord k ^ TD.α k → b ∈ comapMaximalIdeal G R hAAb := by
    intro b hb
    rw [mem_comapMaximalIdeal_iff]
    have e : (⟨G.ib (b : TD.Kb), hAAb b⟩ : R) = ⟨G.πA i, hi (G.πA i).2⟩ := by
      apply Subtype.ext
      show G.ib (b : TD.Kb) = ((G.πA i : G.A i) : KY)
      rw [hb, (G.hπA i).2, map_prod]
      push_cast
      exact Finset.prod_congr rfl fun k _ => by rw [map_pow, G.hXA]
    rw [e]; exact hπ
  have h𝔭 := isPrime_comapTiltPrime (isPrime_comapMaximalIdeal G hAAb) hX
  have hLp : ∀ c (hc : G.A c ≤ R) (s : (G.L c).doubleChart.zc.A),
      MemLocalization (comapTiltPrime TD (comapMaximalIdeal G R hAAb)) (TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L c).doubleChart.zc s)) := fun c hc s =>
    (mem_localizationAt_comapTiltPrime_iff G hL hX hc _).1 (le_localizationAt _ _ s.2)
  refine ⟨fun s₂ => exists_mul_eq_of_memLocalization G hL hX hi hu _ (hLp i' hi' s₂), fun s₁ => exists_mul_eq_of_memLocalization G hL hX hi' hu' _ (hLp i hi s₁),
    fun k => ?_, ?_⟩
  · obtain ⟨L₁, hL₁, e₁⟩ := exists_isUnit_componentEquation_mul_eq_coord (G.L i).doubleChart.P k
    obtain ⟨L₂, hL₂, e₂⟩ := exists_isUnit_componentEquation_mul_eq_coord (G.L i').doubleChart.P k
    have hu1 : IsUnit (u (ofChartAlgebra p (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.numUnmatched 1)) := by simp [ofChartAlgebra]
    by_cases hx₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.componentLabel k = 0
    · have hXk : TD.coord k = 0 := by rw [← e₁, hx₁, map_zero, zero_mul]
      have hx₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k = 0 := by
        rw [hXk] at e₂
        exact (map_eq_zero_iff _ TD.ι.injective).1 ((mul_eq_zero.1 e₂).resolve_right (coe_ne_zero_of_isUnit hL₂))
      refine ⟨1, 1, hu1, hu1, ?_⟩
      rw [hx₁, hx₂, mul_zero, zero_mul]
    · have hL₁0 := coe_ne_zero_of_isUnit hL₁
      have hL₂0 := coe_ne_zero_of_isUnit hL₂
      have hXk : TD.coord k ≠ 0 := by rw [← e₁]; exact mul_ne_zero ((map_ne_zero _).2 hx₁) hL₁0
      have hx₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k ≠ 0 :=
        fun h => hXk (by rw [← e₂, h, map_zero, zero_mul])
      have hz0 := div_ne_zero hx₂ hx₁
      have hιz : TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i').doubleChart.zc (G.L i').doubleChart.P.J (G.L i').doubleChart.P.componentLabel k /
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L i).doubleChart.zc (G.L i).doubleChart.P.J (G.L i).doubleChart.P.componentLabel k) = (L₁ : TD.Kh) * (L₂ : TD.Kh)⁻¹ := by
        rw [map_div₀, eq_div_of_mul_eq hL₂0 e₂, eq_div_of_mul_eq hL₁0 e₁]
        field_simp
      have hLp1 := memLocalization_of_mem h𝔭 (denominator_not_mem_comapTiltPrime G hX hi) (G.L i).doubleChart.g_ne (G.L i).doubleChart.hR L₁
      have hLp2 := memLocalization_of_mem h𝔭 (denominator_not_mem_comapTiltPrime G hX hi') (G.L i').doubleChart.g_ne (G.L i').doubleChart.hR ⟨_, inv_mem_of_isUnit hL₂⟩
      have hLp1' := memLocalization_of_mem h𝔭 (denominator_not_mem_comapTiltPrime G hX hi) (G.L i).doubleChart.g_ne (G.L i).doubleChart.hR ⟨_, inv_mem_of_isUnit hL₁⟩
      have hLp2' := memLocalization_of_mem h𝔭 (denominator_not_mem_comapTiltPrime G hX hi') (G.L i').doubleChart.g_ne (G.L i').doubleChart.hR L₂
      have hzO := (mem_localizationAt_comapTiltPrime_iff G hL hX hi _).2 (hιz ▸ memLocalization_mul h𝔭 hLp1 hLp2)
      have hzO' := (mem_localizationAt_comapTiltPrime_iff G hL hX hi _).2
        (show MemLocalization _ (TD.ι (_ / _)⁻¹) by
          rw [map_inv₀, hιz, mul_inv, inv_inv, mul_comm]; exact memLocalization_mul h𝔭 hLp2' hLp1')
      obtain ⟨a, b, hb, hzab⟩ := (mem_localizationAt_iff (isPrime_comap_idealAway_comapTiltPrime G hL hX hi)).1 hzO
      have ha := not_mem_of_inv_mem_localizationAt (isPrime_comap_idealAway_comapTiltPrime G hL hX hi) hz0 hzO' hb hzab
      refine ⟨b, a, isUnit_lift_apply_of_not_mem_comap G hX hi hu ha rfl, isUnit_lift_apply_of_not_mem_comap G hX hi hu hb rfl, ?_⟩
      rw [div_eq_iff hx₁, div_mul_eq_mul_div, eq_div_iff (coe_ne_zero_of_not_mem hb)] at hzab
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement]; rw [mul_comm, hzab, mul_comm]
  · have hpr := isPrime_comap_idealAway_comapTiltPrime G hL hX hi
    have heq : pointOnChart G R hAAb i = pointOnChart G R hAAb i' :=
      Subalgebra.ext fun y => (mem_localizationAt_comapTiltPrime_iff G hL hX hi y).trans (mem_localizationAt_comapTiltPrime_iff G hL hX hi' y).symm
    have hs1 : pointOnChart G R hAAb i ∈ spec (G.L i).doubleChart.zc.A := ⟨_, hpr, rfl⟩
    have hs2 : pointOnChart G R hAAb i ∈ spec (G.L i').doubleChart.zc.A := heq ▸ ⟨_, isPrime_comap_idealAway_comapTiltPrime G hL hX hi', rfl⟩
    have e1 := (G.L i).doubleChart.zc.pi _ hs1
    have e2 := (G.L i').doubleChart.zc.pi _ hs2
    have hmem : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc (∏ j, (G.L i').doubleChart.zc.xA j ^ (G.L i').doubleChart.zc.C.α j) ∈
        Submodule.span (pointOnChart G R hAAb i) {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc (∏ j, (G.L i).doubleChart.zc.xA j ^ (G.L i).doubleChart.zc.C.α j)} := by
      have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc (∏ j, (G.L i').doubleChart.zc.xA j ^ (G.L i').doubleChart.zc.C.α j) ∈
          spanIn (pointOnChart G R hAAb i) {Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i').doubleChart.zc (∏ j, (G.L i').doubleChart.zc.xA j ^ (G.L i').doubleChart.zc.C.α j)} :=
        Submodule.subset_span (Set.mem_singleton _)
      rw [← e2, e1] at h2; exact h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    obtain ⟨a, b, hb, hrab⟩ := (mem_localizationAt_iff hpr).1 r.2
    refine ⟨a, b, isUnit_lift_apply_of_not_mem_comap G hX hi hu hb rfl, ?_⟩
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, hrab]
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement]
    field_simp [coe_ne_zero_of_not_mem hb]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

theorem sectionLiftsCompatiblePointClauses_of_gaussContent (hL : ExistsFractionOfGaussContent.{u}) (_hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus.{u} Vp Λ kb) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SectionLiftsCompatiblePointClauses.{u} Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  intro i i' R hi hi' hR _ hπ u u' hu hu'
  exact compatiblePoint_of_liftsTo hL G hi hi' hR hπ hu hu'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization
