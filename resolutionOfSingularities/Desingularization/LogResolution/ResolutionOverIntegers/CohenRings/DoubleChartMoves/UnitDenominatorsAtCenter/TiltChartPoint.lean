import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorsorProductCharts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

theorem isUnit_of_v_eq_one (x : O) (h : Vp.v x = 1) : IsUnit x :=
  isUnit_of_dvd_one (Vp.dvd_of_le 1 x (by rw [h, map_one]))

theorem v_mul_le_left (x y : O) : Vp.v (x * y) ≤ Vp.v x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' (Vp.le_one y)

theorem v_lt_one_of_mem_span_singleton {f x : O} (hf : Vp.v f < 1) (hx : x ∈ Ideal.span {f}) : Vp.v x < 1 := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact lt_of_le_of_lt (v_mul_le_left Vp f t) hf

theorem v_eq_one_of_sub_mem_span {f a b : O} (hf : Vp.v f < 1) (hab : a - b ∈ Ideal.span {f}) (ha : Vp.v a = 1) :
    Vp.v b = 1 := by
  have h1 : Vp.v (a - b) < Vp.v a := by
    rw [ha]
    exact v_lt_one_of_mem_span_singleton Vp hf hab
  have e : b = a - (a - b) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ h1, ha]

theorem span_singleton_eq_of_v_eq {f g : O} (h : Vp.v f = Vp.v g) : Ideal.span {f} = Ideal.span {g} :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr (Vp.dvd_of_le f g h.le))
    (Ideal.span_singleton_le_span_singleton.mpr (Vp.dvd_of_le g f h.ge))

theorem v_eq_one_of_mul_sub_one_mem_span {f c y : O} (hf : Vp.v f < 1) (h : c * y - 1 ∈ Ideal.span {f}) : Vp.v c = 1 := by
  have h1 : Vp.v (c * y - 1) < Vp.v (1 : O) := by
    rw [map_one]
    exact v_lt_one_of_mem_span_singleton Vp hf h
  have h2 : Vp.v (c * y) = 1 := by
    have e : c * y = (c * y - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ h1, map_one]
  by_contra hc
  have hlt : Vp.v c < 1 := lt_of_le_of_ne (Vp.le_one c) hc
  have h3 := lt_of_le_of_lt (v_mul_le_left Vp c y) hlt
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem pow_mul_sum_sub_sum_mul_sum_mem_of_sub_mem {ι κ : Type*} [Fintype ι] [Fintype κ] (I : Ideal O) (A A' : O) (B B' : κ → O) (m : ℕ)
    (X : ι → O) (Y : κ → ι → O) (hA : A - A' ∈ I) (hB : ∀ c, B c - B' c ∈ I)
    (h : ∀ a, A' ^ m * X a - ∑ c, B' c * Y c a ∈ I) :
    A ^ m * ∑ a, X a - ∑ c, B c * ∑ a, Y c a ∈ I := by
  simp only [← Ideal.Quotient.eq_zero_iff_mem] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hA' : Ideal.Quotient.mk I A = Ideal.Quotient.mk I A' := Ideal.Quotient.eq.mpr hA
  have hB' : ∀ c, Ideal.Quotient.mk I (B c) = Ideal.Quotient.mk I (B' c) :=
    fun c => Ideal.Quotient.eq.mpr (hB c)
  simp only [map_sub, map_mul, map_pow, map_sum] at h ⊢
  rw [hA']
  simp only [hB', Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun a _ => h a

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def fractionsWithPowDenominator (A : Subalgebra Λ K) (h : K) (hh : h ∈ A) : Subalgebra Λ K where
  carrier := {z | ∃ n : ℕ, z * h ^ n ∈ A}
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    exact ⟨n + k, by rw [pow_add]; convert A.mul_mem hn hk using 1; ring⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    refine ⟨n + k, ?_⟩
    have e : (x + y) * h ^ (n + k) = x * h ^ n * h ^ k + y * h ^ k * h ^ n := by ring
    rw [e]
    exact A.add_mem (A.mul_mem hn (A.pow_mem hh k)) (A.mul_mem hk (A.pow_mem hh n))
  algebraMap_mem' r := ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem r⟩

theorem adjoinInverse_le_fractionsWithPowDenominator (A : Subalgebra Λ K) (h : K) (hh : h ∈ A) (hne : h ≠ 0) :
    adjoinInverse A h ≤ fractionsWithPowDenominator A h hh := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | hz)
  · exact ⟨0, by simpa using hz⟩
  · rw [Set.mem_singleton_iff] at hz
    exact ⟨1, by rw [hz, pow_one, inv_mul_cancel₀ hne]; exact A.one_mem⟩

theorem ringHom_apply_eq_of_coe_eq {O : Type u} [CommRing O] (A B : Subalgebra Λ K) (hAB : A ≤ B) (h : K) (hA : h ∈ A)
    (hne : h ≠ 0) (φ' : B →+* O) (hu : IsUnit (φ' ⟨h, hAB hA⟩)) (φ : adjoinInverse A h →+* O)
    (hφ : ∀ (a : A) (x : adjoinInverse A h) (y : B), (x : K) = a → (y : K) = a → φ x = φ' y)
    (x : adjoinInverse A h) (y : B) (hxy : (x : K) = y) : φ x = φ' y := by
  obtain ⟨n, hn⟩ := adjoinInverse_le_fractionsWithPowDenominator A h hA hne x.2
  have hL : h ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inl hA)
  have e1 : φ x * φ ⟨h, hL⟩ ^ n = φ' ⟨_, hAB hn⟩ := by
    rw [← map_pow, ← map_mul]
    exact hφ ⟨_, hn⟩ _ _ (by simp) rfl
  have e2 : φ ⟨h, hL⟩ = φ' ⟨h, hAB hA⟩ := hφ ⟨h, hA⟩ _ _ rfl rfl
  have e3 : φ' y * φ' ⟨h, hAB hA⟩ ^ n = φ' ⟨_, hAB hn⟩ := by
    rw [← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    simp [hxy]
  rw [e2, ← e3] at e1
  exact (hu.pow n).mul_left_injective e1

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
  {KY : Type u} [Field KY] [Algebra kb KY] (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

def tiltChartPoint {a : Fin G.m} {R : Subalgebra kb KY} (h : G.A a ≤ R) (φ : R →+* O) : (G.L a).doubleChart.D.Rb →+* O :=
  φ.comp ((G.ib.comp (G.L a).doubleChart.D.Rb.val).codRestrict R (fun x => h (G.hRb a x))).toRingHom

theorem tiltChartPoint_apply {a : Fin G.m} {R : Subalgebra kb KY} (h : G.A a ≤ R) (φ : R →+* O) (x : (G.L a).doubleChart.D.Rb) :
    tiltChartPoint G h φ x = φ ⟨G.ib (x : TD.Kb), h (G.hRb a x)⟩ := rfl

theorem tiltChartAlgebra_le_tiltAffineRing (CD : TiltChart TD ek) : TD.AAb ≤ CD.D.Rb := by
  intro x hx
  rw [CD.hRb]
  exact Algebra.subset_adjoin (Or.inl hx)

theorem tiltEmbedding_tiltUniformizer (a : Fin G.m) : G.ib ((G.L a).doubleChart.D.πRb : TD.Kb) = ∏ k, G.ib (TD.tiltCoord k) ^ TD.α k := by
  rw [← (G.hπA a).1, (G.hπA a).2]
  simp [G.hXA]

theorem tiltUniformizer_coe_eq (a a' : Fin G.m) : ((G.L a).doubleChart.D.πRb : TD.Kb) = (G.L a').doubleChart.D.πRb :=
  (G.ib : TD.Kb →+* KY).injective (by rw [AlgHom.coe_toRingHom, tiltEmbedding_tiltUniformizer, tiltEmbedding_tiltUniformizer])

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint
