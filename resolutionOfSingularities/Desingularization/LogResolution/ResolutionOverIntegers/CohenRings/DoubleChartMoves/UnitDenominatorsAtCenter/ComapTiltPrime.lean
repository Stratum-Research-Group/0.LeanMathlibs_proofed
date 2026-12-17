import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside (coe_ne_zero_of_not_mem mem_localizationAt_iff le_localizationAt)

section
variable {Λ Kh : Type u} [CommRing Λ] [Field Kh] [Algebra Λ Kh] {AA : Subalgebra Λ Kh}

theorem exists_mul_pow_eq_of_mem_adjoinInverse {D : Subalgebra Λ Kh} {g : AA} (hg : (g : Kh) ≠ 0) (hD : D = adjoinInverse AA (g : Kh)) (x : D) :
    ∃ (m : ℕ) (a : AA), (x : Kh) * (g : Kh) ^ m = a := by
  obtain ⟨n, hn⟩ := ChartCoordinates.exists_pow_mul_mem_of_mem_adjoinInverse g.2 hg (show (x : Kh) ∈ adjoinInverse AA (g : Kh) by rw [← hD]; exact x.2)
  exact ⟨n, ⟨_, hn⟩, mul_comm _ _⟩

def MemLocalization (𝔭 : Ideal AA) (x : Kh) : Prop := ∃ w a : AA, w ∉ 𝔭 ∧ x * (w : Kh) = a

theorem memLocalization_mul {𝔭 : Ideal AA} (h : 𝔭.IsPrime) {x y : Kh} (hx : MemLocalization 𝔭 x) (hy : MemLocalization 𝔭 y) : MemLocalization 𝔭 (x * y) := by
  obtain ⟨w, a, hw, ha⟩ := hx
  obtain ⟨w', a', hw', ha'⟩ := hy
  refine ⟨w * w', a * a', fun hm => (h.mem_or_mem hm).elim hw hw', ?_⟩
  push_cast; rw [← ha, ← ha']; ring

def idealAway (𝔭 : Ideal AA) (g : AA) {D : Subalgebra Λ Kh} (hg0 : (g : Kh) ≠ 0) (hD : D = adjoinInverse AA (g : Kh)) :
    Ideal D where
  carrier := {x | ∃ (m : ℕ) (a : AA), (x : Kh) * (g : Kh) ^ m = a ∧ a ∈ 𝔭}
  add_mem' := by
    rintro x y ⟨m, a, ha, ha𝔭⟩ ⟨n, b, hb, hb𝔭⟩
    refine ⟨m + n, a * g ^ n + b * g ^ m, ?_, 𝔭.add_mem (𝔭.mul_mem_right _ ha𝔭) (𝔭.mul_mem_right _ hb𝔭)⟩
    push_cast; rw [← ha, ← hb]; ring
  zero_mem' := ⟨0, 0, by simp, 𝔭.zero_mem⟩
  smul_mem' := by
    rintro c x ⟨m, a, ha, ha𝔭⟩
    obtain ⟨k, e, he⟩ := exists_mul_pow_eq_of_mem_adjoinInverse hg0 hD c
    refine ⟨k + m, e * a, ?_, 𝔭.mul_mem_left _ ha𝔭⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul]
    push_cast; rw [← ha, ← he]; ring

variable {𝔭 : Ideal AA} {g : AA} {D : Subalgebra Λ Kh} {hg0 : (g : Kh) ≠ 0} {hD : D = adjoinInverse AA (g : Kh)}

theorem isPrime_idealAway (h : 𝔭.IsPrime) (hg : g ∉ 𝔭) : (idealAway 𝔭 g hg0 hD).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨m, a, ha, ha𝔭⟩
    have : g ^ m = a := Subtype.ext (by push_cast; rw [← ha]; simp)
    exact hg (h.mem_of_pow_mem m (this ▸ ha𝔭))
  · rintro x y ⟨k, c, hc, hc𝔭⟩
    obtain ⟨m, a, ha⟩ := exists_mul_pow_eq_of_mem_adjoinInverse hg0 hD x
    obtain ⟨n, b, hb⟩ := exists_mul_pow_eq_of_mem_adjoinInverse hg0 hD y
    have e : a * b * g ^ k = c * g ^ (m + n) := Subtype.ext (by
      push_cast; rw [← ha, ← hb, ← hc]; push_cast; ring)
    have : a * b * g ^ k ∈ 𝔭 := e ▸ 𝔭.mul_mem_right _ hc𝔭
    rcases h.mem_or_mem this with hab | hgk
    · rcases h.mem_or_mem hab with ha' | hb'
      · exact Or.inl ⟨m, a, ha, ha'⟩
      · exact Or.inr ⟨n, b, hb, hb'⟩
    · exact absurd (h.mem_of_pow_mem k hgk) hg

theorem not_mem_of_not_mem_idealAway {x : D} (hx : x ∉ idealAway 𝔭 g hg0 hD) {m : ℕ} {a : AA} (ha : (x : Kh) * (g : Kh) ^ m = a) : a ∉ 𝔭 :=
  fun h => hx ⟨m, a, ha, h⟩

theorem not_mem_idealAway_of_not_mem (h : 𝔭.IsPrime) (hg : g ∉ 𝔭) {w : AA} (hw : w ∉ 𝔭) (hwD : (w : Kh) ∈ D) :
    (⟨w, hwD⟩ : D) ∉ idealAway 𝔭 g hg0 hD := by
  rintro ⟨m, a, ha, ha𝔭⟩
  have : w * g ^ m = a := Subtype.ext (by push_cast; exact ha)
  rcases h.mem_or_mem (this ▸ ha𝔭) with h1 | h2
  · exact hw h1
  · exact hg (h.mem_of_pow_mem m h2)

theorem memLocalization_of_mem (h : 𝔭.IsPrime) (hg : g ∉ 𝔭) (hg0 : (g : Kh) ≠ 0) (hD : D = adjoinInverse AA (g : Kh)) (x : D) : MemLocalization 𝔭 (x : Kh) := by
  obtain ⟨m, a, ha⟩ := exists_mul_pow_eq_of_mem_adjoinInverse hg0 hD x
  exact ⟨g ^ m, a, fun h' => hg (h.mem_of_pow_mem m h'), by push_cast; exact ha⟩

theorem memLocalization_inv_of_not_mem_idealAway {x : D} (hx : x ∉ idealAway 𝔭 g hg0 hD) : MemLocalization 𝔭 (x : Kh)⁻¹ := by
  obtain ⟨m, a, ha⟩ := exists_mul_pow_eq_of_mem_adjoinInverse hg0 hD x
  have hx0 : (x : Kh) ≠ 0 := fun h0 => hx (by rw [show x = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
  refine ⟨a, g ^ m, not_mem_of_not_mem_idealAway hx ha, ?_⟩
  push_cast; rw [← ha, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]

theorem isLocalRing_localizationAt {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {P : Ideal A}
    (hp : P.IsPrime) : IsLocalRing (localizationAt A P) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 x.2
  have unit_of : ∀ (y : localizationAt A P) (a' : A), a' ∉ P → (y : K) = a' / b → IsUnit y := by
    intro y a' ha' hy
    refine isUnit_iff_exists_inv.2 ⟨⟨(b : K) / a', (mem_localizationAt_iff hp).2 ⟨b, a', ha', rfl⟩⟩, Subtype.ext ?_⟩
    show (y : K) * (b / a') = 1
    rw [hy, div_mul_div_comm, mul_comm (a' : K), div_self (mul_ne_zero (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem ha'))]
  by_cases ha : a ∈ P
  · right
    have hba : b - a ∉ P := fun h => hb (by simpa using P.add_mem h ha)
    exact unit_of _ (b - a) hba (by push_cast; rw [e, _root_.sub_div, div_self (coe_ne_zero_of_not_mem hb)])
  · exact Or.inl (unit_of x a ha e)

end

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV}

def comapTiltPrime (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (𝔭b : Ideal TD.AAb) : Ideal TD.AA :=
  Ideal.comap (TD.residueEquiv.toRingHom.comp (Ideal.Quotient.mk _)) (Ideal.map (Ideal.Quotient.mk _) 𝔭b)

theorem isPrime_comapTiltPrime {𝔭b : Ideal TD.AAb} (h : 𝔭b.IsPrime)
    (hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i → b ∈ 𝔭b) : (comapTiltPrime TD 𝔭b).IsPrime := by
  have : (Ideal.map (Ideal.Quotient.mk (Ideal.span {∏ i, TD.XbA i ^ TD.α i})) 𝔭b).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).2 (hX _ (by push_cast; rfl)))
  exact Ideal.comap_isPrime _ _

theorem mem_comapTiltPrime_iff {𝔭b : Ideal TD.AAb} (hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i → b ∈ 𝔭b)
    {a : TD.AA} {b : TD.AAb} (h : TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) : a ∈ comapTiltPrime TD 𝔭b ↔ b ∈ 𝔭b := by
  unfold comapTiltPrime
  rw [Ideal.mem_comap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h]
  exact Ideal.mem_quotient_iff_mem ((Ideal.span_singleton_le_iff_mem _).2 (hX _ (by push_cast; rfl)))

variable {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {ek : IsSurjectiveReductionWithKernel p red t}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

def tiltEmbeddingCodRestrict (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (R : Subalgebra kb KY) (hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R) :
    TD.AAb →+* R :=
  (G.ib.toRingHom.comp TD.AAb.val.toRingHom).codRestrict R hAAb

def comapMaximalIdeal (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (R : Subalgebra kb KY) [IsLocalRing R]
    (hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R) : Ideal TD.AAb :=
  (IsLocalRing.maximalIdeal R).comap (tiltEmbeddingCodRestrict G R hAAb)

variable (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY)

theorem mem_comapMaximalIdeal_iff {R : Subalgebra kb KY} [IsLocalRing R] {hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R} (y : TD.AAb) :
    y ∈ comapMaximalIdeal G R hAAb ↔ ¬ IsUnit (⟨G.ib (y : TD.Kb), hAAb y⟩ : R) := by
  show tiltEmbeddingCodRestrict G R hAAb y ∈ IsLocalRing.maximalIdeal R ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; rfl

theorem isPrime_comapMaximalIdeal {R : Subalgebra kb KY} [IsLocalRing R] (hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R) :
    (comapMaximalIdeal G R hAAb).IsPrime := Ideal.comap_isPrime _ _

theorem isUnit_lift_apply_of_not_mem_comapTiltPrime {c : Fin G.m} {R : Subalgebra kb KY} [IsLocalRing R] (hAAb : ∀ y : TD.AAb, G.ib (y : TD.Kb) ∈ R)
    (hX : ∀ b : TD.AAb, (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i → b ∈ comapMaximalIdeal G R hAAb) (hc : G.A c ≤ R) {gR : R}
    {u : (G.L c).CoordAlgebra →+* R ⧸ Ideal.span {gR}} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hc (G.πA c) (G.sE c) gR u)
    (d : (G.L c).doubleChart.zc.A) (x : (G.L c).doubleChart.D.R) (hx : (x : TD.Kh) = TD.ι (d : KV))
    (hxq : ∀ (m : ℕ) (a : TD.AA), (x : TD.Kh) * ((G.L c).doubleChart.g : TD.Kh) ^ m = a → a ∉ comapTiltPrime TD (comapMaximalIdeal G R hAAb)) :
    IsUnit (u (ofChartAlgebra p (G.L c).doubleChart.zc (G.L c).doubleChart.P.J (G.L c).doubleChart.P.numUnmatched d)) := by
  obtain ⟨xb, hxb⟩ := ChartCoordinates.exists_correspondModUniformizer (G.L c).doubleChart.g_ne (G.L c).doubleChart.hR (G.L c).doubleChart.hb_ne (G.L c).doubleChart.hRb x
  have hq := (G.L c).doubleChart.q_S d xb (hx ▸ hxb)
  have hs := G.hsE c _ xb hq.symm
  have hu' := hu _ _ hs.symm
  rw [hu']
  refine IsUnit.map _ ?_
  obtain ⟨m, a, b, hxa, hxb', hab⟩ := hxb
  have hb𝔭 : b ∉ comapMaximalIdeal G R hAAb := fun hb => hxq m a hxa ((mem_comapTiltPrime_iff hX hab).2 hb)
  rw [mem_comapMaximalIdeal_iff, not_not] at hb𝔭
  have hbinv : (((G.L c).doubleChart.hb : TD.Kb))⁻¹ ∈ (G.L c).doubleChart.D.Rb := by rw [(G.L c).doubleChart.hRb]; exact ChartCoordinates.inv_mem_adjoinInverse _ _
  have hbD : (((G.L c).doubleChart.hb : TD.Kb)) ∈ (G.L c).doubleChart.D.Rb := by rw [(G.L c).doubleChart.hRb]; exact ChartCoordinates.le_adjoinInverse _ _ (G.L c).doubleChart.hb.2
  let hR : R := ⟨G.ib ((G.L c).doubleChart.hb : TD.Kb), hc (G.hRb c ⟨_, hbD⟩)⟩
  have e : (⟨G.ib (b : TD.Kb), hAAb b⟩ : R) = ⟨G.ib (xb : TD.Kb), hc (G.hRb c xb)⟩ * hR ^ m :=
    Subtype.ext (by simp only [hR, Subalgebra.coe_mul, Subalgebra.coe_pow]; rw [← hxb', map_mul, map_pow])
  rw [e] at hb𝔭
  exact isUnit_of_mul_isUnit_left hb𝔭

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltPrimeLocalization
