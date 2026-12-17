import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductVariables
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {q : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}

theorem mem_span_prod_coordinate_pow_of_eq_monomial_mul (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart q π U) {a : c.A} {y : c.S} (h : c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial * y)) :
    a ∈ Ideal.span {∏ j, c.xA j ^ c.C.α j} := by
  have := (c.fch.modπ 1).2 a ⟨y, by rw [pow_one]; exact h⟩
  rwa [pow_one] at this

theorem isPrime_span_coordinate_of_isPrime_span_coord (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart q π U) (i : Fin c.n) (hi : i ∈ c.C.xs)
    (hP : (Ideal.span {(q : c.S), c.C.coord i}).IsPrime) : (Ideal.span {c.xA i}).IsPrime := by
  have h0 : c.C.α i ≠ 0 := by have := c.C.α_pos i hi; omega
  obtain ⟨w, hw⟩ : c.C.coord i ∣ c.C.monomial := (dvd_pow_self _ h0).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hd : c.xA i ∣ ∏ j, c.xA j ^ c.C.α j := (dvd_pow_self _ h0).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hle : Ideal.span {c.C.definingEquation q} ≤ Ideal.span {(q : c.S), c.C.coord i} := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_span_pair.2 ⟨1, -(w * c.C.g), by simp only [StrictLogChart.definingEquation, hw]; ring⟩
  have hk : Ideal.span {c.xA i} = RingHom.ker ((Ideal.Quotient.factor hle).comp c.fch.ι) := by
    refine le_antisymm ?_ fun a ha => ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, c.hx,
        Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
      rw [RingHom.mem_ker, RingHom.comp_apply, ← hs, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.1 ha
      obtain ⟨r, y, hr⟩ := (c.fch.modπ 1).1 v
      have h1 := mem_span_prod_coordinate_pow_of_eq_monomial_mul c (a := a - c.xA i * r) (y := u * c.C.g + c.C.coord i * y) (by
        rw [map_sub, map_mul, c.hx, ← hs, eq_sub_of_add_eq' (eq_add_of_sub_eq hr).symm]
        have hF : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation q}) (q : c.S) =
            Ideal.Quotient.mk _ c.C.monomial * Ideal.Quotient.mk _ c.C.g := by
          rw [← map_mul, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _
        simp only [map_mul, map_add, pow_one]
        rw [hF]; ring)
      have h2 := Ideal.add_mem _ (Ideal.span_singleton_le_span_singleton.2 hd h1)
        (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self (c.xA i)))
      rwa [sub_add_cancel] at h2
  haveI := (Ideal.Quotient.isDomain_iff_prime _).2 hP
  rw [hk]; exact RingHom.ker_isPrime _

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
variable (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V)

abbrev chartCoordinate (m : Fin L.doubleChart.zc.n) : KV := (L.doubleChart.zc.xA m : KV)

theorem chartCoordinate_mem_subalgebra (m : Fin L.doubleChart.zc.n) : chartCoordinate L m ∈ L.doubleChart.zc.A := (L.doubleChart.zc.xA m).2

theorem isPrime_span_chartCoordinate (m : Fin L.doubleChart.zc.n) (hm : m ∈ L.doubleChart.zc.C.xs) :
    (Ideal.span {(⟨chartCoordinate L m, chartCoordinate_mem_subalgebra L m⟩ : L.doubleChart.zc.A)}).IsPrime := by
  obtain ⟨i, rfl⟩ := (finCongr L.hn).surjective m
  have hP := (Ideal.Quotient.isDomain_iff_prime _).1 (L.tauData.domx i ((L.hxs i).2 hm))
  have h1 := Ideal.map_isPrime_of_equiv L.eS (I := Ideal.span {(p : L.tauData.c.S), L.tauData.c.C.coord i})
  rw [Ideal.map_span, Set.image_pair, map_natCast, L.ht] at h1
  exact isPrime_span_coordinate_of_isPrime_span_coord L.doubleChart.zc _ hm h1

theorem not_isUnitIn_embedding_chartCoordinate (m : Fin L.doubleChart.zc.n) (hm : m ∈ L.doubleChart.zc.C.xs) : ¬ IsUnitIn L.doubleChart.D.R (TD.ι (chartCoordinate L m)) := by
  obtain ⟨i, rfl⟩ := (finCongr L.hn).surjective m
  have h0 : chartCoordinate L (finCongr L.hn i) ∈ nonUnitsIn L.doubleChart.R0 := by
    have h1 := L.tauData.xsR i ((L.hxs i).2 hm)
    have hb := L.doubleChart.R0_bd
    rw [L.doubleChart.zc.pi _ L.doubleChart.R0_mem] at hb
    obtain ⟨P, hP, e⟩ := L.doubleChart.R0_mem
    let a' : L.doubleChart.zc.A := ⟨L.tauData.c.xA i, L.hA ▸ (L.tauData.c.xA i).2⟩
    have h2 : L.doubleChart.zc.xA (finCongr L.hn i) - a' ∈ Ideal.span {∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j} :=
      mem_span_prod_coordinate_pow_of_eq_monomial_mul L.doubleChart.zc (y := 0) (by
        rw [map_sub, L.doubleChart.zc.hx, L.hσ _ a' _ rfl (L.tauData.c.hx i), L.ht, mul_zero, map_zero]; exact sub_self _)
    replace h1 : (a' : KV) ∈ nonUnitsIn (localizationAt L.doubleChart.zc.A P) := (congrArg (fun R => (a' : KV) ∈ nonUnitsIn R) e).mp h1
    replace hb : (1 : KV) ∉ spanIn (localizationAt L.doubleChart.zc.A P) {((∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j : L.doubleChart.zc.A) : KV)} :=
      (congrArg (fun R => (1 : KV) ∉ spanIn R {((∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j : L.doubleChart.zc.A) : KV)}) e).mp hb
    refine (congrArg (fun R => chartCoordinate L (finCongr L.hn i) ∈ nonUnitsIn R) e).mpr ?_
    have h3 : (∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j) ∈ P := by
      by_contra hn
      have hu := isUnitIn_localizationAt_of_not_mem hn
      exact hb (Submodule.mem_span_singleton.2 ⟨⟨_, hu.2.2⟩, inv_mul_cancel₀ hu.2.1⟩)
    have h4 : a' ∈ P := by by_contra hn; exact h1.2 (isUnitIn_localizationAt_of_not_mem hn)
    have h5 := P.add_mem ((Ideal.span_singleton_le_iff_mem P).2 h3 h2) h4
    rw [sub_add_cancel] at h5
    exact coe_mem_nonUnits_localizationAt hP h5
  obtain ⟨R, hR, -, hnon⟩ := L.doubleChart.overR
  intro hU
  have hle : L.doubleChart.D.R ≤ R := by obtain ⟨P, -, rfl⟩ := hR; exact le_localizationAt _ _
  exact (hnon _ h0).2 (isUnitIn_of_le hle hU)

theorem matching_mem_logCoords (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) : (L.doubleChart.P.μ ⟨k, hk⟩).1 ∈ L.doubleChart.zc.C.xs :=
  L.hJ ▸ (L.doubleChart.P.μ ⟨k, hk⟩).2

theorem coord_eq_chartCoordinate_mul_unitFactor (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    TD.coord k = TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) * ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh) := by
  obtain ⟨hu, he, -⟩ := L.doubleChart.P.hlam k hk
  have h0 := (isUnitIn_of_isUnit hu).2.1
  rw [he, div_mul_cancel₀ _ h0]

theorem isUnitIn_unitFactor (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) : IsUnitIn L.doubleChart.D.R ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh) :=
  isUnitIn_of_isUnit (L.doubleChart.P.hlam k hk).1

theorem dvdIn_chartCoordinate_of_eq_mul (m : Fin L.doubleChart.zc.n) (hm : m ∈ L.doubleChart.zc.C.xs) {a : KV} (ha : a ∈ L.doubleChart.zc.A) {b : TD.Kh}
    (hb : b ∈ L.doubleChart.D.R) (e : TD.ι a = TD.ι (chartCoordinate L m) * b) : DvdIn L.doubleChart.zc.A (chartCoordinate L m) a := by
  obtain ⟨S0, hgen, hs, hev⟩ := exists_evalRingHom_denominator_productVariables L.doubleChart.P
  have := mem_span_singleton_of_embedding_eq_mul TD.ι (productVariables L.doubleChart.P) (fun P hP => L.doubleChart.P.indep P hP) L.doubleChart.D.R S0 hgen hs hev
    ⟨chartCoordinate L m, chartCoordinate_mem_subalgebra L m⟩ (isPrime_span_chartCoordinate L m hm) (not_isUnitIn_embedding_chartCoordinate L m hm) ⟨a, ha⟩ b hb e
  exact dvdIn_of_mem_span_singleton le_rfl this

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem mem_comapBase_iff {R' : Subalgebra k K'} {a : K} : a ∈ comapBase R' ↔ algebraMap K K' a ∈ R' := Iff.rfl

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_comapBase_iff, mem_comapBase_iff, map_inv₀, ne_eq, ne_eq, map_eq_zero]
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem algebraMap_eq_embedding_and_space_eq_spec (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) :
    (∀ x : KV, algebraMap KV TD.Kh x = TD.ι x) ∧ TD.T.F.X = spec TD.AA ∧
    (∀ i, TD.coord i ∈ TD.AA ∧ TD.tiltCoord i ∈ TD.AAb) ∧ HasGenericPointOfFibers FV.X TD.T.F.X := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, -, -, -, h14, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h30, -⟩ := TD.clauses
  exact ⟨h1, h14, fun i => ⟨(TD.XA i).2, (TD.XbA i).2⟩, h30⟩

theorem embedding_mem_affineRing (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {a : KV} (ha : a ∈ L.doubleChart.zc.A) : TD.ι a ∈ L.doubleChart.D.R := by
  obtain ⟨-, -, -, hev⟩ := exists_evalRingHom_denominator_productVariables L.doubleChart.P
  have := hev (MvPolynomial.C ⟨a, ha⟩)
  rwa [evalRingHom_C] at this

theorem exists_mul_pow_eq_of_mem_adjoinInverse {A : Subalgebra Λ TD.Kh} {g : TD.Kh} (hg : g ≠ 0) (hgA : g ∈ A) {y : TD.Kh} (hy : y ∈ adjoinInverse A g) :
    ∃ a ∈ A, ∃ n : ℕ, y * g ^ n = a := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | rfl
    · exact ⟨x, hx, 0, by simp⟩
    · exact ⟨1, one_mem _, 1, by field_simp⟩
  | algebraMap c => exact ⟨_, A.algebraMap_mem c, 0, by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a, ha, n, e⟩ := h₁; obtain ⟨b, hb, m, f⟩ := h₂
    refine ⟨a * g ^ m + b * g ^ n, add_mem (mul_mem ha (pow_mem ?_ _)) (mul_mem hb (pow_mem ?_ _)), n + m, ?_⟩
    · exact hgA
    · exact hgA
    · rw [← e, ← f]; ring
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a, ha, n, e⟩ := h₁; obtain ⟨b, hb, m, f⟩ := h₂
    exact ⟨a * b, mul_mem ha hb, n + m, by rw [← e, ← f]; ring⟩

def coordElement (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (k : Fin TD.r) : TD.AA := ⟨TD.coord k, ((algebraMap_eq_embedding_and_space_eq_spec TD).2.2.1 k).1⟩

def localizationAtCoordHyperplane (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV) (k : Fin TD.r) : Subalgebra Λ TD.Kh :=
  localizationAt TD.AA (Ideal.span {coordElement TD k})

theorem isPrime_span_coordElement (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) : (Ideal.span {coordElement TD k}).IsPrime :=
  (hP k (coordElement TD k) ⟨TD.tiltCoord k, ((algebraMap_eq_embedding_and_space_eq_spec TD).2.2.1 k).2⟩ rfl rfl).1

theorem localizationAtCoordHyperplane_mem_space (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) : localizationAtCoordHyperplane TD k ∈ TD.T.F.X := by
  rw [(algebraMap_eq_embedding_and_space_eq_spec TD).2.1]; exact ⟨_, isPrime_span_coordElement hP k, rfl⟩

variable (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V)

theorem denominator_not_mem_span_coordElement (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) : L.doubleChart.g ∉ Ideal.span {coordElement TD k} := by
  intro hg
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hg
  have hm := matching_mem_logCoords L k hk
  apply not_isUnitIn_embedding_chartCoordinate L _ hm
  have hX := coord_eq_chartCoordinate_mul_unitFactor L k hk
  have hlam := isUnitIn_unitFactor L k hk
  have hg0 : ((L.doubleChart.g : TD.AA) : TD.Kh) ≠ 0 := L.doubleChart.g_ne
  have hginv : ((L.doubleChart.g : TD.AA) : TD.Kh)⁻¹ ∈ L.doubleChart.D.R := by
    rw [L.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inr rfl)
  have hcR : ((c : TD.AA) : TD.Kh) ∈ L.doubleChart.D.R := by
    rw [L.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inl c.2)
  have hgc : ((L.doubleChart.g : TD.AA) : TD.Kh) = (c : TD.Kh) * TD.coord k := by
    rw [← hc]; rfl
  have hx0 : TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hX; rw [hX, mul_zero] at hgc; exact hg0 hgc
  refine ⟨embedding_mem_affineRing L (chartCoordinate_mem_subalgebra L _), hx0, ?_⟩
  have : (TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1))⁻¹ =
      ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh) * (c : TD.Kh) * ((L.doubleChart.g : TD.AA) : TD.Kh)⁻¹ := by
    rw [hgc, hX]; field_simp [hlam.2.1, hx0]
    have hc0 : (c : TD.Kh) ≠ 0 := by rintro h; rw [h, zero_mul] at hgc; exact hg0 hgc
    field_simp
  rw [this]; exact mul_mem (mul_mem hlam.1 hcR) hginv

theorem affineRing_le_localizationAtCoordHyperplane (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) : L.doubleChart.D.R ≤ localizationAtCoordHyperplane TD k := by
  rw [L.doubleChart.hR]
  exact Algebra.adjoin_le (Set.union_subset (fun x hx => le_localizationAt _ _ hx)
    (Set.singleton_subset_iff.2 (isUnitIn_localizationAt_of_not_mem (denominator_not_mem_span_coordElement L k hk)).2.2))

theorem exists_eq_coord_mul_of_not_isUnitIn (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) {y : TD.Kh} (hy : y ∈ L.doubleChart.D.R)
    (hn : ¬ IsUnitIn (localizationAtCoordHyperplane TD k) y) : ∃ c ∈ L.doubleChart.D.R, y = TD.coord k * c := by
  have hgA : ((L.doubleChart.g : TD.AA) : TD.Kh) ∈ TD.AA := L.doubleChart.g.2
  rw [L.doubleChart.hR] at hy
  obtain ⟨a, ha, n, e⟩ := exists_mul_pow_eq_of_mem_adjoinInverse L.doubleChart.g_ne hgA hy
  rw [← L.doubleChart.hR] at hy
  obtain ⟨a', b', ha', hb', rfl⟩ :=
    (mem_nonUnits_localizationAt_iff (isPrime_span_coordElement hP k)).1 ⟨affineRing_le_localizationAtCoordHyperplane L hP k hk hy, hn⟩
  have hg := denominator_not_mem_span_coordElement L k hk
  have e2 : (⟨a, ha⟩ : TD.AA) * b' = a' * L.doubleChart.g ^ n := Subtype.ext (by
    push_cast; rw [← e]; field_simp [coe_ne_zero_of_not_mem hb'])
  have h1 : (⟨a, ha⟩ : TD.AA) * b' ∈ Ideal.span {coordElement TD k} := e2 ▸ Ideal.mul_mem_right _ _ ha'
  have h2 := ((isPrime_span_coordElement hP k).mem_or_mem h1).resolve_right hb'
  obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.1 h2
  have hgn : ((L.doubleChart.g : TD.AA) : TD.Kh) ^ n ≠ 0 := pow_ne_zero _ L.doubleChart.g_ne
  refine ⟨(c0 : TD.Kh) / ((L.doubleChart.g : TD.AA) : TD.Kh) ^ n, ?_, ?_⟩
  · rw [div_eq_mul_inv, ← inv_pow]
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [L.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inl c0.2)
    · rw [L.doubleChart.hR]; exact Algebra.subset_adjoin (Or.inr rfl)
  · have h3 : a = (c0 : TD.Kh) * TD.coord k := (congrArg Subtype.val hc0).symm
    calc ((a' : TD.Kh) / b') = ((a' : TD.Kh) / b' * ((L.doubleChart.g : TD.AA) : TD.Kh) ^ n) /
          ((L.doubleChart.g : TD.AA) : TD.Kh) ^ n := by field_simp
      _ = TD.coord k * ((c0 : TD.Kh) / ((L.doubleChart.g : TD.AA) : TD.Kh) ^ n) := by rw [e, h3]; ring

theorem localizationAtCoordHyperplane_dominates (hP : BoundaryComponentsPrime TD) (k : Fin TD.r) (hk : k ∈ L.doubleChart.P.I) :
    Dominates (comapBase (K := KV) (localizationAtCoordHyperplane TD k))
      (localizationAt L.doubleChart.zc.A (Ideal.span {(⟨chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1, chartCoordinate_mem_subalgebra L _⟩ : L.doubleChart.zc.A)})) := by
  have hm := matching_mem_logCoords L k hk
  have hpr := isPrime_span_chartCoordinate L _ hm
  have halg := (algebraMap_eq_embedding_and_space_eq_spec TD).1
  have hunit : ∀ b : L.doubleChart.zc.A, b ∉ Ideal.span {(⟨chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1, chartCoordinate_mem_subalgebra L _⟩ : L.doubleChart.zc.A)} →
      IsUnitIn (localizationAtCoordHyperplane TD k) (TD.ι b) := by
    intro b hb
    by_contra hn
    obtain ⟨c, hc, e⟩ := exists_eq_coord_mul_of_not_isUnitIn L hP k hk (embedding_mem_affineRing L b.2) hn
    have e2 : TD.ι (b : KV) = TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) * (((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh) * c) := by
      rw [e, coord_eq_chartCoordinate_mul_unitFactor L k hk]; ring
    obtain ⟨d, hd, e3⟩ := dvdIn_chartCoordinate_of_eq_mul L _ hm b.2 (mul_mem (L.doubleChart.P.lam k).2 hc) e2
    exact hb (Ideal.mem_span_singleton'.2 ⟨⟨d, hd⟩, Subtype.ext (by rw [e3]; push_cast; ring)⟩)
  have hxn : TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) ∈ nonUnitsIn (localizationAtCoordHyperplane TD k) := by
    have hX : TD.coord k ∈ nonUnitsIn (localizationAtCoordHyperplane TD k) := (mem_nonUnits_localizationAt_iff (isPrime_span_coordElement hP k)).2 ⟨coordElement TD k, 1,
      Ideal.mem_span_singleton_self _, fun h => (isPrime_span_coordElement hP k).ne_top ((Ideal.eq_top_iff_one _).2 h), by simp [coordElement]⟩
    have hl := isUnitIn_unitFactor L k hk
    have : TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) = TD.coord k * ((L.doubleChart.P.lam k : L.doubleChart.D.R) : TD.Kh)⁻¹ := by
      rw [coord_eq_chartCoordinate_mul_unitFactor L k hk]; field_simp [hl.2.1]
    rw [this]; exact mul_mem_nonUnits hX (affineRing_le_localizationAtCoordHyperplane L hP k hk hl.2.2)
  have hmem : ∀ w ∈ localizationAt L.doubleChart.zc.A (Ideal.span {(⟨chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1, chartCoordinate_mem_subalgebra L _⟩ : L.doubleChart.zc.A)}),
      w ∈ comapBase (K := KV) (localizationAtCoordHyperplane TD k) := by
    intro w hw
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hpr).1 hw
    rw [mem_comapBase_iff, halg, map_div₀, div_eq_mul_inv]
    exact mul_mem (affineRing_le_localizationAtCoordHyperplane L hP k hk (embedding_mem_affineRing L a.2)) (hunit b hb).2.2
  refine ⟨hmem, fun w hw => ⟨hmem w hw.1, fun hU => ?_⟩⟩
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_nonUnits_localizationAt_iff hpr).1 hw
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [isUnitIn_comapBase_iff, halg] at hU
  have : TD.ι (((c * ⟨chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1, chartCoordinate_mem_subalgebra L _⟩ : L.doubleChart.zc.A) : KV) / (b : KV)) =
      TD.ι (chartCoordinate L (L.doubleChart.P.μ ⟨k, hk⟩).1) * (TD.ι (c : KV) * (TD.ι (b : KV))⁻¹) := by
    rw [map_div₀]; push_cast; rw [map_mul]; ring
  rw [this] at hU
  exact (mul_mem_nonUnits hxn (mul_mem (affineRing_le_localizationAtCoordHyperplane L hP k hk (embedding_mem_affineRing L c.2)) (hunit b hb).2.2)).2 hU

theorem chartCoordinate_ne_zero [FaithfulSMul Λ KV] (hΛ : ExistsWittBase p red t) (m : Fin L.doubleChart.zc.n) (hm : m ∈ L.doubleChart.zc.C.xs) : chartCoordinate L m ≠ 0 := by
  intro h0
  obtain ⟨_, _, e, s, φ, hB⟩ := hΛ
  have h1 : ((p : ℕ) : L.doubleChart.zc.A) ∈ Ideal.span {∏ j, L.doubleChart.zc.xA j ^ L.doubleChart.zc.C.α j} :=
    mem_span_prod_coordinate_pow_of_eq_monomial_mul L.doubleChart.zc (y := L.doubleChart.zc.C.g) (by
      rw [map_natCast, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _)
  rw [Finset.prod_eq_zero (Finset.mem_univ m) (by
    rw [show L.doubleChart.zc.xA m = 0 from Subtype.ext h0]; exact zero_pow (by have := L.doubleChart.zc.C.α_pos m hm; omega)),
    Ideal.span_singleton_zero, Ideal.mem_bot] at h1
  refine hB.p_ne_zero (FaithfulSMul.algebraMap_injective Λ KV ?_)
  rw [map_natCast, map_zero]
  simpa using congrArg Subtype.val h1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinateHyperplane
