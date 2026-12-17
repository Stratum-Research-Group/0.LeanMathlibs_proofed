import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartDefiningEquationPrime
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.MonomialGeneratorIdentities
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

universe u w

section
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.mul_coord_not_mem_span_natCast_coord_of_ne (p : ℕ) [Fact p.Prime] (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] {i j : Fin n} (hij : i ≠ j)
    (hp : (p : S) ∈ Q) (hti : C.coord i ∈ Q) (htj : C.coord j ∈ Q) {μ : S} (hμ : μ ∉ Q) :
    μ * C.coord j ∉ Ideal.span {(p : S), C.coord i} := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hmem
  set L := Localization.AtPrime Q
  have he : Function.Injective (![i, j] : Fin 2 → Fin n) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  obtain ⟨hy, hli⟩ := hIL C Q (k := 2) ![i, j] he hp
    (fun x => by fin_cases x; exacts [hti, htj])
  set v := fun x => (maximalIdeal L).toCotangent ⟨_, hy x⟩ with hv
  set r : S → ResidueField L := fun s => algebraMap L (ResidueField L) (algebraMap S L s) with hr
  have hs : ∀ (s : S) (x : maximalIdeal L),
      r s • (maximalIdeal L).toCotangent x = (maximalIdeal L).toCotangent (algebraMap S L s • x) := by
    intro s x
    rw [hr]
    simp only
    rw [algebraMap_smul, ← map_smul]
  have key : r a • v 0 + r b • v 1 = r μ • v 2 := by
    simp only [hv]
    rw [hs, hs, hs, ← map_add]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    change algebraMap S L a * algebraMap S L (p : S) + algebraMap S L b * algebraMap S L (C.coord i) =
      algebraMap S L μ * algebraMap S L (C.coord j)
    rw [← map_mul, ← map_mul, ← map_add, hab, map_mul]
  have h0 := Fintype.linearIndependent_iff.1 hli ![r a, r b, -r μ] (by
    rw [Fin.sum_univ_three]
    change r a • v 0 + r b • v 1 + (-r μ) • v 2 = 0
    rw [key, neg_smul, add_neg_cancel])
  have h2 : -r μ = 0 := h0 2
  have hu : IsUnit (algebraMap S L μ) := IsLocalization.map_units L (⟨μ, hμ⟩ : Q.primeCompl)
  exact (residue_ne_zero_iff_isUnit _).2 hu (neg_eq_zero.1 h2)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K}
  {U : PointSpace k K}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.IsPrimeElementIn (R : Subalgebra k K) (y : K) : Prop :=
  y ∈ R ∧ y ≠ 0 ∧ ∀ a ∈ R, ∀ b ∈ R, (∃ c ∈ R, a * b = c * y) → (∃ c ∈ R, a = c * y) ∨ (∃ c ∈ R, b = c * y)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.exists_eq_unit_mul_sublist_prod_of_dvd {R : Subalgebra k K} {ι : Type*} (f : ι → K) (hf : ∀ i, f i ∈ R) :
    ∀ L : List ι, (∀ i ∈ L, IsUnitIn R (f i) ∨ IsPrimeElementIn R (f i)) → ∀ d ∈ R, d ≠ 0 → ∀ r ∈ R,
      r * d = (L.map f).prod → ∃ u, IsUnitIn R u ∧ ∃ L' : List ι, (∀ i ∈ L', i ∈ L) ∧ d = u * (L'.map f).prod := by
  have hmem : ∀ L : List ι, (L.map f).prod ∈ R := fun L =>
    list_prod_mem (fun y hy => by obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy; exact hf i')
  intro L
  induction L with
  | nil =>
    intro _ d hd hd0 r hr h
    simp only [List.map_nil, List.prod_nil] at h
    have e : r = d⁻¹ := (mul_eq_one_iff_eq_inv₀ hd0).1 h
    exact ⟨d, ⟨hd, hd0, e ▸ hr⟩, [], by simp, by simp⟩
  | cons i L ih =>
    intro hL d hd hd0 r hr h
    rw [List.map_cons, List.prod_cons] at h
    have hL' : ∀ i' ∈ L, IsUnitIn R (f i') ∨ IsPrimeElementIn R (f i') := fun i' hi' => hL i' (by simp [hi'])
    have sub : ∀ L' : List ι, (∀ i' ∈ L', i' ∈ L) → ∀ i' ∈ L', i' ∈ i :: L :=
      fun L' h i' hi' => by simp [h i' hi']
    rcases hL i (by simp) with hU | hP
    · have e : (r * (f i)⁻¹) * d = (L.map f).prod := by
        rw [mul_comm r, mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
      obtain ⟨u, hu, L', hL'', hdu⟩ := ih hL' d hd hd0 _ (R.mul_mem hr hU.2.2) e
      exact ⟨u, hu, L', sub L' hL'', hdu⟩
    · obtain ⟨-, hf0, hpr⟩ := hP
      rcases hpr r hr d hd ⟨(L.map f).prod, hmem L, by rw [h, mul_comm]⟩ with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · have e : c * d = (L.map f).prod := by
          apply mul_left_cancel₀ hf0; rw [← h]; ring
        obtain ⟨u, hu, L', hL'', hdu⟩ := ih hL' d hd hd0 c hc e
        exact ⟨u, hu, L', sub L' hL'', hdu⟩
      · have hc0 : c ≠ 0 := by rintro rfl; exact hd0 (zero_mul _)
        have e : r * c = (L.map f).prod := by
          apply mul_left_cancel₀ hf0; rw [← h]; ring
        obtain ⟨u, hu, L', hL'', hcu⟩ := ih hL' c hc hc0 r hr e
        refine ⟨u, hu, i :: L', ?_, ?_⟩
        · intro i' hi'
          rcases List.mem_cons.1 hi' with rfl | h'
          · simp
          · simp [hL'' i' h']
        · rw [hcu, List.map_cons, List.prod_cons]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.prod_coordinate_pow_exponent_mem (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {q : Ideal c.A} (hxq : ∀ i ∈ c.C.xs, c.xA i ∈ q) :
    (∏ i, c.xA i ^ c.C.α i) ∈ q := by
  obtain ⟨i, hi⟩ := c.C.xs_ne
  exact Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (hxq i hi)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.isPrimeElementIn_coordinate (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {q : Ideal c.A} (hq : q.IsPrime)
    {i : Fin c.n} (hi : i ∈ c.C.xs) (hxi : c.xA i ∈ q) :
    IsPrimeElementIn (localizationAt c.A q) ((c.xA i : c.A) : K) := by
  obtain ⟨Q, hQ, hcQ, hQq⟩ := ChartDomainShrinking.exists_isPrime_comap_of_monomial_mem c.fch c.hx q
    (Ideal.mem_of_dvd _ ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
      (Finset.dvd_prod_of_mem (fun i => c.xA i ^ c.C.α i) (Finset.mem_univ i))) hxi)
  have hP := ChartDomainShrinking.isPrime_map_span_of_isPrime_map_span_natCast_coord c.fch c.hx hi q Q hcQ hQq hxi
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.isPrime_map_span_natCast_coord p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationIsRegular_of_kunzRegularity hK) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK) c.C Q i
      (hcQ (Ideal.subset_span (by simp))) ((hQq _ _ (c.hx i).symm).2 hxi))
  have hx0 : ((c.xA i : c.A) : K) ≠ 0 := by
    intro h0
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.generator_ne_zero c.C c.fch
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [show c.xA i = 0 from Subtype.ext h0]; exact zero_pow (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi)))
  refine ⟨le_localizationAt c.A q (c.xA i).2, hx0, ?_⟩
  rintro a ha b hb ⟨e, he, hab⟩
  obtain ⟨a0, s1, hs1, rfl⟩ := (mem_localizationAt_iff hq).1 ha
  obtain ⟨b0, s2, hs2, rfl⟩ := (mem_localizationAt_iff hq).1 hb
  obtain ⟨e0, s3, hs3, rfl⟩ := (mem_localizationAt_iff hq).1 he
  have n1 := coe_ne_zero_of_not_mem hs1
  have n2 := coe_ne_zero_of_not_mem hs2
  have n3 := coe_ne_zero_of_not_mem hs3
  have hK' : (a0 : K) * b0 * s3 = (e0 : K) * s1 * s2 * ((c.xA i : c.A) : K) := by
    field_simp at hab
    linear_combination hab
  have hm : s3 * (a0 * b0) ∈ Ideal.span {c.xA i} := Ideal.mem_span_singleton'.2 ⟨e0 * s1 * s2, Subtype.ext (by
    simp only [Subalgebra.coe_mul]; linear_combination -hK')⟩
  have res : ∀ (f s : c.A), s ∉ q → (∃ μ', μ' ∉ q ∧ μ' * f ∈ Ideal.span {c.xA i}) →
      ∃ d ∈ localizationAt c.A q, (f : K) / (s : K) = d * ((c.xA i : c.A) : K) := by
    rintro f s hs ⟨μ', hμ0, hf⟩
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 hf
    have n4 := coe_ne_zero_of_not_mem hμ0
    have n5 := coe_ne_zero_of_not_mem hs
    refine ⟨(h : K) / ((μ' * s : c.A) : K),
      (mem_localizationAt_iff hq).2 ⟨h, μ' * s, fun hm' => (hq.mem_or_mem hm').elim hμ0 hs, rfl⟩, ?_⟩
    have hK2 := congrArg (fun z : c.A => (z : K)) hh
    simp only [Subalgebra.coe_mul] at hK2 ⊢
    field_simp
    linear_combination -hK2
  have h1 := ChartDomainShrinking.mem_map_localization_iff_exists_mul_mem.2 ⟨s3, hs3, hm⟩
  rw [map_mul] at h1
  exact (hP.mem_or_mem h1).imp (fun h => res a0 s1 hs1 (ChartDomainShrinking.mem_map_localization_iff_exists_mul_mem.1 h))
    (fun h => res b0 s2 hs2 (ChartDomainShrinking.mem_map_localization_iff_exists_mul_mem.1 h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates.not_exists_coordinate_eq_mul_coordinate_of_ne (hK : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.KunzRegularity.{u} p) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {q : Ideal c.A} (hq : q.IsPrime)
    (hxq : ∀ i ∈ c.C.xs, c.xA i ∈ q) {i j : Fin c.n} (hij : i ≠ j) (hi : i ∈ c.C.xs) (hj : j ∈ c.C.xs) :
    ¬ ∃ d ∈ localizationAt c.A q, ((c.xA j : c.A) : K) = d * ((c.xA i : c.A) : K) := by
  rintro ⟨d, hd, hdx⟩
  obtain ⟨Q, hQ, hcQ, hQq⟩ := ChartDomainShrinking.exists_isPrime_comap_of_monomial_mem c.fch c.hx q (prod_coordinate_pow_exponent_mem c hxq)
  obtain ⟨a0, s, hs, rfl⟩ := (mem_localizationAt_iff hq).1 hd
  have n1 := coe_ne_zero_of_not_mem hs
  have hA : s * c.xA j = a0 * c.xA i := Subtype.ext (by
    simp only [Subalgebra.coe_mul]; rw [hdx]; field_simp)
  obtain ⟨μ, hμ⟩ := Ideal.Quotient.mk_surjective (c.fch.ι s)
  have h1 := congrArg (ChartDomainShrinking.chartToQuotient c.fch (ChartDomainShrinking.completionIdeal_le_span_natCast_coord hi)) hA
  rw [map_mul, map_mul, ChartDomainShrinking.chartToQuotient_eq_mk _ _ hμ, ChartDomainShrinking.chartToQuotient_eq_mk _ _ (c.hx j).symm, ChartDomainShrinking.chartToQuotient_eq_mk _ _ (c.hx i).symm,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp) : c.C.coord i ∈ Ideal.span {(p : c.S), c.C.coord i}), mul_zero,
    ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h1
  exact mul_coord_not_mem_span_natCast_coord_of_ne p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.cotangentLinearIndependentOfCoordsMem_of_kunzRegularity hK) c.C Q hij (hcQ (Ideal.subset_span (by simp)))
    ((hQq _ _ (c.hx i).symm).2 (hxq i hi)) ((hQq _ _ (c.hx j).symm).2 (hxq j hj)) (fun h => hs ((hQq _ _ hμ).1 h)) h1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.PrimeCoordinates
