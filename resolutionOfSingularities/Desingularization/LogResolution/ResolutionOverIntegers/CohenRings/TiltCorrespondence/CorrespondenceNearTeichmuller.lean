import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ConstantCoeffTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence


open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace CorrespondenceIffNearTeichmullerLift
open  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.natCast_mem_of_definingEquation_mem_of_monomial_mem {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j : S →+* WittVector p O) (J : Ideal (WittVector p O))
    (hξ : j (C.definingEquation p) ∈ J) (hx : j C.monomial ∈ J) : (p : WittVector p O) ∈ J := by
  have e : (p : WittVector p O) = j (C.definingEquation p) + j C.monomial * j C.g := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, map_sub, map_mul, map_natCast]; ring
  rw [e]
  exact J.add_mem hξ (J.mul_mem_right _ hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.mk_mem_span_of_mem_span_pair (ξ a x : WittVector p O) (h : x ∈ Ideal.span ({a, ξ} : Set (WittVector p O))) :
    Ideal.Quotient.mk (Ideal.span {ξ}) x ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) a} := by
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 h
  refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← hcd, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ),
    mul_zero, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.mem_span_pair_of_mk_mem_span (ξ a x : WittVector p O)
    (h : Ideal.Quotient.mk (Ideal.span {ξ}) x ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ}) a}) :
    x ∈ Ideal.span ({a, ξ} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨c0, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hc
  obtain ⟨d, hd⟩ := hc
  refine Ideal.mem_span_pair.2 ⟨c0, -d, ?_⟩
  linear_combination hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.CorrespondenceIffNearTeichmullerLift.forall_sub_mem_span_of_coord_sub_mem_of_near (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (j jτ : S →+* WittVector p O) (ϖ : O) (ξ : WittVector p O) (hϖ : ϖ ≠ 0)
    (hpI : (p : WittVector p O) ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)))
    (hq : ∀ i, j (C.coord i) - jτ (C.coord i) ∈
      Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O))) (ϖ' : O) (hϖ' : V.v ϖ' < 1)
    (hN : ∀ s, j s - jτ s ∈ Ideal.span ({WittVector.teichmuller p ϖ', ξ} : Set (WittVector p O))) :
    ∀ s, j s - jτ s ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := by
  set J := Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) with hJ
  have hv0 : 0 < V.v ϖ := pos_iff_ne_zero.2 (fun h => hϖ (V.eq_zero _ h))
  obtain ⟨N, hNlt⟩ := _root_.exists_pow_lt_of_lt_one hv0 hϖ'
  obtain ⟨c, hc⟩ := V.dvd_of_le (ϖ' ^ N) ϖ (by rw [map_pow]; exact hNlt.le)
  have haN : (Ideal.Quotient.mk J (WittVector.teichmuller p ϖ')) ^ N = 0 := by
    rw [← map_pow, ← map_pow, hc, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.subset_span (by simp) : WittVector.teichmuller p ϖ ∈ J), zero_mul]
  have hpD : ((p : ℕ) : WittVector p O ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]; exact hpI
  have hξ0 : Ideal.Quotient.mk J ξ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hfg := ringHom_ext_mod_nilpotent_of_natCast_eq_zero C (Ideal.Quotient.mk J (WittVector.teichmuller p ϖ')) N haN hpD
    ((Ideal.Quotient.mk J).comp j)
    ((Ideal.Quotient.mk J).comp jτ) (fun i => Ideal.Quotient.eq.2 (hq i)) (fun s => by
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hN s)
      refine Ideal.mem_span_singleton'.2 ⟨Ideal.Quotient.mk J a, ?_⟩
      simp only [RingHom.comp_apply]
      rw [← map_sub, ← hab, map_add, map_mul, map_mul, hξ0, mul_zero, add_zero])
  intro s
  exact Ideal.Quotient.eq.1 (RingHom.congr_fun hfg s)

end CorrespondenceIffNearTeichmullerLift

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.correspondenceIffNearTeichmullerLift_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hUN : UntiltNormIsValuation V) :
    CorrespondenceIffNearTeichmullerLift V n S := by
  intro _hAC C j jτ τ₀ τ _hL hξ hτ hT
  set ξ := j (C.definingEquation p) with hξdef
  set ϖ := boundaryMonomialAt C τ with hϖ
  obtain ⟨hTm, -, -, hle, -, h1, -, -, -, hunit, -⟩ := hUN ξ hξ
  have hjt : ∀ i, jτ (C.coord i) = WittVector.teichmuller p (τ (C.coord i)) := hT.2
  have hcc : ∀ s, WittVector.constantCoeff (jτ s) = τ s := fun s => RingHom.congr_fun hT.1 s
  have hτx : τ C.monomial = ϖ := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, hϖ, boundaryMonomialAt, map_prod]
  have hτne : ∀ i ∈ C.xs, τ (C.coord i) ≠ 0 := by
    intro i hi h
    apply hτ.1
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [h, zero_pow]
    have := C.α_pos i hi
    omega
  have hden : ∀ i, untiltNorm V ξ (jτ (C.logFactor i)) = if i ∈ C.xs then V.v (τ (C.coord i)) else 1 := by
    intro i
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    split_ifs with hi
    · rw [hjt, hTm]
    · rw [map_one]; exact hunit 1 isUnit_one
  have hdV : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C jτ j ≤ V.v ϖ ↔
      ∀ i, untiltNorm V ξ (j (C.coord i) - jτ (C.coord i)) / untiltNorm V ξ (jτ (C.logFactor i)) ≤ V.v ϖ := by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance, Finset.sup_le_iff, Finset.mem_univ, true_implies, ← hξdef]
  set I := Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) with hI
  have hϖI : WittVector.teichmuller p ϖ ∈ I := Ideal.subset_span (by simp)
  have hξI : ξ ∈ I := Ideal.subset_span (by simp)
  have hjp : ∀ s, ∃ y : WittVector p O,
      jτ s - WittVector.teichmuller p (τ s) = (p : WittVector p O) * y := fun s =>
    exists_eq_prime_mul_of_constantCoeff_eq_zero (jτ s - WittVector.teichmuller p (τ s)) (by rw [map_sub, hcc, constantCoeff_teichmuller, sub_self])
  constructor
  · rintro ⟨-, hi, hii⟩
    simp only [← hξdef, ← hϖ] at hi hii
    have hxI : j C.monomial ∈ I := by
      have := hii C.monomial
      rw [hτx] at this
      simpa using I.add_mem this hϖI
    have hpI : (p : WittVector p O) ∈ I := natCast_mem_of_definingEquation_mem_of_monomial_mem C j I hξI hxI
    refine ⟨⟨ϖ, hτ.2, fun s => ?_⟩, ?_⟩
    · apply mk_mem_span_of_mem_span_pair
      show j s - jτ s ∈ I
      obtain ⟨y, hy⟩ := hjp s
      have e : j s - jτ s = (j s - WittVector.teichmuller p (τ s)) - (p : WittVector p O) * y := by
        rw [← hy]; ring
      rw [e]
      exact I.sub_mem (hii s) (I.mul_mem_right _ hpI)
    · rw [hdV]
      intro i
      by_cases hi' : i ∈ C.xs
      · rw [hden, if_pos hi', hjt]
        exact div_le_of_le_mul₀ (by positivity) (by positivity) (hi i hi')
      · rw [hden, if_neg hi', div_one, hjt]
        exact (hle _ _).2 (hii _)
  · rintro ⟨⟨ϖ', hϖ', hSC⟩, hd⟩
    rw [hdV] at hd
    have hnum : ∀ i, untiltNorm V ξ (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
        V.v ϖ * untiltNorm V ξ (jτ (C.logFactor i)) := by
      intro i
      have := hd i
      rw [hjt] at this
      by_cases hi : i ∈ C.xs
      · rw [hden, if_pos hi] at this ⊢
        exact (div_le_iff₀ (pos_iff_ne_zero.2 (fun h => hτne i hi (V.eq_zero _ h)))).1 this
      · rw [hden, if_neg hi, div_one] at this
        rw [hden, if_neg hi, mul_one]
        exact this
    have hxs : ∀ i ∈ C.xs, untiltNorm V ξ (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
        V.v ϖ * V.v (τ (C.coord i)) := by
      intro i hi
      have := hnum i
      rwa [hden, if_pos hi] at this
    have hcoord : ∀ i, j (C.coord i) - WittVector.teichmuller p (τ (C.coord i)) ∈ I := fun i =>
      (hle _ _).1 ((hnum i).trans (mul_le_of_le_one_right (by positivity) (h1 _)))
    have hq : ∀ i, Ideal.Quotient.mk I (j (C.coord i)) =
        Ideal.Quotient.mk I (WittVector.teichmuller p (τ (C.coord i))) :=
      fun i => Ideal.Quotient.eq.2 (hcoord i)
    have hϖ0 : Ideal.Quotient.mk I (WittVector.teichmuller p ϖ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hϖI
    have hprod : Ideal.Quotient.mk I (j C.monomial) = 0 := by
      rw [← hϖ0, hϖ, boundaryMonomialAt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod, map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, map_pow, map_pow, hq]
    have hpI : (p : WittVector p O) ∈ I := natCast_mem_of_definingEquation_mem_of_monomial_mem C j I hξI (Ideal.Quotient.eq_zero_iff_mem.1 hprod)
    have hSubMemSpan := forall_sub_mem_span_of_coord_sub_mem_of_near V C j jτ ϖ ξ hτ.1 hpI (fun i => by rw [hjt]; exact hcoord i) ϖ' hϖ'
      (fun s => mem_span_pair_of_mk_mem_span ξ (WittVector.teichmuller p ϖ') _ (by rw [map_sub]; exact hSC s))
    refine ⟨hτ, hxs, fun s => ?_⟩
    obtain ⟨y, hy⟩ := hjp s
    have e : j s - WittVector.teichmuller p (τ s) = (j s - jτ s) + (p : WittVector p O) * y := by
      rw [← hy]; ring
    rw [e]
    exact I.add_mem (hSubMemSpan s) (I.mul_mem_right _ hpI)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
