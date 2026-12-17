import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ConstantCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.UnramifiedUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.forall_sub_mem_span_of_coord_sub_mem_of_hasSameCenter (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type w} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j jτ : S →+* WittVector p O) (I : Ideal (WittVector p O))
    (hq : ∀ i, j (C.coord i) - jτ (C.coord i) ∈ I)
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jτ j) : ∀ s, j s - jτ s ∈ I := by
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S := C.eft
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (WittVector p O ⧸ I) :=
    ((Ideal.Quotient.mk I).comp (j.comp C.τ)).toAlgebra
  have hagree : (Ideal.Quotient.mk I).comp (jτ.comp C.τ) =
      (Ideal.Quotient.mk I).comp (j.comp C.τ) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) (fun i => by
      show Ideal.Quotient.mk I (jτ (C.coord i)) = Ideal.Quotient.mk I (j (C.coord i))
      exact (Ideal.Quotient.eq.2 (hq i)).symm)
  let f : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ I :=
    { (Ideal.Quotient.mk I).comp j with commutes' := fun _ => rfl }
  let g : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ I :=
    { (Ideal.Quotient.mk I).comp jτ with commutes' := fun r => RingHom.congr_fun hagree r }
  let Mq : Ideal (WittVector p O ⧸ I) :=
    Ideal.map (Ideal.Quotient.mk I) (Ideal.comap WittVector.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ltOneIdeal V))
  have hM : ∀ x, x - 1 ∈ Mq → IsUnit x := by
    intro x hx
    obtain ⟨m, hm, hmx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    have hm' : V.v (WittVector.constantCoeff m) < 1 := hm
    have hx' : x = Ideal.Quotient.mk I (1 + m) := by rw [map_add, map_one, hmx]; ring
    rw [hx']
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.isUnit_of_valuation_constantCoeff_eq_one V _ ?_).map _
    rw [map_add, map_one, V.v.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  have hfg : ∀ s, f s - g s ∈ Mq := by
    intro s
    show Ideal.Quotient.mk I (j s) - Ideal.Quotient.mk I (jτ s) ∈ Mq
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _
      (show WittVector.constantCoeff (j s - jτ s) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.ltOneIdeal V from hSC s)
  have hfg' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.algHom_eq_of_formallyUnramified_of_sub_mem f g Mq hM hfg
  intro s
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun hfg' s)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] (hUN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall V n S := by
  intro _hAC C j jτ τ₀ τ _hL hξ hτ hT
  set ξ := j (C.equation p) with hξdef
  set ϖ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ with hϖ
  obtain ⟨hTm, -, -, hle, -, h1, -, -, -, hunit, -⟩ := hUN ξ hξ
  have hjt : ∀ i, jτ (C.coord i) = WittVector.teichmuller p (τ (C.coord i)) := hT.2
  have hcc : ∀ s, WittVector.constantCoeff (jτ s) = τ s := fun s => RingHom.congr_fun hT.1 s
  have hτne : ∀ i ∈ C.xs, τ (C.coord i) ≠ 0 := by
    intro i hi h
    apply hτ.1
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [h, zero_pow]
    have := C.α_pos i hi
    omega
  have hden : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jτ (C.logCoordOrOne i)) = if i ∈ C.xs then V.v (τ (C.coord i)) else 1 := by
    intro i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
    split_ifs with hi
    · rw [hjt, hTm]
    · rw [map_one]; exact hunit 1 isUnit_one
  have hdV : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ j ≤ V.v ϖ ↔
      ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i) - jτ (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jτ (C.logCoordOrOne i)) ≤ V.v ϖ := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist, Finset.sup_le_iff, Finset.mem_univ, true_implies, ← hξdef]
  constructor
  · rintro ⟨-, hi, hii⟩
    simp only [← hξdef, ← hϖ] at hi hii
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hii s)
      obtain ⟨a0, w, ha0, -, hξeq⟩ := hξ
      have e : WittVector.constantCoeff (j s - jτ s) =
          WittVector.constantCoeff a * ϖ + WittVector.constantCoeff b * a0 := by
        rw [map_sub, hcc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller (p := p) (τ s), ← map_sub, ← hab, map_add, map_mul, map_mul,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller, hξeq, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_natCast_prime, zero_mul, add_zero]
      rw [e]
      apply V.v.map_add_lt
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) hτ.2
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one _)) ha0
    · rw [hdV]
      intro i
      by_cases hi' : i ∈ C.xs
      · rw [hden, if_pos hi', hjt]
        exact div_le_of_le_mul₀ (by positivity) (by positivity) (hi i hi')
      · rw [hden, if_neg hi', div_one, hjt]
        exact (hle _ _).2 (hii _)
  · rintro ⟨hSC, hd⟩
    rw [hdV] at hd
    have hnum : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
        V.v ϖ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (jτ (C.logCoordOrOne i)) := by
      intro i
      have := hd i
      rw [hjt] at this
      by_cases hi : i ∈ C.xs
      · rw [hden, if_pos hi] at this ⊢
        exact (div_le_iff₀ (pos_iff_ne_zero.2 (fun h => hτne i hi (V.eq_zero _ h)))).1 this
      · rw [hden, if_neg hi, div_one] at this
        rw [hden, if_neg hi, mul_one]
        exact this
    have hxs : ∀ i ∈ C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i) - WittVector.teichmuller p (τ (C.coord i))) ≤
        V.v ϖ * V.v (τ (C.coord i)) := by
      intro i hi
      have := hnum i
      rwa [hden, if_pos hi] at this
    set I := Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) with hI
    have hcoord : ∀ i, j (C.coord i) - WittVector.teichmuller p (τ (C.coord i)) ∈ I := fun i =>
      (hle _ _).1 ((hnum i).trans (mul_le_of_le_one_right (by positivity) (h1 _)))
    have hq : ∀ i, Ideal.Quotient.mk I (j (C.coord i)) =
        Ideal.Quotient.mk I (WittVector.teichmuller p (τ (C.coord i))) :=
      fun i => Ideal.Quotient.eq.2 (hcoord i)
    have hϖ0 : Ideal.Quotient.mk I (WittVector.teichmuller p ϖ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    have hξ0 : Ideal.Quotient.mk I ξ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
    have hprod : Ideal.Quotient.mk I (j (∏ i, C.coord i ^ C.α i)) = 0 := by
      rw [← hϖ0, hϖ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, map_pow, map_pow, hq]
    have hpI : (p : WittVector p O) ∈ I := by
      have e : (p : WittVector p O) = ξ + j (∏ i, C.coord i ^ C.α i) * j C.g := by
        rw [hξdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]; ring
      rw [← Ideal.Quotient.eq_zero_iff_mem, e, map_add, map_mul, hξ0, hprod, zero_mul, add_zero]
    have hmain := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.forall_sub_mem_span_of_coord_sub_mem_of_hasSameCenter V C j jτ I (fun i => by rw [hjt]; exact hcoord i) hSC
    refine ⟨hτ, hxs, fun s => ?_⟩
    obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.exists_eq_prime_mul_of_constantCoeff_eq_zero (jτ s - WittVector.teichmuller p (τ s))
      (by rw [map_sub, hcc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondsIffInBall.constantCoeff_teichmuller, sub_self])
    have e : j s - WittVector.teichmuller p (τ s) = (j s - jτ s) + (p : WittVector p O) * y := by
      rw [← hy]; ring
    rw [e]
    exact I.add_mem (hmain s) (I.mul_mem_right _ hpI)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
