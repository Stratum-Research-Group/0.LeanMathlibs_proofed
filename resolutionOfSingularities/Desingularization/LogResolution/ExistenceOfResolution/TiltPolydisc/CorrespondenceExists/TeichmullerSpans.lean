import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib.RingTheory.Smooth.AdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.mem_span_teichmuller_natCast_of_constantCoeff_mem (ϖ : O) (x : WittVector p O)
    (hx : WittVector.constantCoeff x ∈ Ideal.span {ϖ}) :
    x ∈ Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
  have h0 : WittVector.constantCoeff
      (x - WittVector.teichmuller p ϖ * WittVector.teichmuller p c) = 0 := by
    rw [map_sub, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, ← hc, mul_comm, sub_self]
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero _ h0
  have : x = WittVector.teichmuller p c * WittVector.teichmuller p ϖ
      + y * (p : WittVector p O) := by linear_combination hy
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.constantCoeff_mem_span_of_mem_span_teichmuller_natCast (ϖ : O) (x : WittVector p O)
    (hx : x ∈ Ideal.span
      ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O))) :
    WittVector.constantCoeff x ∈ Ideal.span {ϖ} := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  rw [map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ϖ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.span_teichmuller_pair_eq_of_sub_mem (ϖ : O) (ξ : WittVector p O)
    (h : ξ - (p : WittVector p O) ∈ Ideal.span {WittVector.teichmuller p ϖ}) :
    Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p ϖ, (p : WittVector p O)} : Set (WittVector p O)) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have hl : ∀ y : WittVector p O, WittVector.teichmuller p ϖ ∈
      Ideal.span ({WittVector.teichmuller p ϖ, y} : Set (WittVector p O)) := fun y =>
    Ideal.subset_span (Set.mem_insert _ _)
  have hr : ∀ y : WittVector p O,
      y ∈ Ideal.span ({WittVector.teichmuller p ϖ, y} : Set (WittVector p O)) := fun y =>
    Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hl _, ?_⟩
    have : ξ = c * WittVector.teichmuller p ϖ + (p : WittVector p O) := by
      linear_combination -hc
    rw [SetLike.mem_coe, this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hl _)) (hr _)
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨hl _, ?_⟩
    have : (p : WittVector p O) = ξ - c * WittVector.teichmuller p ϖ := by
      linear_combination hc
    rw [SetLike.mem_coe, this]
    exact Ideal.sub_mem _ (hr _) (Ideal.mul_mem_left _ _ (hl _))

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.sub_mem_span_distinguished_of_coord_sub_mem (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {n : ℕ} {S : Type w} [CommRing S]
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (f g : S →+* WittVector p O)
    (ht : ∀ i, f (C.coord i) - g (C.coord i) ∈ Ideal.span {ξ})
    (a : O) (hva : V.v a < 1)
    (hs : ∀ s, f s - g s ∈
      Ideal.span ({WittVector.teichmuller p a, ξ} : Set (WittVector p O))) :
    ∀ s, f s - g s ∈ Ideal.span {ξ} := by
  classical
  obtain ⟨-, -, -, hle, hzero, -⟩ := hN ξ hξ
  let mk : WittVector p O →+* WittVector p O ⧸ Ideal.span {ξ} := Ideal.Quotient.mk _
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) (WittVector p O ⧸ Ideal.span {ξ}) :=
    (mk.comp (g.comp C.τ)).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have hτ : (mk.comp f).comp C.τ = (mk.comp g).comp C.τ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := eq_intCast (((mk.comp f).comp C.τ).comp MvPolynomial.C) r
      have h2 := eq_intCast (((mk.comp g).comp C.τ).comp MvPolynomial.C) r
      simp at h1 h2 ⊢
    · intro i
      simp only [RingHom.comp_apply]
      exact Ideal.Quotient.eq.2 (ht i)
  let g₁ : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ Ideal.span {ξ} :=
    { mk.comp f with commutes' := fun r => RingHom.congr_fun hτ r }
  let g₂ : S →ₐ[MvPolynomial (Fin n) ℤ] WittVector p O ⧸ Ideal.span {ξ} :=
    { mk.comp g with commutes' := fun r => rfl }
  let I : Ideal (WittVector p O ⧸ Ideal.span {ξ}) := Ideal.span {mk (WittVector.teichmuller p a)}
  have hmemI : ∀ (y : WittVector p O) (k : ℕ), mk y ∈ I ^ k ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y ≤ V.v a ^ k := by
    intro y k
    rw [Ideal.span_singleton_pow, ← map_pow, ← map_pow, ← map_pow, hle]
    constructor
    · intro hy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hy
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hc' : c * WittVector.teichmuller p (a ^ k) - y ∈ Ideal.span {ξ} := by
        rw [← Ideal.Quotient.eq]; rw [map_mul]; exact hc
      have : y = c * WittVector.teichmuller p (a ^ k)
          - (c * WittVector.teichmuller p (a ^ k) - y) := by ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.span_mono (Set.subset_insert _ _) hc')
    · intro hy
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hy
      refine Ideal.mem_span_singleton'.2 ⟨mk c, ?_⟩
      rw [← map_mul, ← hcd, map_add, map_mul mk d,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), mul_zero, add_zero]
  have hI : ⨅ k, I ^ k = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_iInf] at hy
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, ← hzero]
    by_contra hne
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hne) hva
    exact absurd hk (not_lt.2 ((hmemI y k).1 (hy k)))
  have hH : ∀ x, Ideal.Quotient.mk I (g₁ x) = Ideal.Quotient.mk I (g₂ x) := by
    intro x
    rw [Ideal.Quotient.eq]
    show mk (f x) - mk (g x) ∈ I
    rw [← map_sub, ← pow_one I, hmemI, pow_one, hle]
    exact hs x
  have heq := Algebra.FormallyUnramified.ext_of_iInf I hI hH
  intro s
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun heq s)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S]
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsUnitOfDistinguishedDvd V) (hTI : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLiftIsPointLift V n S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists V n S := by
  classical
  intro _hAC C j τ₀ σ hL hξ hσ
  set ξ := j (C.equation p) with hξdef
  obtain ⟨hT, hmul, -, hle, hzero, -, hcongr, -, -, hunit, -⟩ := hN ξ hξ
  obtain ⟨hw, hπ0, hπ1⟩ := hL
  have hvs : ∀ i ∈ C.xs, V.v (σ i) = V.v (τ₀ i) := by
    intro i hi
    obtain ⟨w, hwu, hjw⟩ := hw i hi
    have h1 := hcongr _ _ (hσ i)
    rw [hjw, hmul, hT, hT, hunit w hwu, mul_one] at h1
    exact h1.symm
  set ϖ : O := ∏ i, σ i ^ C.α i with hϖ
  set π₀ : O := ∏ i, τ₀ i ^ C.α i with hπ₀
  have hvv : V.v ϖ = V.v π₀ := by
    rw [hϖ, hπ₀, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · rw [map_pow, map_pow, hvs i hi]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    apply hπ0
    apply V.eq_zero
    rw [← hvv, h0, map_zero]
  have hϖ1 : V.v ϖ < 1 := hvv ▸ hπ1
  have hdiv : ϖ ∣ π₀ := V.dvd_of_le _ _ hvv.ge
  have hjx : WittVector.teichmuller p ϖ ∣ j (∏ i, C.coord i ^ C.α i) := by
    have h1 : WittVector.teichmuller p π₀ ∣ j (∏ i, C.coord i ^ C.α i) := by
      rw [map_prod, map_prod]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
      rw [map_pow, map_pow]
      by_cases hi : i ∈ C.xs
      · obtain ⟨w, -, hjw⟩ := hw i hi
        rw [hjw]; exact pow_dvd_pow_of_dvd (Dvd.intro _ rfl) _
      · rw [C.α_zero i hi, pow_zero, pow_zero]
    exact (map_dvd (WittVector.teichmuller p) hdiv).trans h1
  have hξp : ξ - (p : WittVector p O) ∈ Ideal.span {WittVector.teichmuller p ϖ} := by
    rw [hξdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, sub_sub_cancel_left]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 hjx))
  have hKeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.span_teichmuller_pair_eq_of_sub_mem ϖ ξ hξp
  have hmemK : ∀ x : WittVector p O, WittVector.constantCoeff x ∈ Ideal.span {ϖ} →
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) :=
    fun x hx => hKeq ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.mem_span_teichmuller_natCast_of_constantCoeff_mem ϖ x hx
  have hccK : ∀ x : WittVector p O,
      x ∈ Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) →
      WittVector.constantCoeff x ∈ Ideal.span {ϖ} := fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.constantCoeff_mem_span_of_mem_span_teichmuller_natCast ϖ x (hKeq ▸ hx)
  let _ : Algebra (MvPolynomial (Fin n) ℤ) S := C.τ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin n) ℤ) O :=
    (MvPolynomial.eval₂Hom (Int.castRingHom O) σ).toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S := C.etale
  have : IsAdicComplete (Ideal.span {ϖ}) O := V.complete ϖ hϖ0 hϖ1
  let mkϖ : O →+* O ⧸ Ideal.span {ϖ} := Ideal.Quotient.mk _
  have hcomp : (mkϖ.comp (WittVector.constantCoeff.comp j)).comp C.τ =
      mkϖ.comp (MvPolynomial.eval₂Hom (Int.castRingHom O) σ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := eq_intCast (((mkϖ.comp (WittVector.constantCoeff.comp j)).comp C.τ).comp
        MvPolynomial.C) r
      have h2 := eq_intCast ((mkϖ.comp (MvPolynomial.eval₂Hom (Int.castRingHom O) σ)).comp
        MvPolynomial.C) r
      simp at h1 h2 ⊢
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq]
      have := hccK _ (Ideal.span_mono (Set.subset_insert _ _) (hσ i))
      rwa [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller] at this
  let f : S →ₐ[MvPolynomial (Fin n) ℤ] O ⧸ Ideal.span {ϖ} :=
    { mkϖ.comp (WittVector.constantCoeff.comp j) with
      commutes' := fun r => RingHom.congr_fun hcomp r }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  let τ : S →+* O := g.toRingHom
  have hτt : ∀ i, τ (C.coord i) = σ i := by
    intro i
    have := g.commutes (MvPolynomial.X i)
    show g (C.τ (MvPolynomial.X i)) = σ i
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hτmod : ∀ s, WittVector.constantCoeff (j s) - τ s ∈ Ideal.span {ϖ} := by
    intro s
    have h := AlgHom.congr_fun hg s
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h
    exact Ideal.Quotient.eq.1 h.symm
  have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ = ϖ := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    exact Finset.prod_congr rfl fun i _ => by rw [hτt]
  have htilt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint; rw [hxal]; exact ⟨hϖ0, hϖ1⟩
  have hjs : ∀ s, j s - WittVector.teichmuller p (τ s) ∈
      Ideal.span ({WittVector.teichmuller p ϖ, ξ} : Set (WittVector p O)) := fun s =>
    hmemK _ (by rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]; exact hτmod s)
  refine ⟨τ, hτt, ⟨htilt, ?_, ?_⟩, ?_⟩
  · intro i _
    rw [hτt, (hzero _).2 (hσ i)]
    exact zero_le
  · intro s; rw [hxal]; exact hjs s
  · intro jτ hjτ
    obtain ⟨hcc, hjt⟩ := hjτ
    have hdiff : ∀ s, j s - jτ s ∈ Ideal.span {ξ} := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.sub_mem_span_distinguished_of_coord_sub_mem V hN hξ C j jτ (fun i => ?_) ϖ hϖ1 (fun s => ?_)
      · rw [hjt, hτt]; exact hσ i
      · refine hmemK _ ?_
        have h := RingHom.congr_fun hcc s
        simp only [RingHom.comp_apply] at h
        rw [map_sub, h]
        exact hτmod s
    refine ⟨?_, hdiff⟩
    have hin : jτ (C.equation p) ∈ Ideal.span {ξ} := by
      have h2 : jτ (C.equation p) = ξ - (j (C.equation p) - jτ (C.equation p)) := by rw [hξdef]; ring
      rw [h2]
      exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self ξ) (hdiff _)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hin
    have hd' := (hTI C τ jτ htilt ⟨hcc, hjt⟩).2
    have hcu := hU ξ (jτ (C.equation p)) c hξ hd' (by rw [← hc, mul_comm])
    rw [← hc, mul_comm]
    exact Ideal.span_singleton_mul_right_unit hcu ξ

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
