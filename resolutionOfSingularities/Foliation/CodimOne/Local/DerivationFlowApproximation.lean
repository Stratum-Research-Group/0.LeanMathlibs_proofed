import Foliation.CodimOne.Local.HenselianQuotientFieldLifts
import Foliation.CodimOne.Local.DerivationFlowTruncation
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

universe u

namespace Foliation.CodimOne.Local

noncomputable section

open PowerSeries Statement Local Curves.Local.Derivations IsLocalRing

theorem isHenselizationAtOrigin_exists_factorization {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {V : Type*} {y : V → R}
    (h : IsHenselizationAtOrigin κ R y) (B : Type u) [CommRing B] [HenselianLocalRing B] (s : κ →+* B)
    (b : V → B) (hb : ∀ v, b v ∈ maximalIdeal B) :
    ∃ f : R →+* B, f.comp (algebraMap κ R) = s ∧ ∀ v, f (y v) = b v := by
  obtain ⟨_, _, _, hUP⟩ := h
  let alg : Algebra κ B := s.toAlgebra
  obtain ⟨φ, hφ, -⟩ := @hUP B _ _ alg b hb
  exact ⟨φ.toRingHom, RingHom.ext (fun c => φ.commutes c), hφ⟩

theorem isHenselizationAtOrigin_factorization_unique {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {V : Type*} {y : V → R}
    (h : IsHenselizationAtOrigin κ R y) (B : Type u) [CommRing B] [HenselianLocalRing B] (f g : R →+* B)
    (hfg : f.comp (algebraMap κ R) = g.comp (algebraMap κ R)) (hy : ∀ v, f (y v) = g (y v))
    (hm : ∀ v, f (y v) ∈ maximalIdeal B) : f = g := by
  obtain ⟨_, _, _, hUP⟩ := h
  let alg : Algebra κ B := (f.comp (algebraMap κ R)).toAlgebra
  obtain ⟨φ, -, huniq⟩ := @hUP B _ _ alg (fun v => f (y v)) hm
  let φf : @AlgHom κ R B _ _ _ _ alg := @AlgHom.mk κ R B _ _ _ _ alg f (fun c => rfl)
  let φg : @AlgHom κ R B _ _ _ _ alg :=
    @AlgHom.mk κ R B _ _ _ _ alg g (fun c => (congrArg (fun q : κ →+* B => q c) hfg).symm)
  have e1 := huniq φf (fun v => rfl)
  have e2 := huniq φg (fun v => (hy v).symm)
  have e3 := e1.trans e2.symm
  ext z
  exact congrArg (fun φ : @AlgHom κ R B _ _ _ _ alg => φ z) e3

theorem mvPowerSeries_X_mem_maximalIdeal {σ κ : Type*} [Finite σ] [Field κ] [IsLocalRing (MvPowerSeries σ κ)] (v : σ) :
    (MvPowerSeries.X v : MvPowerSeries σ κ) ∈ maximalIdeal (MvPowerSeries σ κ) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro h
  have := h.map MvPowerSeries.constantCoeff
  simp at this

theorem truncatedFlowRetraction_approximation_on_completion (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : TruncatedFlowApproximationWithoutForm k Ω := by
  intro n D C hc V cmp Vh hL N
  obtain ⟨hS, hcmp, hext⟩ := hL
  have hch := hS.isChart
  obtain ⟨hHR, hym, hspan, -⟩ := id hch.isHenselizationAtOrigin
  haveI := hch.κfin
  have hu1m : C.freeParam ⟨0, hc⟩ ∈ maximalIdeal C.R := hym (firstFreeParamIndex C hc)
  have hI : Ideal.span {C.freeParam ⟨0, hc⟩} ≤ maximalIdeal C.R := (Ideal.span_singleton_le_iff_mem _).2 hu1m
  haveI hHRH : HenselianLocalRing (SliceRing C hc) := henselianLocalRing_quotient _ hI
  let mkH : C.R →+* SliceRing C hc := Ideal.Quotient.mk (Ideal.span {C.freeParam ⟨0, hc⟩})
  let π : C.κ →ₐ[k] SliceRing C hc :=
    (Ideal.Quotient.mkₐ k (Ideal.span {C.freeParam ⟨0, hc⟩})).comp (IsScalarTower.toAlgHom k C.κ C.R)
  let τ : Fin C.d → C.R := fun j => truncatedFlowRetraction C hc V N (algebraMap C.κ C.R (C.transcendenceBasis j))
  have hmkphi : ∀ f, mkH (truncatedFlowRetraction C hc V N f) = mkH f := fun f =>
    Ideal.Quotient.eq.2 (truncatedFlowRetraction_sub_mem C hc V N f)
  have hτ : ∀ j, mkH (τ j) = π (C.transcendenceBasis j) := fun j => hmkphi _
  obtain ⟨σ, hσt, hσπ⟩ := exists_algHom_of_finite_extension_to_henselian_quotient C.transcendenceBasis hch.transcendenceBasis_algebraicIndependent _ hI π τ hτ
  have hσmk : ∀ c, mkH (σ c) = mkH (algebraMap C.κ C.R c) := fun c => hσπ c
  have hu1y : C.params (firstFreeParamIndex C hc) = C.freeParam ⟨0, hc⟩ := rfl
  have hmku1 : mkH (C.freeParam ⟨0, hc⟩) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

  let b : ParamIndex C → C.R := fun v => if v = firstFreeParamIndex C hc then 0 else truncatedFlowRetraction C hc V N (C.params v)
  have hb : ∀ v, b v ∈ maximalIdeal C.R := by
    intro v
    by_cases hv : v = firstFreeParamIndex C hc
    · simp [b, hv]
    · simp only [b, if_neg hv]
      have := (maximalIdeal C.R).add_mem (hI (truncatedFlowRetraction_sub_mem C hc V N (C.params v))) (hym v)
      simpa using this
  obtain ⟨ψ0, hψ0c, hψ0y⟩ := isHenselizationAtOrigin_exists_factorization hch.isHenselizationAtOrigin C.R (σ : C.κ →+* C.R) b hb
  have hψ0a : ∀ c, ψ0 (algebraMap C.κ C.R c) = σ c := fun c => congrArg (fun q : C.κ →+* C.R => q c) hψ0c
  have hψ0u : ψ0 (C.freeParam ⟨0, hc⟩) = 0 := by
    rw [← hu1y, hψ0y]; simp [b]
  let ψ0k : C.R →ₐ[k] C.R :=
    { ψ0 with
      commutes' := fun a => by
        show ψ0 (algebraMap k C.R a) = algebraMap k C.R a
        conv_lhs => rw [IsScalarTower.algebraMap_apply k C.κ C.R]
        rw [hψ0a, σ.commutes] }
  have hker : ∀ a ∈ Ideal.span {C.freeParam ⟨0, hc⟩}, ψ0k a = 0 := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    show ψ0 (r * C.freeParam ⟨0, hc⟩) = 0
    rw [map_mul, hψ0u, mul_zero]
  let ψN : SliceRing C hc →ₐ[k] C.R := Ideal.Quotient.liftₐ _ ψ0k hker
  have hψN : ∀ z, ψN (mkH z) = ψ0 z := fun z => rfl

  have hmkψ0 : ∀ z, mkH (ψ0 z) = mkH z := by
    have := isHenselizationAtOrigin_factorization_unique hch.isHenselizationAtOrigin (SliceRing C hc) (mkH.comp ψ0) mkH ?_ ?_ ?_
    · intro z; exact congrArg (fun q : C.R →+* SliceRing C hc => q z) this
    · ext c
      simp only [RingHom.comp_apply]
      rw [hψ0a, hσmk]
    · intro v
      simp only [RingHom.comp_apply]
      rw [hψ0y]
      by_cases hv : v = firstFreeParamIndex C hc
      · subst hv; simp only [b, if_pos rfl, map_zero]; rw [hu1y, hmku1]
      · simp only [b, if_neg hv]; exact hmkphi _
    · intro v
      simp only [RingHom.comp_apply]
      rw [hψ0y]
      exact (quotient_mem_maximalIdeal_iff hI _).2 (hb v)

  have hchar : ∀ ψN' : SliceRing C hc →ₐ[k] C.R, (∀ h, mkH (ψN' h) = h) →
      (∀ j, ψN' (mkH (algebraMap C.κ C.R (C.transcendenceBasis j))) = truncatedFlowRetraction C hc V N (algebraMap C.κ C.R (C.transcendenceBasis j))) →
      (∀ v, v ≠ firstFreeParamIndex C hc → ψN' (mkH (C.params v)) = truncatedFlowRetraction C hc V N (C.params v)) →
      ∀ z, ψN' (mkH z) = ψ0 z := by
    intro ψN' h1 h2 h3
    have hsig : ((ψN'.comp (Ideal.Quotient.mkₐ k (Ideal.span {C.freeParam ⟨0, hc⟩}))).comp
        (IsScalarTower.toAlgHom k C.κ C.R)) = σ := by
      apply algHom_of_finite_extension_unique C.transcendenceBasis
      · intro j
        show ψN' (mkH (algebraMap C.κ C.R (C.transcendenceBasis j))) = σ (C.transcendenceBasis j)
        rw [h2 j, hσt j]
      · intro c
        show ψN' (mkH (algebraMap C.κ C.R c)) - σ c ∈ maximalIdeal C.R
        apply hI
        rw [← Ideal.Quotient.eq]
        exact (h1 _).trans (hσmk c).symm
    have key := isHenselizationAtOrigin_factorization_unique hch.isHenselizationAtOrigin C.R ψ0 ((ψN' : SliceRing C hc →+* C.R).comp mkH) ?_ ?_ ?_
    · intro z; exact congrArg (fun q : C.R →+* C.R => q z) key.symm
    · ext c
      simp only [RingHom.comp_apply]
      rw [hψ0a]
      exact (congrArg (fun q : C.κ →ₐ[k] C.R => q c) hsig).symm
    · intro v
      show ψ0 (C.params v) = ψN' (mkH (C.params v))
      rw [hψ0y]
      by_cases hv : v = firstFreeParamIndex C hc
      · subst hv; simp only [b, if_pos rfl]; rw [hu1y, hmku1, map_zero]
      · simp only [b, if_neg hv]; exact (h3 v hv).symm
    · intro v; rw [hψ0y]; exact hb v
  refine ⟨⟨ψN, ⟨fun j => ?_, fun v hv => ?_, fun h => ?_⟩, fun ψN' hψN' => ?_⟩, ?_⟩
  · show ψ0 (algebraMap C.κ C.R (C.transcendenceBasis j)) = _
    rw [hψ0a, hσt]
  · show ψ0 (C.params v) = _
    rw [hψ0y]; simp [b, hv]
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective h
    exact hmkψ0 z
  · obtain ⟨h2', h3', h1'⟩ := hψN'
    apply AlgHom.ext; intro h
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective h
    exact hchar ψN' h1' h2' h3' z
  · intro ψN' hmk' htt' hy' ψ hψ h
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective h
    rw [show ψN' (Ideal.Quotient.mk _ z) = ψ0 z from hchar ψN' hmk' htt' hy' z]
    haveI hRh : HenselianLocalRing (ChartCompletion C) := mvPowerSeries_henselian (ParamIndex C) C.κ
    let J : Ideal (ChartCompletion C) := Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ^ (N + 1)
    have hXm : (MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C) ∈ maximalIdeal (ChartCompletion C) := mvPowerSeries_X_mem_maximalIdeal _
    have hJ : J ≤ maximalIdeal (ChartCompletion C) :=
      le_trans (Ideal.pow_le_self (Nat.succ_ne_zero N)) ((Ideal.span_singleton_le_iff_mem _).2 hXm)
    haveI hQ : HenselianLocalRing (ChartCompletion C ⧸ J) := henselianLocalRing_quotient J hJ
    let mkQ : ChartCompletion C →+* ChartCompletion C ⧸ J := Ideal.Quotient.mk J
    have hcmpm : ∀ z ∈ maximalIdeal C.R, cmp z ∈ maximalIdeal (ChartCompletion C) := by
      intro z hz
      rw [← hspan] at hz
      induction hz using Submodule.span_induction with
      | mem x hx => obtain ⟨v, rfl⟩ := hx; rw [hcmp v]; exact mvPowerSeries_X_mem_maximalIdeal v
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
    have hcu : cmp (C.freeParam ⟨0, hc⟩) = MvPowerSeries.X (firstFreeParamIndex C hc) := hcmp _
    have hXI : ∀ z ∈ Ideal.span {C.freeParam ⟨0, hc⟩},
        cmp z ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} := by
      intro z hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      rw [map_mul, hcu]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hXIpow : ∀ z ∈ Ideal.span {C.freeParam ⟨0, hc⟩} ^ (N + 1), cmp z ∈ J := by
      intro z hz
      rw [Ideal.span_singleton_pow] at hz
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      rw [map_mul, map_pow, hcu]
      show _ ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} ^ (N + 1)
      rw [Ideal.span_singleton_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hmaxQ : ∀ x ∈ Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)},
        mkQ x ∈ maximalIdeal (ChartCompletion C ⧸ J) := by
      intro x hx
      exact (quotient_mem_maximalIdeal_iff hJ x).2 ((Ideal.span_singleton_le_iff_mem _).2 hXm hx)
    have hPsiAlg : ∀ a : k, ψ (mkH (algebraMap k C.R a)) = algebraMap k (ChartCompletion C) a := by
      intro a; rw [hψ, completionMap_algebraMap_scalar, flowRetraction_algebraMap]
    let σ₁ : C.κ →ₐ[k] ChartCompletion C ⧸ J := (Ideal.Quotient.mkₐ k J).comp ((cmp.restrictScalars k).comp σ)
    let σ₂ : C.κ →ₐ[k] ChartCompletion C ⧸ J :=
      { (mkQ.comp (ψ.comp mkH)).comp (algebraMap C.κ C.R) with
        commutes' := fun a => by
          show mkQ (ψ (mkH (algebraMap C.κ C.R (algebraMap k C.κ a)))) = algebraMap k (ChartCompletion C ⧸ J) a
          rw [← IsScalarTower.algebraMap_apply, hPsiAlg]; rfl }
    have hσ12 : σ₁ = σ₂ := by
      apply algHom_of_finite_extension_unique C.transcendenceBasis
      · intro j
        show mkQ (cmp (σ (C.transcendenceBasis j))) = mkQ (ψ (mkH (algebraMap C.κ C.R (C.transcendenceBasis j))))
        rw [hσt j, hψ]
        apply Ideal.Quotient.eq.2
        show cmp (truncatedFlowRetraction C hc V N _) - _ ∈ J
        rw [completionMap_truncatedFlowRetraction C hc V cmp Vh hcmp hext]
        have := flowRetraction_sub_truncFlow_mem Vh (firstFreeParamIndex C hc) N (cmp (algebraMap C.κ C.R (C.transcendenceBasis j)))
        rw [← neg_sub]; exact J.neg_mem this
      · intro c
        show mkQ (cmp (σ c)) - mkQ (ψ (mkH (algebraMap C.κ C.R c))) ∈ maximalIdeal _
        rw [hψ, ← map_sub]
        apply hmaxQ
        have e1 : cmp (σ c) - cmp (algebraMap C.κ C.R c) ∈
            Ideal.span {(MvPowerSeries.X (firstFreeParamIndex C hc) : ChartCompletion C)} := by
          rw [← map_sub]; apply hXI; rw [← Ideal.Quotient.eq]; exact hσmk c
        have e2 := flowRetraction_sub_self_mem Vh (firstFreeParamIndex C hc) (cmp (algebraMap C.κ C.R c))
        have := Ideal.sub_mem _ e1 e2
        rwa [sub_sub_sub_cancel_right] at this
    have key := isHenselizationAtOrigin_factorization_unique hch.isHenselizationAtOrigin (ChartCompletion C ⧸ J) (mkQ.comp ((cmp : C.R →+* ChartCompletion C).comp ψ0))
      (mkQ.comp (ψ.comp mkH)) ?_ ?_ ?_
    · have := congrArg (fun q : C.R →+* ChartCompletion C ⧸ J => q z) key
      exact Ideal.Quotient.eq.1 this
    · ext c
      show mkQ (cmp (ψ0 (algebraMap C.κ C.R c))) = mkQ (ψ (mkH (algebraMap C.κ C.R c)))
      rw [hψ0a]
      exact congrArg (fun q : C.κ →ₐ[k] ChartCompletion C ⧸ J => q c) hσ12
    · intro v
      show mkQ (cmp (ψ0 (C.params v))) = mkQ (ψ (mkH (C.params v)))
      rw [hψ0y, hψ]
      apply Ideal.Quotient.eq.2
      by_cases hv : v = firstFreeParamIndex C hc
      · subst hv
        simp only [b, if_pos rfl, map_zero, zero_sub]
        apply J.neg_mem
        have e1 := flowRetraction_sub_truncFlow_mem Vh (firstFreeParamIndex C hc) N (cmp (C.params (firstFreeParamIndex C hc)))
        have e2 : truncFlow Vh (firstFreeParamIndex C hc) N (cmp (C.params (firstFreeParamIndex C hc))) ∈ J := by
          rw [hu1y, ← completionMap_truncatedFlowRetraction C hc V cmp Vh hcmp hext]
          exact hXIpow _ (truncatedFlowRetraction_firstParameter_mem C hc V hS.derivation_firstFreeParam_eq_one N)
        have := J.add_mem e1 e2
        rwa [sub_add_cancel] at this
      · simp only [b, if_neg hv]
        rw [completionMap_truncatedFlowRetraction C hc V cmp Vh hcmp hext]
        have := flowRetraction_sub_truncFlow_mem Vh (firstFreeParamIndex C hc) N (cmp (C.params v))
        rw [← neg_sub]; exact J.neg_mem this
    · intro v
      show mkQ (cmp (ψ0 (C.params v))) ∈ _
      exact (quotient_mem_maximalIdeal_iff hJ _).2 (hcmpm _ (by rw [hψ0y]; exact hb v))

end

end Foliation.CodimOne.Local
