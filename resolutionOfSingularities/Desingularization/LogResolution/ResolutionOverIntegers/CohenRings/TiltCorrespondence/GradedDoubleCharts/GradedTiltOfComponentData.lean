import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedSncDomainOfQuotientAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX IsSncAtPrime LocalizedQuotientRing toLocalizedQuotient IdempotentComponentModP idempotentComponentMk)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction (QuotientAway toQuotientAway)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded

universe u

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem existsGradedTiltOfComponentData (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsGradedTiltOfComponentData Λ hB := by
  intro K₃ _ _ _ n r N c G AA α X w ψ g₀ h f δ₁ δ₂ k hα hψ hψX hψw hg₀ hg₀ψ hh hpres hreg hsnc hconn hnu hS2 hq
    hδ₂h hδ₂ hregC hbd
  classical
  have hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)) := by rw [hB.red_ker, hB.maxl]
  have hhl : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0 := fun l => (hh l).2
  obtain ⟨hδ0, -, hfpres, -, -⟩ := id hpres
  obtain ⟨eQ, heQ⟩ := exists_quotientAway_equiv_quotient_monomialX red hB.red_surj t hker w ψ hψ α g₀ h f δ₁ hg₀ψ hhl hpres δ₂ k hδ₂
  have hXA : ψ (monomialX α) = ∏ i, X i ^ α i := by simp only [monomialX, map_prod, map_pow, hψX]
  have hf0 : ∀ i, ∃ e', MvPolynomial.IsWeightedHomogeneous w (polynomialReduction red (f i)) e' := fun i => by
    obtain ⟨e', he⟩ := (hfpres i).1; exact ⟨e', isWeightedHomogeneous_map red he⟩
  have hdd0 : MvPolynomial.IsWeightedHomogeneous w (polynomialReduction red δ₁ * δ₂) 0 := by
    simpa using (isWeightedHomogeneous_map red hδ0).mul hδ₂h
  have hxah : MvPolynomial.IsWeightedHomogeneous w (polynomialReduction (N := N) red (monomialX α)) (∑ i, α i • w (Sum.inl i)) := by
    rw [polynomialReduction_monomialX]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ =>
      (MvPolynomial.isWeightedHomogeneous_X κ w (Sum.inl i)).pow (α i)
  have hconn' : ∀ e' : AA, (∃ k' : ℕ, (e' ^ 2 - e') ^ k' ∈ Ideal.span {ψ (monomialX α)}) →
      (∃ k' : ℕ, e' ^ k' ∈ Ideal.span {ψ (monomialX α)}) ∨ (∃ k' : ℕ, (1 - e') ^ k' ∈ Ideal.span {ψ (monomialX α)}) := by
    rw [hXA]; exact hconn
  have hnu' : ¬ IsUnit (ψ (monomialX α)) := by rw [hXA]; exact hnu
  obtain ⟨D, _, _, _, 𝒟, _, θ, F1, hft, hθmem, hθC, hne, hnuD, hsncD, hF1⟩ :=
    exists_gradedDomain_isSncAtPrime_of_quotientAway_equiv p (CharP.cast_eq_zero κ p) w (fun k' => polynomialReduction red (f k')) (polynomialReduction red δ₁ * δ₂)
      (polynomialReduction (N := N) red (monomialX α)) (ψ (monomialX α)) eQ hf0 hdd0 α (polynomialReduction_monomialX red α) hconn' hnu'
      (fun 𝔓 _ hfP hdP => hregC 𝔓 hfP (fun h3 => hdP (Ideal.mul_mem_right _ _ h3))
        (fun h3 => hdP (Ideal.mul_mem_left _ _ h3)))
      (fun 𝔓 _ hfP hdP s' ι hι hs hX => (hbd 𝔓 hfP (fun h3 => hdP (Ideal.mul_mem_right _ _ h3)) s' ι hι hs hX).2)
  obtain ⟨x, hxdef⟩ : ∃ x : Fin r → D, x = fun i => θ (MvPolynomial.X (Sum.inl i)) := ⟨_, rfl⟩
  have hxprod : ∏ i, x i ^ α i = θ (polynomialReduction (N := N) red (monomialX α)) := by
    rw [polynomialReduction_monomialX, map_prod, hxdef]; simp only [map_pow]
  have hI1 : Ideal.span {∏ i, X i ^ α i} = Ideal.span {ψ (monomialX α)} := by rw [hXA]
  have hI2 : Ideal.span {θ (polynomialReduction (N := N) red (monomialX α))} = Ideal.span {∏ i, x i ^ α i} := by rw [hxprod]
  obtain ⟨eD, heD⟩ : ∃ eD : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* D ⧸ Ideal.span {∏ i, x i ^ α i},
      ∀ y : PresentationRing Λ r N, eD (Ideal.Quotient.mk _ (ψ y)) = Ideal.Quotient.mk _ (θ (polynomialReduction red y)) := by
    refine ⟨(Ideal.quotEquivOfEq hI1).trans (eQ.symm.trans (F1.trans (Ideal.quotEquivOfEq hI2))), fun y => ?_⟩
    have h1 : eQ.symm (Ideal.Quotient.mk _ (ψ y)) = Ideal.Quotient.mk _
        (toQuotientAway (fun k' => polynomialReduction red (f k')) (polynomialReduction red δ₁ * δ₂) (polynomialReduction red y)) := by
      rw [RingEquiv.symm_apply_eq, heQ]
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, h1, hF1,
      Ideal.quotEquivOfEq_mk]
  have hdeg : ∏ i, x i ^ α i ∈ 𝒟 (∑ i, α i • w (Sum.inl i)) := by rw [hxprod]; exact hθmem _ _ hxah
  refine ⟨D, inferInstance, inferInstance, inferInstance, 𝒟, inferInstance, x, eD, hft,
    fun i => by rw [hxdef]; exact hθmem _ _ (MvPolynomial.isWeightedHomogeneous_X κ w _), ?_, ?_,
    fun Q _ => by rw [hxprod]; exact hsncD Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxprod]; exact hne
  · rw [hxprod]; exact hnuD
  · intro Q hQ
    by_cases hxQ : ∏ i, x i ^ α i ∈ Q
    · haveI : Q.IsPrime := hQ
      let θ' : PresentationRing Λ r N →+* D := θ.comp (polynomialReduction red)
      have hker' : RingHom.ker (ψ : PresentationRing Λ r N →+* AA) ≤ Q.comap θ' := fun x0 hx0 => by
        have h0 : eD (Ideal.Quotient.mk _ (ψ x0)) = 0 := by
          rw [show ψ x0 = 0 from (RingHom.mem_ker).1 hx0, map_zero, map_zero]
        rw [heD, Ideal.Quotient.eq_zero_iff_mem] at h0
        exact (Ideal.span_singleton_le_iff_mem _).2 hxQ h0
      have hQA : ((Q.comap θ').map (ψ : PresentationRing Λ r N →+* AA)).IsPrime :=
        Ideal.map_isPrime_of_surjective hψ hker'
      have hnot : ∀ x0, ψ x0 ∉ (Q.comap θ').map (ψ : PresentationRing Λ r N →+* AA) → θ' x0 ∉ Q :=
        fun x0 hxA hxQ' => hxA (Ideal.mem_map_of_mem _ (show x0 ∈ Q.comap θ' from hxQ'))
      obtain ⟨sA, tA, e', hsA, htA, hsK, htK⟩ := hS2 _ hQA
      obtain ⟨xs, hxs, rfl⟩ := exists_isWeightedHomogeneous_of_mem_piece G AA w ψ hψ hψw sA e' hsK
      obtain ⟨xt, hxt, rfl⟩ := exists_isWeightedHomogeneous_of_mem_piece G AA w ψ hψ hψw tA _ htK
      exact ⟨θ' xs, θ' xt, e', hnot xs hsA, hnot xt htA, hθmem _ _ (isWeightedHomogeneous_map red hxs),
        hθmem _ _ (isWeightedHomogeneous_map red hxt)⟩
    · refine ⟨_, 1, _, hxQ, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, hdeg, ?_⟩
      rw [sub_self]; exact SetLike.GradedOne.one_mem
  · intro i
    rw [← hψX i, heD, hxdef]
    simp only [polynomialReduction, MvPolynomial.map_X]
  · intro c'
    have h1 : algebraMap Λ AA c' = ψ (MvPolynomial.C c') := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [h1, heD]
    simp only [polynomialReduction, MvPolynomial.map_C, hθC]
  · intro l a ha
    obtain ⟨xs, hxs, rfl⟩ := exists_isWeightedHomogeneous_of_mem_piece G AA w ψ hψ hψw a l ha
    exact ⟨_, hθmem _ _ (isWeightedHomogeneous_map red hxs), heD xs⟩
  · intro l d hd
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (eD.symm (Ideal.Quotient.mk _ d))
    obtain ⟨y, rfl⟩ := hψ z
    have h1 : eD (Ideal.Quotient.mk _ (ψ y)) = Ideal.Quotient.mk _ d := by rw [hz, RingEquiv.apply_symm_apply]
    rw [heD] at h1
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h1.symm)
    let χ : PresentationRing Λ r N →+* K₃ := (AA.val : AA →ₐ[Λ] K₃).toRingHom.comp (ψ : PresentationRing Λ r N →+* AA)
    have hχ : ∀ z', χ z' = ((ψ z' : AA) : K₃) := fun _ => rfl
    have hCχ : ∀ a, χ (MvPolynomial.C a) ∈ G.pc 0 := fun a => by
      rw [hχ, MvPolynomial.algHom_C, Subalgebra.coe_algebraMap, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ G.one
    have hXχ : ∀ v, χ (MvPolynomial.X v) ∈ G.pc (w v) := fun v => by rw [hχ]; exact hψw v
    refine ⟨ψ (MvPolynomial.weightedHomogeneousComponent w l y),
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleGradedChartConstruction.map_mem_piece_of_isWeightedHomogeneous G w χ hCχ hXχ
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous l y), ?_⟩
    rw [heD, map_weightedHomogeneousComponent]
    apply Ideal.Quotient.eq.2
    set deg : Fin n → ℤ := ∑ i, α i • w (Sum.inl i) with hdegdef
    have hdc := decompose_map_eq_weightedHomogeneousComponent 𝒟 w (θ : PresentationRing κ r N →+* D).toAddMonoidHom (fun e' y' hy' => hθmem e' y' hy')
      (polynomialReduction red y) l
    have hmul := DirectSum.coe_decompose_mul_add_of_left_mem (𝒜 := 𝒟) (i := deg) (j := l - deg) (b := u) hdeg
    have hl : deg + (l - deg) = l := by abel
    rw [hl] at hmul
    have hd' : d = θ (polynomialReduction red y) + (∏ i, x i ^ α i) * u := by rw [mul_comm, hu]; ring
    have hdl : d = (DirectSum.decompose 𝒟 d l : D) := (DirectSum.decompose_of_mem_same 𝒟 hd).symm
    have hsplit : (DirectSum.decompose 𝒟 d l : D) =
        θ (MvPolynomial.weightedHomogeneousComponent w l (polynomialReduction red y)) +
          (∏ i, x i ^ α i) * (DirectSum.decompose 𝒟 u (l - deg) : D) := by
      conv_lhs => rw [hd']
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hmul]
      congr 1
    have : θ (MvPolynomial.weightedHomogeneousComponent w l (polynomialReduction red y)) - d =
        (∏ i, x i ^ α i) * (-(DirectSum.decompose 𝒟 u (l - deg) : D)) := by
      rw [hdl, hsplit]; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
