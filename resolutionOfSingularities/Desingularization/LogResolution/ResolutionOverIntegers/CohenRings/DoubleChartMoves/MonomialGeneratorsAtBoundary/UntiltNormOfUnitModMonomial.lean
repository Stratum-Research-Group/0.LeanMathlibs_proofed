import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.WittVectorResidue
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u w w'

namespace WittVectorResidue

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

theorem wittVectorResidue_monomial {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jP : S →+* WittVector p O} {τ : Fin n → O}
    (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) : wittVectorResidue Vp (jP C.monomial) = 0 := by
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul Vp C 1 jP τ hjP
  have e : C.monomial = ∏ l, C.coord l ^ (1 * C.α l) := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial; simp only [one_mul]
  rw [e, hW, map_mul, wittVectorResidue_teichmuller_eq_zero Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists.v_prod_pow_exponent_pow_lt_one Vp C jP τ hjP 1 le_rfl), zero_mul]

theorem wittVectorResidue_definingEquation {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jP : S →+* WittVector p O} {τ : Fin n → O}
    (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) : wittVectorResidue Vp (jP (C.definingEquation p)) = 0 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation
  rw [map_sub, map_sub, map_mul, map_mul, wittVectorResidue_monomial Vp hjP, map_natCast, wittVectorResidue_p, zero_mul, sub_zero]

noncomputable def residueOfIsLift {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jP : S →+* WittVector p O} {τ : Fin n → O}
    (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) : S ⧸ Ideal.span {C.definingEquation p} →+* O ⧸ valuationLtOneIdeal Vp :=
  Ideal.Quotient.lift _ ((wittVectorResidue Vp).comp jP) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, map_mul, map_mul, wittVectorResidue_definingEquation Vp hjP, mul_zero])

theorem quotientWittVectorResidue_mk {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {jP : S →+* WittVector p O} {τ : Fin n → O}
    (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) (s : S) : residueOfIsLift Vp hjP (Ideal.Quotient.mk _ s) = wittVectorResidue Vp (jP s) := rfl

theorem wittVectorResidue_eq_of_sub_mem_span {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB} {B : BaseLogLift p CB l C} {N : ℕ}
    {S₁ : Type w} [CommRing S₁] (G : NaturalPolydiscChart p B N S₁) {jP : S →+* WittVector p O} {τ : Fin n → O}
    (hjP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jP τ) (J : S₁ →+* WittVector p O) (hJ1 : J.comp G.ι₁ = jP) (β : Fin nB → O)
    (hJb : ∀ b, J (G.bv b) = WittVector.teichmuller p (β b)) (hβ : ∀ b, Vp.v (β b) < 1) (f : S₁) (y : S)
    (hy : G.e (G.φ (Ideal.Quotient.mk (Ideal.span {G.FFn}) f)) - Ideal.Quotient.mk _ y ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (p : S), Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial}) :
    wittVectorResidue Vp (J f) = wittVectorResidue Vp (jP y) := by
  have hJι : ∀ s, J (G.ι₁ s) = jP s := fun s => RingHom.congr_fun hJ1 s
  have hxα := wittVectorResidue_monomial Vp hjP
  set E : S₁ →+* S ⧸ Ideal.span {C.definingEquation p} := G.e.comp (G.φ.comp (Ideal.Quotient.mk (Ideal.span {G.FFn}))) with hEdef
  have hk1 : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤ RingHom.ker ((wittVectorResidue Vp).comp J) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_natCast, wittVectorResidue_p]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hJι, hxα]
  have hk2 : Ideal.span {(p : S₁), G.ι₁ C.monomial} ≤ RingHom.ker ((residueOfIsLift Vp hjP).comp E) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ← map_natCast (wittVectorResidue Vp) p, wittVectorResidue_p]
    · rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hEdef, RingHom.comp_apply, RingHom.comp_apply,
        G.he_s, quotientWittVectorResidue_mk, hxα]
  have hk3 : Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (p : S), Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} ≤
      RingHom.ker (residueOfIsLift Vp hjP) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, quotientWittVectorResidue_mk, map_natCast, wittVectorResidue_p]
    · rw [SetLike.mem_coe, RingHom.mem_ker, quotientWittVectorResidue_mk, hxα]
  have hJY : ((wittVectorResidue Vp).comp J).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
      ((wittVectorResidue Vp).comp jP).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hJι, MvPolynomial.constantCoeff_C]
    · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, hJb, MvPolynomial.constantCoeff_X,
        map_zero, wittVectorResidue_teichmuller_eq_zero Vp (hβ i)]
  have hEY : ((residueOfIsLift Vp hjP).comp E).comp (MvPolynomial.eval₂Hom G.ι₁ G.bv) =
      ((wittVectorResidue Vp).comp jP).comp MvPolynomial.constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) (fun i => ?_)
    · simp only [hEdef, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, G.he_s, quotientWittVectorResidue_mk,
        MvPolynomial.constantCoeff_C]
    · simp only [hEdef, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, G.he_b,
        MvPolynomial.constantCoeff_X, map_zero]
  obtain ⟨Y, hY⟩ := G.c3 1 f
  rw [pow_one] at hY
  have h1 : wittVectorResidue Vp (J f) = wittVectorResidue Vp (jP (MvPolynomial.constantCoeff Y)) := by
    have := hk1 hY
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    rw [← RingHom.comp_apply (wittVectorResidue Vp) J, this]
    exact RingHom.congr_fun hJY Y
  have h2 : residueOfIsLift Vp hjP (E f) = wittVectorResidue Vp (jP (MvPolynomial.constantCoeff Y)) := by
    have := hk2 hY
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
    rw [← RingHom.comp_apply (residueOfIsLift Vp hjP) E, this]
    exact RingHom.congr_fun hEY Y
  have h3 := hk3 hy
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, quotientWittVectorResidue_mk] at h3
  rw [h1, ← h2, ← h3, hEdef]
  rfl

end
end WittVectorResidue

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

theorem untiltNorm_eq_one_of_isUnit_mod_monomial (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {j : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K') (V : PointSpace Λ K')
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : NormEqOneOfZeroSectionUnit p F₀ N X' V Vp := by
  intro R D P jP τ J β hcen hlift hJ1 hJb hβ hdist f hf
  obtain ⟨a', hU, y', he⟩ := hf
  obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {D.c.C.definingEquation p}) (D.c.fch.ι a')
  have hy : D.G.e (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) f)) - Ideal.Quotient.mk _ s' ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) (p : D.c.S),
        Ideal.Quotient.mk (Ideal.span {D.c.C.definingEquation p}) D.c.C.monomial} := by
    rw [hs', he, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  have hres := WittVectorResidue.wittVectorResidue_eq_of_sub_mem_span Vp D.G hlift.2.1 J hJ1 β hJb hβ f s' hy
  have hPv : P.seminorm ((a' : D.c.A) : K') = 1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSeminorm.seminorm_eq_one_of_isUnitIn hcen hU
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.seminorm_eq_untiltNorm_of_isChartLift hlift a' s' hs'] at hPv
  have hne : WittVectorResidue.wittVectorResidue Vp (jP s') ≠ 0 :=
    (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall.isDist_of_isLiftOf hlift) _).1 (by exact_mod_cast hPv)
  exact (WittVectorResidue.untiltNorm_eq_one_iff_wittVectorResidue_ne_zero Vp hdist _).2 (hres ▸ hne)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators
