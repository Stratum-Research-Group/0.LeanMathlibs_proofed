import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PartialRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CoactionOnQuotientAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open MvPolynomial
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction (QuotientAway toQuotientAway)

universe u

variable {Λ : Type u} [CommRing Λ] {κ : Type u} [Field κ] {p : ℕ} [CharP κ p] {r N c m : ℕ}

noncomputable def residueToQuotientSpan {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (gA : A) (hk : RingHom.ker red ≤ (Ideal.span {gA}).comap (algebraMap Λ A)) : κ →+* A ⧸ Ideal.span {gA} :=
  (RingHom.liftOfSurjective red hred) ⟨(Ideal.Quotient.mk _).comp (algebraMap Λ A), fun c hc => by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]; exact hk hc⟩

theorem residueToQuotientSpan_apply {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (gA : A) (hk : RingHom.ker red ≤ (Ideal.span {gA}).comap (algebraMap Λ A)) (a : Λ) :
    residueToQuotientSpan red hred gA hk (red a) = Ideal.Quotient.mk _ (algebraMap Λ A a) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem exists_quotientAway_equiv_quotient_monomialX {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (t : Fin m → Λ) (hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)))
    {M : Type*} [AddCommMonoid M] (w : Fin r ⊕ Fin N → M)
    (ψ : PresentationRing Λ r N →ₐ[Λ] A) (hψ : Function.Surjective ψ) (α : Fin r → ℕ) (g₀ : PresentationRing Λ r N)
    (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N)
    (hg : ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0) (hh : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0)
    (hpres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation w ψ p α t g₀ h f δ₁) (δ₂ : MvPolynomial (Fin r ⊕ Fin N) κ) (k : ℕ)
    (hδ₂ : polynomialReduction red δ₁ ^ k - δ₂ ∈ Ideal.span (Set.range (fun k => polynomialReduction red (f k)) ∪ {polynomialReduction red (monomialX α)})) :
    ∃ e : QuotientAway (fun k => polynomialReduction red (f k)) (polynomialReduction red δ₁ * δ₂) ⧸
        Ideal.span {toQuotientAway (fun k => polynomialReduction red (f k)) (polynomialReduction red δ₁ * δ₂) (polynomialReduction red (monomialX α))} ≃+*
        A ⧸ Ideal.span {ψ (monomialX α)},
      ∀ y : PresentationRing Λ r N, e (Ideal.Quotient.mk _ (toQuotientAway (fun k => polynomialReduction red (f k)) (polynomialReduction red δ₁ * δ₂) (polynomialReduction red y))) =
        Ideal.Quotient.mk _ (ψ y) := by
  classical
  set gA := ψ (monomialX α) with hgA
  set fb : Fin c → MvPolynomial (Fin r ⊕ Fin N) κ := fun k => polynomialReduction red (f k) with hfb
  set d := polynomialReduction red δ₁ * δ₂ with hd
  set xa := polynomialReduction red (monomialX (N := N) α) with hxa
  obtain ⟨-, hδ1, hf, -, -⟩ := id hpres
  have hψδ : ψ δ₁ = 1 := by
    have := RingHom.mem_ker.1 hδ1; simpa [sub_eq_zero] using this
  have hk : RingHom.ker red ≤ (Ideal.span {gA}).comap (algebraMap Λ A) := by
    rw [hker, Ideal.span_le]
    rintro y (rfl | ⟨l, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have h0 := hg
      rw [map_sub, sub_eq_zero, map_mul, map_natCast] at h0
      rw [map_natCast, h0]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      have h0 := hh l
      rw [map_sub, sub_eq_zero, map_mul] at h0
      have h1 : ψ (MvPolynomial.C (t l)) = algebraMap Λ A (t l) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      rw [← h1, h0]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  set κA := residueToQuotientSpan red hred gA hk with hκA
  obtain ⟨θ, hθy⟩ : ∃ θ : MvPolynomial (Fin r ⊕ Fin N) κ →+* A ⧸ Ideal.span {gA},
      ∀ y, θ (polynomialReduction red y) = Ideal.Quotient.mk _ (ψ y) := by
    refine ⟨eval₂Hom κA (fun v => Ideal.Quotient.mk _ (ψ (MvPolynomial.X v))), fun y => ?_⟩
    have hθP : (eval₂Hom κA (fun v => Ideal.Quotient.mk (Ideal.span {gA}) (ψ (MvPolynomial.X v)))).comp (polynomialReduction red) =
        (Ideal.Quotient.mk (Ideal.span {gA})).comp (ψ : PresentationRing Λ r N →+* A) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, polynomialReduction, MvPolynomial.map_C, eval₂Hom_C, hκA, residueToQuotientSpan_apply]
        rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      · intro v
        simp [polynomialReduction]
    have := congrArg (fun g => g y) hθP; simpa using this
  have hθf : ∀ k, θ (fb k) = 0 := fun k => by
    rw [hfb, hθy, (hf k).2, map_zero]
  have hθxa : θ xa = 0 := by
    rw [hxa, hθy, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  have hθd1 : θ (polynomialReduction red δ₁) = 1 := by rw [hθy, hψδ, map_one]
  have hθd2 : θ δ₂ = 1 := by
    have hle : Ideal.span (Set.range fb ∪ {xa}) ≤ RingHom.ker θ := by
      rw [Ideal.span_le]
      rintro y (⟨k', rfl⟩ | hy)
      · exact hθf k'
      · rw [Set.mem_singleton_iff.1 hy]; exact hθxa
    have := RingHom.mem_ker.1 (hle hδ₂)
    rw [map_sub, map_pow, hθd1, one_pow, sub_eq_zero] at this
    exact this.symm
  have hfker : Ideal.span (Set.range fb) ≤ RingHom.ker θ := by
    rw [Ideal.span_le]; rintro y ⟨k', rfl⟩; exact hθf k'
  obtain ⟨θb, hθb⟩ : ∃ θb : (MvPolynomial (Fin r ⊕ Fin N) κ ⧸ Ideal.span (Set.range fb)) →+* A ⧸ Ideal.span {gA},
      ∀ y, θb (Ideal.Quotient.mk _ y) = θ y :=
    ⟨Ideal.Quotient.lift (Ideal.span (Set.range fb)) θ hfker, fun y => Ideal.Quotient.lift_mk _ _ _⟩
  have hθbd : IsUnit (θb (Ideal.Quotient.mk _ d)) := by
    rw [hθb, hd, map_mul, hθd1, hθd2, mul_one]; exact isUnit_one
  obtain ⟨Θ, hΘphi⟩ : ∃ Θ : QuotientAway fb d →+* A ⧸ Ideal.span {gA}, ∀ y, Θ (toQuotientAway fb d y) = θ y := by
    refine ⟨IsLocalization.Away.lift (Ideal.Quotient.mk _ d) hθbd, fun y => ?_⟩
    have e1 : toQuotientAway fb d y = algebraMap _ (QuotientAway fb d) (Ideal.Quotient.mk (Ideal.span (Set.range fb)) y) := rfl
    rw [e1, IsLocalization.Away.lift_eq, hθb]
  have hΘs : Function.Surjective Θ := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, rfl⟩ := hψ a
    exact ⟨toQuotientAway fb d (polynomialReduction red y), by rw [hΘphi, hθy]⟩
  have hPsurj : Function.Surjective (polynomialReduction (r := r) (N := N) red) := MvPolynomial.map_surjective red hred
  have hd1u : IsUnit (toQuotientAway fb d (polynomialReduction red δ₁)) := by
    have hdu : IsUnit (toQuotientAway fb d d) :=
      IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk (Ideal.span (Set.range fb)) d)
    have e : toQuotientAway fb d d = toQuotientAway fb d (polynomialReduction red δ₁) * toQuotientAway fb d δ₂ := map_mul (toQuotientAway fb d) (polynomialReduction red δ₁) δ₂
    rw [e] at hdu
    exact isUnit_of_mul_isUnit_left hdu
  have hkerΘ : RingHom.ker Θ = Ideal.span {toQuotientAway fb d xa} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk (Ideal.span (Set.range fb)) d)) z
      dsimp only at hz ⊢
      obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨y, rfl⟩ := hPsurj y0
      rw [RingHom.mem_ker, IsLocalization.mk'_eq_mul_mk'_one, map_mul] at hz
      have hunit : IsUnit (Θ (IsLocalization.mk' (QuotientAway fb d) (1 : MvPolynomial (Fin r ⊕ Fin N) κ ⧸ Ideal.span (Set.range fb)) s)) :=
        (IsUnit.of_mul_eq_one (algebraMap (MvPolynomial (Fin r ⊕ Fin N) κ ⧸ Ideal.span (Set.range fb)) (QuotientAway fb d)
          (s : MvPolynomial (Fin r ⊕ Fin N) κ ⧸ Ideal.span (Set.range fb))) (by rw [IsLocalization.mk'_spec, map_one])).map Θ
      have hz2 := (hunit.mul_left_eq_zero).1 hz
      have hz3 : ψ y ∈ Ideal.span {ψ (monomialX α)} := by
        have : Θ (toQuotientAway fb d (polynomialReduction red y)) = 0 := hz2
        rw [hΘphi, hθy, Ideal.Quotient.eq_zero_iff_mem] at this
        exact this
      have hq := (map_mem_span_monomialX_iff_reduction_mem red hred t hker w ψ hψ α g₀ h f δ₁ hg hh hpres y).1 hz3
      have hphi : toQuotientAway fb d (polynomialReduction red δ₁ * polynomialReduction red y) ∈ Ideal.span {toQuotientAway fb d xa} := by
        have hle : Ideal.span (Set.range fb) ⊔ Ideal.span {xa} ≤ (Ideal.span {toQuotientAway fb d xa}).comap (toQuotientAway fb d) := by
          refine sup_le ?_ ?_
          · rw [Ideal.span_le]; rintro y' ⟨k', rfl⟩
            rw [SetLike.mem_coe, Ideal.mem_comap]
            have : toQuotientAway fb d (fb k') = 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction.toQuotientAway_apply_relation fb d k'
            rw [this]; exact Ideal.zero_mem _
          · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
            exact Ideal.mem_span_singleton_self _
        exact hle hq
      obtain ⟨u, hu⟩ := hd1u
      have hy' : toQuotientAway fb d (polynomialReduction red y) = ↑u⁻¹ * toQuotientAway fb d (polynomialReduction red δ₁ * polynomialReduction red y) := by
        rw [map_mul (toQuotientAway fb d) (polynomialReduction red δ₁) (polynomialReduction red y), ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      have : IsLocalization.mk' (QuotientAway fb d) (Ideal.Quotient.mk (Ideal.span (Set.range fb)) (polynomialReduction red y)) s =
          toQuotientAway fb d (polynomialReduction red y) * IsLocalization.mk' (QuotientAway fb d) (1 : MvPolynomial (Fin r ⊕ Fin N) κ ⧸ Ideal.span (Set.range fb)) s := by
        rw [IsLocalization.mk'_eq_mul_mk'_one]; rfl
      rw [this, hy']
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hphi)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hΘphi]
      exact hθxa
  refine ⟨(Ideal.quotEquivOfEq hkerΘ.symm).trans (RingHom.quotientKerEquivOfSurjective hΘs), fun y => ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk, hΘphi, hθy]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
