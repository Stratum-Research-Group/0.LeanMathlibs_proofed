import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.WeightedHomogeneousApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedTiltOfChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX IsSncAtPrime)

universe u

def ExistsHomogeneousSingularLocusIdeal (κ : Type u) [Field κ] : Prop :=
  ∀ (σ : Type) [Finite σ] (n c : ℕ) (w : σ → (Fin n → ℤ)) (fb : Fin c → MvPolynomial σ κ) (d1 : MvPolynomial σ κ),
    (∀ k, ∃ e, IsWeightedHomogeneous w (fb k) e) → IsWeightedHomogeneous w d1 0 →
    ∃ J : Ideal (MvPolynomial σ κ), (∀ y ∈ J, ∀ e, weightedHomogeneousComponent w e y ∈ J) ∧
      ∀ (𝔓 : Ideal (MvPolynomial σ κ)) [𝔓.IsPrime], (∀ k, fb k ∈ 𝔓) → d1 ∉ 𝔓 →
        (J ≤ 𝔓 ↔ ¬ IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
          (fun k => algebraMap _ (Localization.AtPrime 𝔓) (fb k))))

variable {p : ℕ} [Fact p.Prime]

def ExistsGradedTiltOfComponentData (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (n r N c : ℕ) (G : TorusGrading Λ K₃ n)
    (AA : Subalgebra Λ K₃) (α : Fin r → ℕ) (X : Fin r → AA) (w : Fin r ⊕ Fin N → (Fin n → ℤ))
    (ψ : PresentationRing Λ r N →ₐ[Λ] AA) (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N)
    (δ₁ : PresentationRing Λ r N) (δ₂ : MvPolynomial (Fin r ⊕ Fin N) κ) (k : ℕ),
    (∀ i, 1 ≤ α i) → Function.Surjective ψ → (∀ i, ψ (MvPolynomial.X (Sum.inl i)) = X i) →
    (∀ v, ((ψ (MvPolynomial.X v) : AA) : K₃) ∈ G.pc (w v)) →
    MvPolynomial.IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i))) →
    ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0 →
    (∀ l, MvPolynomial.IsWeightedHomogeneous w (h l) (-(∑ i, α i • w (Sum.inl i))) ∧
      ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0) →
    IsFreeConormalPresentation w ψ p α t g₀ h f δ₁ →
    (∀ I : Finset (Fin r), I.Nonempty →
      ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => X i) '' (I : Set (Fin r)))), ∀ _ : P.IsPrime,
        IsRegularLocalRing (Localization.AtPrime P)) →
    IsSncAlong AA X →
    (∀ e : AA, (∃ k : ℕ, (e ^ 2 - e) ^ k ∈ Ideal.span {∏ i, X i ^ α i}) →
        (∃ k : ℕ, e ^ k ∈ Ideal.span {∏ i, X i ^ α i}) ∨ (∃ k : ℕ, (1 - e) ^ k ∈ Ideal.span {∏ i, X i ^ α i})) →
    ¬ IsUnit (∏ i, X i ^ α i) →
    (∀ Q : Ideal AA, Q.IsPrime → ∃ (s t : AA) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧
        ((s : AA) : K₃) ∈ G.pc e ∧ ((t : AA) : K₃) ∈ G.pc (e - ∑ i, α i • w (Sum.inl i))) →
    (∀ x : PresentationRing Λ r N, ψ x ∈ Ideal.span {ψ (monomialX α)} ↔
      polynomialReduction red δ₁ * polynomialReduction red x ∈ Ideal.span (Set.range (fun k => polynomialReduction red (f k))) ⊔
        Ideal.span {polynomialReduction red (monomialX α)}) →
    IsWeightedHomogeneous w δ₂ 0 →
    polynomialReduction red δ₁ ^ k - δ₂ ∈ Ideal.span (Set.range (fun k => polynomialReduction red (f k)) ∪ {polynomialReduction red (monomialX α)}) →
    (∀ (𝔓 : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ)) [𝔓.IsPrime], (∀ k, polynomialReduction red (f k) ∈ 𝔓) →
      polynomialReduction red δ₁ ∉ 𝔓 → δ₂ ∉ 𝔓 →
      IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
        (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k))))) →
    (∀ (𝔓 : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ)) [𝔓.IsPrime], (∀ k, polynomialReduction red (f k) ∈ 𝔓) →
      polynomialReduction red δ₁ ∉ 𝔓 → ∀ (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι → 0 < s →
      (∀ l, (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ) ∈ 𝔓) →
      IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
        (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))) ∧
      ∃ _ : IsLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
        (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))),
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
          (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k))))
          (algebraMap _ (Localization.AtPrime 𝔓)
            (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ)))) →
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra κ D) (𝒟 : (Fin n → ℤ) → Submodule κ D)
      (_ : GradedAlgebra 𝒟) (x : Fin r → D)
      (eD : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* D ⧸ Ideal.span {∏ i, x i ^ α i}),
      Algebra.FiniteType κ D ∧ (∀ i, x i ∈ 𝒟 (w (Sum.inl i))) ∧ (∏ i, x i ^ α i) ≠ 0 ∧
      ¬ IsUnit (∏ i, x i ^ α i) ∧ (∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q (∏ i, x i ^ α i)) ∧
      (∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧
        t ∈ 𝒟 (e - ∑ i, α i • w (Sum.inl i))) ∧
      (∀ i, eD (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (x i)) ∧
      (∀ c : Λ, eD (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ D (red c))) ∧
      (∀ (l : Fin n → ℤ) (a : AA), (a : K₃) ∈ G.pc l → ∃ d ∈ 𝒟 l, eD (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ d) ∧
      (∀ (l : Fin n → ℤ), ∀ d ∈ 𝒟 l, ∃ a : AA, (a : K₃) ∈ G.pc l ∧ eD (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ d)

theorem existsGradedTiltOfChartRing_of_existsHomogeneousSingularLocusIdeal (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hSig : ExistsHomogeneousSingularLocusIdeal κ) (hComp : ExistsGradedTiltOfComponentData Λ hB) : ExistsGradedTiltOfChartRing Λ hB := by
  intro K₃ _ _ _ n r N c G AA α X w ψ g₀ h f δ₁ hα hψ hψX hψw hg₀ hg₀ψ hh hpres hreg hsnc hconn hnu hS2
  classical
  have hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)) := by
    rw [hB.red_ker, hB.maxl]
  have hsnc' : ∀ (Q : Ideal AA) [Q.IsPrime] (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι →
      (∀ l, ψ (MvPolynomial.X (Sum.inl (ι l))) ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => algebraMap AA (Localization.AtPrime Q) (ψ (MvPolynomial.X (Sum.inl (ι l))))) := by
    intro Q _ s ι hι hQ
    simp only [hψX] at hQ ⊢
    exact (hsnc Q).2 s ι hι hQ
  have hhl : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0 := fun l => (hh l).2
  obtain ⟨hδ0, -, hf, -, -⟩ := id hpres
  obtain ⟨J, hJh, hJ⟩ := hSig (Fin r ⊕ Fin N) n c w (fun k => polynomialReduction red (f k)) (polynomialReduction red δ₁)
    (fun k => by obtain ⟨e', he⟩ := (hf k).1; exact ⟨e', isWeightedHomogeneous_map red he⟩) (isWeightedHomogeneous_map red hδ0)
  obtain ⟨δ₂, k, hδ₂J, hδ₂h, hδ₂⟩ := exists_isWeightedHomogeneous_zero_pow_sub_mem_span_of_isFreeConormalPresentation red hB.red_surj t hker w ψ hψ α hα g₀ h f δ₁ hg₀ψ hhl hpres hsnc' J
    (fun 𝔓 _ hf𝔓 hd hJP => (hJ 𝔓 hf𝔓 hd).1 hJP) hJh
  refine hComp K₃ n r N c G AA α X w ψ g₀ h f δ₁ δ₂ k hα hψ hψX hψw hg₀ hg₀ψ hh hpres hreg hsnc hconn hnu hS2
    (map_mem_span_monomialX_iff_reduction_mem red hB.red_surj t hker w ψ hψ α g₀ h f δ₁ hg₀ψ hhl hpres) hδ₂h hδ₂ ?_ ?_
  · intro 𝔓 _ hf𝔓 hd hd2
    by_contra hn
    exact hd2 ((hJ 𝔓 hf𝔓 hd).2 hn hδ₂J)
  · intro 𝔓 _ hf𝔓 hd s ι hι hs hX
    exact isRegularLocalRing_quotient_and_isPartRegularSystemOfParameters_X red hB.red_surj t hker w ψ hψ α hα g₀ h f δ₁ hg₀ψ hhl hpres hsnc' 𝔓 hf𝔓 hd s ι hι hs hX

theorem existsGradedTiltOfChart_of_existsHomogeneousSingularLocusIdeal (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hSig : ExistsHomogeneousSingularLocusIdeal κ) (hComp : ExistsGradedTiltOfComponentData Λ hB) (hS : SncAlongOfBoundarySnc Λ)
    (hF : ∀ (kb : Type u) [Field kb], Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsFrameOfGradedSncDomain kb) : ExistsGradedTiltOfChart Λ hB :=
  existsGradedTiltOfChart_of_existsGradedTiltOfChartRing Λ hB (existsGradedTiltOfChartRing_of_existsHomogeneousSingularLocusIdeal Λ hB hSig hComp) hS hF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
