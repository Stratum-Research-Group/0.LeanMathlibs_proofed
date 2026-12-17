import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.RegularParametersAppend
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing MvPolynomial
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX)

universe u

attribute [local instance] MvPolynomial.weightedGradedAlgebra

section

theorem isWeightedHomogeneous_map {σ M R S : Type*} [AddCommMonoid M] [CommSemiring R] [CommSemiring S] (f : R →+* S) {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (h : IsWeightedHomogeneous w φ m) : IsWeightedHomogeneous w (map f φ) m :=
  fun d hd => h (by intro h0; apply hd; rw [coeff_map, h0, map_zero])

variable {κ : Type u} [Field κ] {σ : Type*} {M : Type*} [AddCommMonoid M] [DecidableEq M] (w : σ → M)

theorem weightedHomogeneousComponent_mem_span_of_isWeightedHomogeneous (s : Set (MvPolynomial σ κ)) (hs : ∀ g ∈ s, ∃ e, IsWeightedHomogeneous w g e)
    {y : MvPolynomial σ κ} (hy : y ∈ Ideal.span s) (e : M) : weightedHomogeneousComponent w e y ∈ Ideal.span s := by
  have hH := Ideal.homogeneous_span (weightedHomogeneousSubmodule κ w) s (fun g hg => by
    obtain ⟨d, hd⟩ := hs g hg
    exact ⟨d, (mem_weightedHomogeneousSubmodule κ w d g).2 hd⟩)
  have h1 := hH e hy
  have e1 : ((DirectSum.decompose (weightedHomogeneousSubmodule κ w) y e : MvPolynomial σ κ)) =
      weightedHomogeneousComponent w e y := MvPolynomial.weightedDecomposition.decompose'_apply κ w y e
  rwa [e1] at h1

theorem exists_isWeightedHomogeneous_zero_pow_sub_mem_span {c : ℕ} (fb : Fin c → MvPolynomial σ κ) (d1 xa : MvPolynomial σ κ) (dx : M)
    (J : Ideal (MvPolynomial σ κ)) (hJh : ∀ y ∈ J, ∀ e, weightedHomogeneousComponent w e y ∈ J)
    (hfh : ∀ k, ∃ e, IsWeightedHomogeneous w (fb k) e) (hd1 : IsWeightedHomogeneous w d1 0)
    (hxa : IsWeightedHomogeneous w xa dx)
    (hreg : ∀ 𝔓 : Ideal (MvPolynomial σ κ), 𝔓.IsPrime → (∀ k, fb k ∈ 𝔓) → d1 ∉ 𝔓 → xa ∈ 𝔓 → ¬ J ≤ 𝔓) :
    ∃ (δ₂ : MvPolynomial σ κ) (k : ℕ), δ₂ ∈ J ∧ IsWeightedHomogeneous w δ₂ 0 ∧
      d1 ^ k - δ₂ ∈ Ideal.span (Set.range fb ∪ {xa}) := by
  classical
  set I0 : Ideal (MvPolynomial σ κ) := Ideal.span (Set.range fb ∪ {xa}) with hI0
  have hrad : d1 ∈ (J ⊔ I0).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro 𝔓 ⟨hle, hP⟩
    by_contra hd
    refine hreg 𝔓 hP (fun k => hle (Ideal.mem_sup_right (Ideal.subset_span (Or.inl ⟨k, rfl⟩)))) hd
      (hle (Ideal.mem_sup_right (Ideal.subset_span (Or.inr rfl)))) (le_trans le_sup_left hle)
  obtain ⟨k, hk⟩ := hrad
  obtain ⟨j, hj, z, hz, hjz⟩ := Submodule.mem_sup.1 hk
  have hhom0 : ∀ g ∈ Set.range fb ∪ {xa}, ∃ e, IsWeightedHomogeneous w g e := by
    rintro g (⟨k', rfl⟩ | hg)
    · exact hfh k'
    · rw [Set.mem_singleton_iff.1 hg]; exact ⟨dx, hxa⟩
  have hdk : IsWeightedHomogeneous w (d1 ^ k) 0 := by simpa using hd1.pow k
  have hc : weightedHomogeneousComponent w 0 (d1 ^ k) = d1 ^ k :=
    hdk.weightedHomogeneousComponent_same
  refine ⟨weightedHomogeneousComponent w 0 j, k, hJh j hj 0, weightedHomogeneousComponent_isWeightedHomogeneous 0 j, ?_⟩
  have : d1 ^ k - weightedHomogeneousComponent w 0 j = weightedHomogeneousComponent w 0 z := by
    rw [← hc, ← hjz, map_add]; ring
  rw [this]
  exact weightedHomogeneousComponent_mem_span_of_isWeightedHomogeneous w _ hhom0 hz 0

end

variable {Λ : Type u} [CommRing Λ] {κ : Type u} [Field κ] {p : ℕ} [CharP κ p] {r N c m : ℕ}

theorem exists_isWeightedHomogeneous_zero_pow_sub_mem_span_of_isFreeConormalPresentation {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (t : Fin m → Λ) (hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)))
    {M : Type} [AddCommMonoid M] [DecidableEq M] (w : Fin r ⊕ Fin N → M)
    (ψ : PresentationRing Λ r N →ₐ[Λ] A) (hψ : Function.Surjective ψ) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i)
    (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N)
    (hg : ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0) (hh : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0)
    (hpres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation w ψ p α t g₀ h f δ₁)
    (hsnc : ∀ (Q : Ideal A) [Q.IsPrime] (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι →
      (∀ l, ψ (MvPolynomial.X (Sum.inl (ι l))) ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime Q) (ψ (MvPolynomial.X (Sum.inl (ι l))))))
    (J : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ))
    (hJ : ∀ (𝔓 : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ)) [𝔓.IsPrime], (∀ k, polynomialReduction red (f k) ∈ 𝔓) →
      polynomialReduction red δ₁ ∉ 𝔓 → J ≤ 𝔓 →
      ¬ IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
        (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))))
    (hJh : ∀ y ∈ J, ∀ e, weightedHomogeneousComponent w e y ∈ J) :
    ∃ (δ₂ : MvPolynomial (Fin r ⊕ Fin N) κ) (k : ℕ), δ₂ ∈ J ∧ IsWeightedHomogeneous w δ₂ 0 ∧
      polynomialReduction red δ₁ ^ k - δ₂ ∈ Ideal.span (Set.range (fun k => polynomialReduction red (f k)) ∪ {polynomialReduction red (monomialX α)}) := by
  classical
  obtain ⟨hδ0, -, hf, -, -⟩ := id hpres
  refine exists_isWeightedHomogeneous_zero_pow_sub_mem_span w (fun k => polynomialReduction red (f k)) (polynomialReduction red δ₁) (polynomialReduction red (monomialX α)) (∑ i, α i • w (Sum.inl i)) J hJh
    (fun k => ?_) ?_ ?_ ?_
  · obtain ⟨e, he⟩ := (hf k).1
    exact ⟨e, isWeightedHomogeneous_map red he⟩
  · exact isWeightedHomogeneous_map red hδ0
  · rw [polynomialReduction_monomialX]
    have : IsWeightedHomogeneous w (∏ i, (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin N) κ) ^ α i)
        (∑ i, α i • w (Sum.inl i)) :=
      IsWeightedHomogeneous.prod _ _ _ fun i _ => (isWeightedHomogeneous_X κ w (Sum.inl i)).pow (α i)
    exact this
  · intro 𝔓 hP hf𝔓 hd hxa hJP
    rw [polynomialReduction_monomialX] at hxa
    haveI := hP
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1 hxa
    have hXi : (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin N) κ) ∈ 𝔓 := hP.mem_of_pow_mem _ hi
    obtain ⟨hreg, -⟩ := isRegularLocalRing_quotient_and_isPartRegularSystemOfParameters_X red hred t hker w ψ hψ α hα g₀ h f δ₁ hg hh hpres
      hsnc 𝔓 hf𝔓 hd 1 (fun _ => i) (fun a b _ => Subsingleton.elim a b) Nat.one_pos (fun _ => hXi)
    exact hJ 𝔓 hf𝔓 hd hJP hreg

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
