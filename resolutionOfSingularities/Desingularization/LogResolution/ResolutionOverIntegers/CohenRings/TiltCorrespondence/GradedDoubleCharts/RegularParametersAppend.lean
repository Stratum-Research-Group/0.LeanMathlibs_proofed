import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PartialRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LocalQuotientMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.QuotientByPartRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemCompInjective
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX)

universe u

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem isPartOfRegularSystemOfParameters_sumElim_assoc {ι1 ι2 ι3 : Type*} [Fintype ι1] [Fintype ι2] [Fintype ι3] (a : ι1 → R) (b : ι2 → R)
    (c : ι3 → R) (h : IsPartOfRegularSystemOfParameters (Sum.elim (Sum.elim a b) c)) : IsPartOfRegularSystemOfParameters (Sum.elim a (Sum.elim b c)) := by
  have := isPartOfRegularSystemOfParameters_comp_equiv _ (Equiv.sumAssoc ι1 ι2 ι3).symm h
  convert this using 1
  funext i
  rcases i with i | i | i <;> rfl

theorem isPartOfRegularSystemOfParameters_sumElim_of_finAppend {n k : ℕ} {ι3 : Type*} [Fintype ι3] (a : Fin n → R) (b : Fin k → R) (c : ι3 → R)
    (h : IsPartOfRegularSystemOfParameters (Sum.elim (Fin.append a b) c)) : IsPartOfRegularSystemOfParameters (Sum.elim (Sum.elim a b) c) := by
  have := isPartOfRegularSystemOfParameters_comp_equiv _ (Equiv.sumCongr finSumFinEquiv (Equiv.refl ι3)) h
  convert this using 1
  funext i
  rcases i with (i | i) | i <;> simp

end

theorem prod_pow_eq_X_mul {S : Type*} [CommRing S] {r : ℕ} (X : Fin r → S) (α : Fin r → ℕ) (i0 : Fin r)
    (h : 1 ≤ α i0) : ∃ q, ∏ i, X i ^ α i = X i0 * q := by
  classical
  refine ⟨X i0 ^ (α i0 - 1) * ∏ i ∈ Finset.univ.erase i0, X i ^ α i, ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), ← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]

variable {Λ : Type u} [CommRing Λ] {κ : Type u} [Field κ] {p : ℕ} [CharP κ p] {r N c m : ℕ}

theorem isPartOfRegularSystemOfParameters_reduction_X_localization {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (t : Fin m → Λ) (hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)))
    {M : Type*} [AddCommMonoid M] (w : Fin r ⊕ Fin N → M)
    (ψ : PresentationRing Λ r N →ₐ[Λ] A) (hψ : Function.Surjective ψ) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i)
    (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N)
    (hg : ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0) (hh : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0)
    (hpres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation w ψ p α t g₀ h f δ₁)
    (hsnc : ∀ (Q : Ideal A) [Q.IsPrime] (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι →
      (∀ l, ψ (MvPolynomial.X (Sum.inl (ι l))) ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime Q) (ψ (MvPolynomial.X (Sum.inl (ι l))))))
    (𝔓 : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ)) [𝔓.IsPrime] (hf𝔓 : ∀ k, polynomialReduction red (f k) ∈ 𝔓)
    (hd : polynomialReduction red δ₁ ∉ 𝔓) (s : ℕ) (ι : Fin s → Fin r) (hι : Function.Injective ι) (hs : 0 < s)
    (hX : ∀ l, (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ) ∈ 𝔓) :
    IsPartOfRegularSystemOfParameters (Sum.elim (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))
      (fun l => algebraMap _ (Localization.AtPrime 𝔓)
        (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ))) := by
  classical
  obtain ⟨-, -, hf, hδker, hind⟩ := hpres
  set P : PresentationRing Λ r N →+* MvPolynomial (Fin r ⊕ Fin N) κ := MvPolynomial.map red with hP
  have hPsurj : Function.Surjective P := MvPolynomial.map_surjective red hred
  set 𝔔 : Ideal (PresentationRing Λ r N) := 𝔓.comap P with h𝔔
  haveI : 𝔔.IsPrime := Ideal.comap_isPrime _ _
  have hred_t : ∀ l, red (t l) = 0 := fun l => by
    rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨l, rfl⟩)
  have hXα : P (monomialX α) ∈ 𝔓 := by
    have e1 : P (monomialX α) = ∏ i, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin N) κ) ^ α i :=
      polynomialReduction_monomialX red α
    obtain ⟨q, hq⟩ := prod_pow_eq_X_mul (fun i => (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin N) κ)) α
      (ι ⟨0, hs⟩) (hα _)
    rw [e1, hq]
    exact Ideal.mul_mem_right _ _ (hX _)
  have hkerQ : RingHom.ker ψ.toRingHom ≤ 𝔔 := by
    intro x hx
    have h1 := hδker x hx
    have hle : Ideal.span (Set.range f ∪ {(p : PresentationRing Λ r N) - monomialX α * g₀} ∪
        Set.range (fun l => MvPolynomial.C (t l) - monomialX α * h l)) ≤ 𝔔 := by
      rw [Ideal.span_le]
      rintro y ((⟨k, rfl⟩ | rfl) | ⟨l, rfl⟩)
      · exact hf𝔓 k
      · change P _ ∈ 𝔓
        rw [map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, map_mul]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hXα)
      · change P _ ∈ 𝔓
        rw [map_sub, map_mul, hP, MvPolynomial.map_C, hred_t, map_zero, zero_sub, ← hP]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hXα)
    have h2 := hle h1
    rw [h𝔔, Ideal.mem_comap, map_mul] at h2
    exact (‹𝔓.IsPrime›.mem_or_mem h2).resolve_left hd
  set ψr : PresentationRing Λ r N →+* A := ψ.toRingHom with hψr
  have hψrs : Function.Surjective ψr := hψ
  set Q : Ideal A := 𝔔.map ψr with hQdef
  haveI hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective hψrs hkerQ
  have hQc : 𝔔 = Q.comap ψr := by
    have h0 := Ideal.comap_map_of_surjective ψr hψrs 𝔔
    rw [← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkerQ] at h0
    exact h0.symm
  let π := Localization.localRingHom 𝔔 Q ψr hQc
  set a : Fin (1 + m + c) → PresentationRing Λ r N := Fin.append (Fin.append ![(p : PresentationRing Λ r N) - monomialX α * g₀]
    (fun l => MvPolynomial.C (t l) - monomialX α * h l)) f with ha_def
  have ha : IsPartOfRegularSystemOfParameters (fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (a j)) :=
    (isPartOfRegularSystemOfParameters_iff_independentInCotangentSpace _).2 (hind 𝔔 inferInstance hkerQ)
  have hψa : ∀ j, ψ (a j) = 0 := by
    intro j
    refine Fin.addCases (fun j1 => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun j0 => ?_) (fun l => ?_) j1
      · rw [Fin.fin_one_eq_zero j0]; simpa [ha_def] using hg
      · simpa [ha_def] using hh l
    · simpa [ha_def] using (hf k).2
  set x : Fin s → Localization.AtPrime 𝔔 := fun l =>
    algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (MvPolynomial.X (Sum.inl (ι l))) with hx_def
  have hXQ : ∀ l, (MvPolynomial.X (Sum.inl (ι l)) : PresentationRing Λ r N) ∈ 𝔔 := fun l => by
    rw [h𝔔, Ideal.mem_comap, hP, MvPolynomial.map_X]; exact hX l
  have hxm : ∀ l, x l ∈ maximalIdeal (Localization.AtPrime 𝔔) := fun l =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔔) 𝔔 _).2 (hXQ l)
  have hxπ : IsPartOfRegularSystemOfParameters (fun l => π (x l)) := by
    have := hsnc Q s ι hι (fun l => Ideal.mem_map_of_mem _ (hXQ l))
    convert (isPartOfRegularSystemOfParameters_iff_isPartRegularSystemOfParameters _).2 this using 1
    funext l
    simp only [π, hx_def, Localization.localRingHom_to_map]
    rfl
  have step1 : IsPartOfRegularSystemOfParameters (Sum.elim (fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (a j)) x) :=
    isPartOfRegularSystemOfParameters_sum_elim_of_map π _ x ha (fun j => by
      have h0 : ψr (a j) = 0 := hψa j
      simp only [π, Localization.localRingHom_to_map, h0, map_zero]) hxm hxπ
  set a' : Fin (1 + m + c) → PresentationRing Λ r N := Fin.append (Fin.append ![(p : PresentationRing Λ r N)]
    (fun l => MvPolynomial.C (t l))) f with ha'_def
  have hXp : ∀ y : PresentationRing Λ r N, algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (monomialX α * y) ∈
      Ideal.span (Set.range x) := by
    intro y
    obtain ⟨q, hq⟩ := prod_pow_eq_X_mul (fun i => (MvPolynomial.X (Sum.inl i) : PresentationRing Λ r N)) α (ι ⟨0, hs⟩) (hα _)
    have : monomialX (N := N) α = ∏ i, (MvPolynomial.X (Sum.inl i) : PresentationRing Λ r N) ^ α i := rfl
    rw [this, hq, mul_assoc, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨⟨0, hs⟩, rfl⟩)
  have step2 : IsPartOfRegularSystemOfParameters (Sum.elim (fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (a' j)) x) := by
    refine isPartOfRegularSystemOfParameters_of_sub_mem_span _ _ x (fun j => ?_) step1
    refine Fin.addCases (fun j1 => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun j0 => ?_) (fun l => ?_) j1
      · rw [Fin.fin_one_eq_zero j0]
        simp only [ha'_def, ha_def, Fin.append_left, Matrix.cons_val_zero]
        rw [← map_sub, sub_sub_cancel]
        exact hXp g₀
      · simp only [ha'_def, ha_def, Fin.append_left, Fin.append_right]
        rw [← map_sub, sub_sub_cancel]
        exact hXp (h l)
    · simp only [ha'_def, ha_def, Fin.append_right, sub_self]
      exact Ideal.zero_mem _
  set bL : Fin (1 + m) → Localization.AtPrime 𝔔 := fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔)
    (Fin.append ![(p : PresentationRing Λ r N)] (fun l => MvPolynomial.C (t l)) j) with hbL
  set fL : Fin c → Localization.AtPrime 𝔔 := fun k => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (f k)
    with hfL
  have ha'L : (fun j => algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔) (a' j)) = Fin.append bL fL := by
    funext j
    refine Fin.addCases (fun j1 => ?_) (fun k => ?_) j <;> simp [ha'_def, hbL, hfL]
  rw [ha'L] at step2
  have step3 := isPartOfRegularSystemOfParameters_sumElim_assoc bL fL x (isPartOfRegularSystemOfParameters_sumElim_of_finAppend bL fL x step2)
  let ρ := Localization.localRingHom 𝔔 𝔓 P rfl
  have hρ : Function.Surjective ρ := by
    intro z
    obtain ⟨⟨a0, s0⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl z
    dsimp only
    obtain ⟨a1, rfl⟩ := hPsurj a0
    obtain ⟨s1, hs1⟩ := hPsurj s0.1
    have hs1' : s1 ∈ 𝔔.primeCompl := by
      show s1 ∉ 𝔔
      rw [h𝔔, Ideal.mem_comap, hs1]; exact s0.2
    refine ⟨IsLocalization.mk' (Localization.AtPrime 𝔔) a1 ⟨s1, hs1'⟩, ?_⟩
    simp only [ρ, Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext hs1
  have hkerρ : RingHom.ker ρ ≤ Ideal.span (Set.range bL) := by
    intro z hz
    obtain ⟨⟨a0, s0⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔔.primeCompl z
    dsimp only at hz ⊢
    rw [RingHom.mem_ker] at hz
    simp only [ρ, Localization.localRingHom_mk'] at hz
    rw [IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨u, hu⟩, hu0⟩ := hz
    obtain ⟨u1, rfl⟩ := hPsurj u
    have hu1 : u1 ∈ 𝔔.primeCompl := hu
    have hk : u1 * a0 ∈ RingHom.ker P := by rw [RingHom.mem_ker, map_mul]; exact hu0
    rw [hP, MvPolynomial.ker_map, hker, Ideal.map_span] at hk
    have hz' : IsLocalization.mk' (Localization.AtPrime 𝔔) a0 s0 =
        algebraMap _ (Localization.AtPrime 𝔔) (u1 * a0) *
          IsLocalization.mk' (Localization.AtPrime 𝔔) (1 : PresentationRing Λ r N) (⟨u1, hu1⟩ * s0) := by
      rw [← IsLocalization.mk'_eq_mul_mk'_one, mul_comm u1 a0, mul_comm (⟨u1, hu1⟩ : 𝔔.primeCompl) s0]
      exact (IsLocalization.mk'_cancel a0 s0 ⟨u1, hu1⟩).symm
    rw [hz']
    refine Ideal.mul_mem_right _ _ ?_
    have hm := Ideal.mem_map_of_mem (algebraMap (PresentationRing Λ r N) (Localization.AtPrime 𝔔)) hk
    rw [Ideal.map_span] at hm
    refine (Ideal.span_le.2 ?_) hm
    rintro y ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    rcases hv with rfl | ⟨l, rfl⟩
    · refine Ideal.subset_span ⟨Fin.castAdd m 0, ?_⟩
      simp [hbL]
    · refine Ideal.subset_span ⟨Fin.natAdd 1 l, ?_⟩
      simp [hbL]
  have step4 := isPartOfRegularSystemOfParameters_map_of_ker_le_span ρ hρ bL (Sum.elim fL x) hkerρ step3
  convert step4 using 1
  funext i
  rcases i with k | l
  · simp [ρ, hfL, Localization.localRingHom_to_map, hP]
  · simp [ρ, hx_def, Localization.localRingHom_to_map, hP]

theorem isRegularLocalRing_quotient_and_isPartRegularSystemOfParameters_X {A : Type u} [CommRing A] [Algebra Λ A] (red : Λ →+* κ) (hred : Function.Surjective red)
    (t : Fin m → Λ) (hker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t)))
    {M : Type*} [AddCommMonoid M] (w : Fin r ⊕ Fin N → M)
    (ψ : PresentationRing Λ r N →ₐ[Λ] A) (hψ : Function.Surjective ψ) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i)
    (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N) (δ₁ : PresentationRing Λ r N)
    (hg : ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0) (hh : ∀ l, ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0)
    (hpres : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsFreeConormalPresentation w ψ p α t g₀ h f δ₁)
    (hsnc : ∀ (Q : Ideal A) [Q.IsPrime] (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι →
      (∀ l, ψ (MvPolynomial.X (Sum.inl (ι l))) ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime Q) (ψ (MvPolynomial.X (Sum.inl (ι l))))))
    (𝔓 : Ideal (MvPolynomial (Fin r ⊕ Fin N) κ)) [𝔓.IsPrime] (hf𝔓 : ∀ k, polynomialReduction red (f k) ∈ 𝔓)
    (hd : polynomialReduction red δ₁ ∉ 𝔓) (s : ℕ) (ι : Fin s → Fin r) (hι : Function.Injective ι) (hs : 0 < s)
    (hX : ∀ l, (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ) ∈ 𝔓) :
    IsRegularLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
      (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))) ∧
    ∃ _ : IsLocalRing (Localization.AtPrime 𝔓 ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
      (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k)))),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => Ideal.Quotient.mk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.spanRange
        (fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k))))
        (algebraMap _ (Localization.AtPrime 𝔓)
          (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ))) := by
  set fB : Fin c → Localization.AtPrime 𝔓 := fun k => algebraMap _ (Localization.AtPrime 𝔓) (polynomialReduction red (f k))
    with hfB
  set xB : Fin s → Localization.AtPrime 𝔓 := fun l => algebraMap _ (Localization.AtPrime 𝔓)
    (MvPolynomial.X (Sum.inl (ι l)) : MvPolynomial (Fin r ⊕ Fin N) κ) with hxB
  have h0 := isPartOfRegularSystemOfParameters_reduction_X_localization red hred t hker w ψ hψ α hα g₀ h f δ₁ hg hh hpres hsnc 𝔓 hf𝔓 hd s ι hι hs hX
  have hF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (Fin.append fB xB) :=
    (isPartOfRegularSystemOfParameters_iff_isPartRegularSystemOfParameters _).1 ((isPartOfRegularSystemOfParameters_finAppend_iff _ _).2 h0)
  have hfpart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters fB := by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.partRegularSystemCompInjective _ (c + s) c (Fin.append fB xB) (Fin.castAdd s) (Fin.castAdd_injective c s) hF
    convert this using 1
    funext k; simp
  obtain ⟨hreg, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.regularQuotientOfPartRegularSystem _ c fB hfpart
  have := hreg
  refine ⟨hreg, inferInstance, ?_⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.partRegularSystemQuotientOfAppend _ c s fB xB hF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
