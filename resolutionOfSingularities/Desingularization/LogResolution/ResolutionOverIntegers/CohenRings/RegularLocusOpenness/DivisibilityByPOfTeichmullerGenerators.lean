import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.TeichmullerGeneratingSet
open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
variable {A : Type*} [CommRing A] [CharP A p] [Algebra A R]
variable {e : ℕ} {m : Fin e → A} {M : Set A}

theorem exists_eq_mul_p_of_mem_succ_of_frobenius (hG : IsTeichmullerGeneratingSet p R m M) (hR : IsRelativelyPerfect p A R) (n : ℕ)
    (hF : ∀ y ∈ frobeniusTeichmullerSubring p (algebraMapGenerators R m) n, y.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p (algebraMapGenerators R m) n, frobenius y = z * p) :
    ∀ x ∈ frobeniusTeichmullerSubring p (algebraMapGenerators R m) (n + 1), x.coeff 0 = 0 → ∃ z ∈ frobeniusTeichmullerSubring p (algebraMapGenerators R m) n, x = z * p := by
  classical
  have hC := constantCoeffSurjectiveOnSubrings_of_isTeichmullerGeneratingSet hG hR
  obtain ⟨ρ, hρ, hbij⟩ := hR
  set s := algebraMapGenerators R m with hs
  let I : Ideal (frobeniusTeichmullerSubring p s n) := Ideal.span {(p : frobeniusTeichmullerSubring p s n)}
  have hpI : ((p : ℕ) : frobeniusTeichmullerSubring p s n) ∈ I := Ideal.subset_span rfl
  have hI1 : I ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    intro h1
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 : ((z * (p : frobeniusTeichmullerSubring p s n) : frobeniusTeichmullerSubring p s n) : WittVector p R) = (z : WittVector p R) * p := by
      push_cast; rfl
    have h3 := congrArg (fun y : frobeniusTeichmullerSubring p s n => WittVector.constantCoeff (y : WittVector p R)) hz
    beta_reduce at h3
    rw [h2, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, OneMemClass.coe_one, map_one] at h3
    haveI : Nontrivial R := CharP.nontrivial_of_char_ne_one (v := p) hp.out.one_lt.ne'
    exact zero_ne_one h3
  haveI : Nontrivial (frobeniusTeichmullerSubring p s n ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI1
  have hpD : ((p : ℕ) : frobeniusTeichmullerSubring p s n ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]; exact hpI
  haveI : CharP (frobeniusTeichmullerSubring p s n ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpD
  let frB : frobeniusTeichmullerSubring p s n →+* frobeniusTeichmullerSubring p s n :=
    ((frobenius : WittVector p R →+* WittVector p R).comp (frobeniusTeichmullerSubring p s n).subtype).codRestrict _
      (fun x => frobeniusTeichmullerSubring_succ_le s n (frobenius_mem_frobeniusTeichmullerSubring_succ s x.2))
  have hfrB : ∀ y : frobeniusTeichmullerSubring p s n, (frB y : WittVector p R) = frobenius (y : WittVector p R) :=
    fun _ => rfl
  let cc : frobeniusTeichmullerSubring p s n →+* R := WittVector.constantCoeff.comp (frobeniusTeichmullerSubring p s n).subtype
  have hccv : ∀ y : frobeniusTeichmullerSubring p s n, cc y = (y : WittVector p R).coeff 0 := fun y => by
    simp [cc, WittVector.constantCoeff_apply]
  have hcc : Function.Surjective cc := fun c => by
    obtain ⟨b, hb, hb0⟩ := hC n c
    exact ⟨⟨b, hb⟩, by rw [hccv]; exact hb0⟩
  have hker : RingHom.ker cc ≤ RingHom.ker ((Ideal.Quotient.mk I).comp frB) := by
    intro y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hccv] at hy
    obtain ⟨z, hz, hFz⟩ := hF y.1 y.2 hy
    have : frB y = ⟨z, hz⟩ * (p : frobeniusTeichmullerSubring p s n) := Subtype.ext (by rw [hfrB, hFz]; push_cast; rfl)
    rw [RingHom.comp_apply, this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ hpI
  let μ0 : R →+* frobeniusTeichmullerSubring p s n ⧸ I := cc.liftOfSurjective hcc ⟨_, hker⟩
  have hμ0 : ∀ y : frobeniusTeichmullerSubring p s n, μ0 (cc y) = Ideal.Quotient.mk I (frB y) := fun y =>
    cc.liftOfSurjective_comp_apply hcc ⟨_, hker⟩ y
  obtain ⟨ι, hι⟩ := hG.iota n
  have hP1 : ∀ a : A, μ0 (algebraMap A R a) = frobenius (frobeniusTeichmullerSubring p s n ⧸ I) p (ι a) := by
    have h := RingHom.eqOn_set_closure (f := μ0.comp (algebraMap A R))
      (g := (frobenius (frobeniusTeichmullerSubring p s n ⧸ I) p).comp ι) (s := M) (fun a ha => by
        simp only [RingHom.comp_apply]
        have e1 : algebraMap A R a = cc ⟨teichmuller p (algebraMap A R a), hG.teich n a ha⟩ := by
          rw [hccv, teichmuller_coeff_zero]
        rw [e1, hμ0, hι a ha, frobenius_def, ← map_pow]
        congr 1
        apply Subtype.ext
        rw [hfrB, frobenius_teichmuller_eq_teichmuller_pow]
        push_cast
        rw [map_pow])
    intro a
    exact h (by rw [hG.gen]; trivial)
  letI : Algebra A (frobeniusTeichmullerSubring p s n ⧸ I) := ι.toAlgebra
  let φ₁ : R →ₐ[A] FrobeniusTwist p (frobeniusTeichmullerSubring p s n ⧸ I) :=
    { toRingHom := (μ0 : R →+* frobeniusTeichmullerSubring p s n ⧸ I)
      commutes' := fun a => by
        change μ0 (algebraMap A R a) = frobenius (frobeniusTeichmullerSubring p s n ⧸ I) p (ι a)
        exact hP1 a }
  let φ₂ : FrobeniusTwist p A →ₐ[A] FrobeniusTwist p (frobeniusTeichmullerSubring p s n ⧸ I) :=
    { toRingHom := (ι : A →+* frobeniusTeichmullerSubring p s n ⧸ I)
      commutes' := fun a => by
        change ι (frobenius A p a) = frobenius (frobeniusTeichmullerSubring p s n ⧸ I) p (ι a)
        rw [frobenius_def, frobenius_def, map_pow] }
  let Ψ : R ⊗[A] FrobeniusTwist p A →+* frobeniusTeichmullerSubring p s n ⧸ I :=
    ((Algebra.TensorProduct.lift φ₁ φ₂ (fun _ _ => Commute.all _ _)).toRingHom :
      R ⊗[A] FrobeniusTwist p A →+* FrobeniusTwist p (frobeniusTeichmullerSubring p s n ⧸ I))
  have hΨ : ∀ (b : R) (a : A), Ψ (b ⊗ₜ[A] (show FrobeniusTwist p A from a)) = μ0 b * ι a :=
    fun b a => Algebra.TensorProduct.lift_tmul φ₁ φ₂ _ b a
  let eρ := RingEquiv.ofBijective ρ hbij
  have he : ∀ (b : R) (a : A),
      eρ.symm (b ^ p * algebraMap A R a) = b ⊗ₜ[A] (show FrobeniusTwist p A from a) := by
    intro b a
    rw [RingEquiv.symm_apply_eq]
    exact (hρ b a).symm
  let G : frobeniusTeichmullerSubring p s n →+* frobeniusTeichmullerSubring p s n ⧸ I := Ψ.comp (eρ.symm.toRingHom.comp cc)
  let K : Subring (frobeniusTeichmullerSubring p s n) := RingHom.eqLocus G (Ideal.Quotient.mk I)
  have hle : frobeniusTeichmullerSubring p s (n + 1) ≤ K.map (frobeniusTeichmullerSubring p s n).subtype := by
    refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨b, hb, rfl⟩
      refine ⟨frB ⟨b, hb⟩, ?_, rfl⟩
      change G (frB ⟨b, hb⟩) = Ideal.Quotient.mk I (frB ⟨b, hb⟩)
      have h1 : cc (frB ⟨b, hb⟩) = (cc ⟨b, hb⟩) ^ p * algebraMap A R 1 := by
        rw [map_one, mul_one, hccv, hccv, hfrB, ← WittVector.constantCoeff_apply, constantCoeff_frobenius,
          WittVector.constantCoeff_apply]
      simp only [G, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [h1, he, hΨ, map_one, mul_one, hμ0]
    · rintro _ ⟨i, rfl⟩
      refine ⟨⟨teichmuller p (algebraMap A R (m i)), hG.teich n _ (hG.mem i)⟩, ?_, rfl⟩
      change G _ = Ideal.Quotient.mk I _
      have h1 : cc ⟨teichmuller p (algebraMap A R (m i)), hG.teich n _ (hG.mem i)⟩ =
          (1 : R) ^ p * algebraMap A R (m i) := by
        rw [hccv, teichmuller_coeff_zero, one_pow, one_mul]
      simp only [G, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [h1, he, hΨ, map_one, one_mul, hι _ (hG.mem i)]
  intro x hx h0
  obtain ⟨y, hyK, rfl⟩ := hle hx
  have hy : Ideal.Quotient.mk I y = 0 := by
    have := hyK
    change G y = Ideal.Quotient.mk I y at this
    rw [← this]
    simp only [G, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have : cc y = 0 := by rw [hccv]; exact h0
    rw [this, map_zero, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem] at hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hy
  exact ⟨z.1, z.2, by rw [← hz]; push_cast; rfl⟩

theorem constantCoeffZeroDivisibleByP_of_isTeichmullerGeneratingSet (hG : IsTeichmullerGeneratingSet p R m M) (hR : IsRelativelyPerfect p A R) : ConstantCoeffZeroDivisibleByP (p := p) (algebraMapGenerators R m) := by
  intro n
  induction n with
  | zero =>
    refine exists_eq_mul_p_of_mem_succ_of_frobenius hG hR 0 (fun y _ hy0 => ?_)
    obtain ⟨w', hw⟩ := exists_eq_teichmuller_add_verschiebung y
    rw [hy0, teichmuller_zero, zero_add] at hw
    exact ⟨w', Subring.mem_top _, by rw [hw, frobenius_verschiebung]⟩
  | succ n ih =>
    refine exists_eq_mul_p_of_mem_succ_of_frobenius hG hR (n + 1) (fun y hy hy0 => ?_)
    obtain ⟨z, hz, rfl⟩ := ih y hy hy0
    exact ⟨frobenius z, frobenius_mem_frobeniusTeichmullerSubring_succ _ hz, by rw [map_mul, map_natCast]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
