import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystemAppend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.RegularQuotientKernel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace LocalTiltPresentation

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem spanRange_append {R : Type*} [CommRing R] {n k : ℕ} (a : Fin n → R) (b : Fin k → R) :
    spanRange (Fin.append a b) = spanRange a ⊔ spanRange b := by
  apply le_antisymm
  · rw [spanRange, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    | right j => rw [Fin.append_right]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
  · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨Fin.castAdd k j, Fin.append_left a b j⟩
    · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨Fin.natAdd n j, Fin.append_right a b j⟩

theorem isLocalRing_quotient_of_le_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hI : I ≤ maximalIdeal R) : IsLocalRing (R ⧸ I) := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent.nontrivial_quotient_of_le_maximalIdeal I hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

variable {B : Type u} [CommRing B] [IsRegularLocalRing B] {O : Type u} [CommRing O]
  [IsRegularLocalRing O] {n : ℕ}

theorem exists_ker_le_sup_spanRange_isRegularLocalRing_quotient (x : Fin n → O) (hx : IsPartRegularSystemOfParameters x) (J : Ideal O) (hJ : J ≤ spanRange x)
    (π : B →+* O ⧸ J) (hπ : Function.Surjective π) (X : Fin n → B) (hX : IsPartRegularSystemOfParameters X)
    (hπX : ∀ i, π (X i) = Ideal.Quotient.mk J (x i)) :
    ∃ (k : ℕ) (a : Fin k → B), (∀ j, π (a j) = 0) ∧ RingHom.ker π ≤ spanRange X ⊔ spanRange a ∧
      ∃ _ : IsRegularLocalRing (B ⧸ spanRange a),
        IsPartRegularSystemOfParameters (fun i => Ideal.Quotient.mk (spanRange a) (X i)) := by
  classical
  obtain ⟨hOreg, hOdim⟩ := regularQuotientOfPartRegularSystem O n x hx
  obtain ⟨hBreg, hBdim⟩ := regularQuotientOfPartRegularSystem B n X hX
  set ρ : B →+* O ⧸ spanRange x := (Ideal.Quotient.factor hJ).comp π with hρ
  have hρs : Function.Surjective ρ := by
    intro y
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := hπ (Ideal.Quotient.mk J o)
    exact ⟨b, by rw [hρ, RingHom.comp_apply, hb, Ideal.Quotient.factor_mk]⟩
  have rep : ∀ b, ρ b = 0 → ∃ u ∈ spanRange X, π (b - u) = 0 := by
    intro b hb
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (π b)
    have hox : o ∈ spanRange x := by
      rw [hρ, RingHom.comp_apply, ← ho, Ideal.Quotient.factor_mk] at hb
      exact Ideal.Quotient.eq_zero_iff_mem.mp hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hox
    choose d hd using fun i => hπ (Ideal.Quotient.mk J (c i))
    refine ⟨∑ i, d i * X i, Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩), ?_⟩
    rw [map_sub, map_sum, ← ho, ← hc, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hd, hπX]
  have hXker : spanRange X ≤ RingHom.ker ρ := by
    rw [spanRange, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show ρ (X i) = 0
    rw [hρ, RingHom.comp_apply, hπX, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  set ρ' : B ⧸ spanRange X →+* O ⧸ spanRange x := Ideal.Quotient.lift (spanRange X) ρ (fun b hb => hXker hb)
    with hρ'
  have hρ'mk : ∀ b, ρ' (Ideal.Quotient.mk (spanRange X) b) = ρ b := fun b => Ideal.Quotient.lift_mk _ _ _
  have hρ's : Function.Surjective ρ' := by
    intro y; obtain ⟨b, hb⟩ := hρs y; exact ⟨_, (hρ'mk b).trans hb⟩
  set I' := RingHom.ker ρ'
  have hQreg : IsRegularLocalRing ((B ⧸ spanRange X) ⧸ I') :=
    IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective hρ's).symm
  have hQdim : ringKrullDim ((B ⧸ spanRange X) ⧸ I') = ringKrullDim (O ⧸ spanRange x) :=
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hρ's)
  obtain ⟨k, a', -, ha'span, ha'dim⟩ := regularQuotientKernelPartRegularSystem (B ⧸ spanRange X) I' hQreg
  have lift : ∀ j, ∃ b : B, π b = 0 ∧ Ideal.Quotient.mk (spanRange X) b = a' j := by
    intro j
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (a' j)
    have hρb : ρ b = 0 := by
      have h1 : a' j ∈ I' := ha'span ▸ Ideal.subset_span ⟨j, rfl⟩
      rw [RingHom.mem_ker, ← hb, hρ'mk] at h1
      exact h1
    obtain ⟨u, hu, hbu⟩ := rep b hρb
    exact ⟨b - u, hbu, by rw [map_sub, hb, Ideal.Quotient.eq_zero_iff_mem.mpr hu, sub_zero]⟩
  choose a ha0 hamk using lift
  have hker : RingHom.ker ρ = spanRange (Fin.append X a) := by
    rw [spanRange_append]
    apply le_antisymm
    · intro b hb
      have h1 : Ideal.Quotient.mk (spanRange X) b ∈ I' := by
        rw [RingHom.mem_ker, hρ'mk]; exact hb
      have e1 : a' = fun j => Ideal.Quotient.mk (spanRange X) (a j) := funext fun j => (hamk j).symm
      rw [← ha'span, e1, ← map_spanRange] at h1
      have h2 : b ∈ Ideal.comap (Ideal.Quotient.mk (spanRange X)) ((spanRange a).map (Ideal.Quotient.mk (spanRange X))) := h1
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker] at h2
      rwa [sup_comm]
    · refine sup_le hXker ?_
      rw [spanRange, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      show ρ (a j) = 0
      rw [hρ, RingHom.comp_apply, ha0 j, map_zero]
  haveI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent.nontrivial_quotient_of_le_maximalIdeal (spanRange x) (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx.1 i))
  have hkerM : RingHom.ker ρ ≤ maximalIdeal B := IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ρ)
  have ham : ∀ j, a j ∈ maximalIdeal B := fun j => hkerM (by
    rw [hker, spanRange_append]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
  set e : B ⧸ spanRange (Fin.append X a) ≃+* O ⧸ spanRange x :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hρs)
  have hreg : IsRegularLocalRing (B ⧸ spanRange (Fin.append X a)) := IsRegularLocalRing.of_ringEquiv e.symm
  have hdim : ringKrullDim (B ⧸ spanRange (Fin.append X a)) + ((n + k : ℕ) : WithBot ℕ∞) = ringKrullDim B := by
    rw [ringKrullDim_eq_of_ringEquiv e, ← hQdim, ← hBdim, ← ha'dim, Nat.cast_add, add_comm (n : WithBot ℕ∞),
      add_assoc]
  obtain ⟨hD, -, hXD⟩ := regularQuotientOfRegularQuotientAppend B n k X a hX.1 ham hreg hdim
  refine ⟨k, a, ha0, fun b hb => ?_, hD, hXD⟩
  rw [← spanRange_append, ← hker, RingHom.mem_ker, hρ, RingHom.comp_apply]
  rw [RingHom.mem_ker] at hb
  rw [hb, map_zero]

end LocalTiltPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
