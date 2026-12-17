import LargeCharacteristic.Foundations.PBasisCompletionEquiv
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.PowerSeriesRing

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem PBasisRegular.charP_of_cast_eq_zero {S : Type*} [CommRing S] [Nontrivial S]
    (h : (p : S) = 0) : CharP S p := by
  have hp := (Fact.out : p.Prime)
  have hdvd : ringChar S ∣ p := ringChar.dvd h
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
  · have : CharP S 1 := h1 ▸ ringChar.charP S
    have h2 : ((1 : ℕ) : S) = 0 := CharP.cast_eq_zero S 1
    rw [Nat.cast_one] at h2
    exact absurd h2 one_ne_zero
  · exact h1 ▸ ringChar.charP S

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [CharP R p] {ι : Type*} {b : ι → R}

theorem PBasisRegular.charP_localization (x : Ideal R) [x.IsPrime] :
    CharP (Localization.AtPrime x) p :=
  PBasisRegular.charP_of_cast_eq_zero (by
    rw [← map_natCast (algebraMap R (Localization.AtPrime x)), CharP.cast_eq_zero, map_zero])

theorem PBasisRegular.isRegularLocalRing (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime x) := by
  have := PBasisRegular.charP_localization (p := p) x
  obtain ⟨B₀, hB₀⟩ := PBasis.exists_residueField_isPBasis hb x
  have hfin := pBasisCompletion_finite_compl hb x B₀ hB₀
  have : Fintype (B₀ᶜ : Set ι) := hfin.fintype
  obtain ⟨φ, -⟩ := pBasisCompletion_exists_equiv hb x B₀ hB₀
  have hreg : IsRegularLocalRing (MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField) :=
    isRegularLocalRing_mvPowerSeries _ _
  have : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x)) :=
    IsRegularLocalRing.of_ringEquiv φ.symm
  exact (completion_isRegularLocalRing_iff (Localization.AtPrime x) p).mp this

theorem PBasisRegular.ringKrullDim_localization (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime]
    (B₀ : Set ι) (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    ringKrullDim (Localization.AtPrime x) = (B₀ᶜ.ncard : WithBot ℕ∞) := by
  have := PBasisRegular.charP_localization (p := p) x
  have hfin := pBasisCompletion_finite_compl hb x B₀ hB₀
  have : Fintype (B₀ᶜ : Set ι) := hfin.fintype
  obtain ⟨φ, -⟩ := pBasisCompletion_exists_equiv hb x B₀ hB₀
  rw [← completion_ringKrullDim (Localization.AtPrime x) p, ringKrullDim_eq_of_ringEquiv φ,
    ringKrullDim_mvPowerSeries, Set.ncard_eq_toFinset_card' B₀ᶜ, Set.toFinset_card]

theorem PBasisRegular.isDomain (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] :
    IsDomain (Localization.AtPrime x) := by
  have := PBasisRegular.charP_localization (p := p) x
  have := PBasisRegular.isRegularLocalRing hb x
  exact IsRegularLocalRing.isDomain_of_charP _ p

theorem PBasisRegular.isIntegrallyClosed (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime x) := by
  classical
  set O := Localization.AtPrime x
  have := PBasisRegular.charP_localization (p := p) x
  have hOdom : IsDomain O := PBasisRegular.isDomain hb x
  set Oh := AdicCompletion (maximalIdeal O) O
  have : IsNoetherianRing Oh := completion_isNoetherianRing O p
  obtain ⟨B₀, hB₀⟩ := PBasis.exists_residueField_isPBasis hb x
  have hfin := pBasisCompletion_finite_compl hb x B₀ hB₀
  have : Fintype (B₀ᶜ : Set ι) := hfin.fintype
  obtain ⟨φ, -⟩ := pBasisCompletion_exists_equiv hb x B₀ hB₀
  have : IsIntegrallyClosed (MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField) :=
    mvPowerSeries_isIntegrallyClosed _
  have : IsDomain (MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField) := NoZeroDivisors.to_isDomain _
  have hOhic : IsIntegrallyClosed Oh := IsIntegrallyClosed.of_equiv φ.symm
  have hOhdom : IsDomain Oh := Function.Injective.isDomain φ.toRingHom φ.injective
  let θ : O →+* Oh := algebraMap O Oh
  have hθinj : Function.Injective θ := by
    intro u v huv
    change algebraMap O Oh u = algebraMap O Oh v at huv
    rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at huv
    exact AdicCompletion.of_injective (maximalIdeal O) O huv
  have hle : nonZeroDivisors O ≤ (nonZeroDivisors Oh).comap θ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective θ hθinj
  let Θ : FractionRing O →+* FractionRing Oh := IsLocalization.map (FractionRing Oh) θ hle
  have hΘ : ∀ u : O, Θ (algebraMap O (FractionRing O) u) = algebraMap Oh (FractionRing Oh) (θ u) :=
    fun u => IsLocalization.map_eq hle u
  rw [isIntegrallyClosed_iff (FractionRing O)]
  intro z hz
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective O z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  obtain ⟨P, hPm, hP⟩ := hz
  have hint : IsIntegral Oh (Θ (algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) s)) := by
    refine ⟨P.map θ, hPm.map θ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap Oh (FractionRing Oh)).comp θ = Θ.comp (algebraMap O (FractionRing O)) := by
      ext u
      exact (hΘ u).symm
    rw [h1, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing Oh)).mp hOhic hint
  have hmem : θ a ∈ (Ideal.span {s}).map θ := by
    rw [Ideal.map_span, Set.image_singleton]
    refine Ideal.mem_span_singleton'.mpr ⟨y, ?_⟩
    apply IsFractionRing.injective Oh (FractionRing Oh)
    have hθs : algebraMap Oh (FractionRing Oh) (θ s) ≠ 0 := by
      rw [map_ne_zero_iff _ (IsFractionRing.injective Oh (FractionRing Oh))]
      exact (map_ne_zero_iff _ hθinj).mpr hs0
    rw [map_mul, hy, map_div₀, hΘ, hΘ, div_mul_cancel₀ _ hθs]
  have hmem' : a ∈ Ideal.span {s} := by
    have := flatLocal_comap_map_eq (A := O) (B := Oh) (Ideal.span {s})
    rw [← this]
    exact hmem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hmem'
  refine ⟨c, ?_⟩
  have hs' : algebraMap O (FractionRing O) s ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))]
    exact hs0
  rw [map_mul, mul_div_cancel_right₀ _ hs']

end LargeCharacteristic
