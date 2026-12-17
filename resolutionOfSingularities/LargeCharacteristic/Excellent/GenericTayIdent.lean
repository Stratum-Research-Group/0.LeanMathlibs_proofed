import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.PBasis
import LargeCharacteristic.Excellent.GenericParts
import LargeCharacteristic.Foundations.PBasisLifting
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.PowerSeriesComplete
import LargeCharacteristic.LocalInvariant.BaseChangeCore

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

open MvPowerSeries IsLocalRing

theorem excGenericTay_exists_identification {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [CharP R p] [IsRegularRing R] (hR : IsExcellentRing R) (y : Ideal R) [y.IsPrime] {h : ℕ}
    (z : Fin h → R) (hyz : y = Ideal.span (Set.range z)) (hh : y.height = h)
    (hC : IsRegularRing (R ⧸ y)) (B : Set R)
    (hB : IsPBasis p fun r : B => algebraMap R y.ResidueField r) :
    ∃ ψ : Localization.AtPrime y →+* MvPowerSeries (Fin h) y.ResidueField,
      LocalInvariant.IsLocalCompletion ψ ∧
      (∀ m, ψ (algebraMap R (Localization.AtPrime y) (z m)) = X m) ∧
      (∀ r : B, ψ (algebraMap R (Localization.AtPrime y) r) = C (algebraMap R y.ResidueField r)) ∧
      ∀ q, constantCoeff (ψ q) = IsLocalRing.residue (Localization.AtPrime y) q := by
  classical
  have hp : p.Prime := Fact.out
  haveI : IsDomain (Localization.AtPrime y) := IsRegularLocalRing.isDomain _
  haveI : CharP (Localization.AtPrime y) p := by
    have h0 := congrArg (algebraMap R (Localization.AtPrime y)) (CharP.cast_eq_zero R p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  have hspan : Ideal.span (Set.range fun m => algebraMap R (Localization.AtPrime y) (z m)) =
      maximalIdeal (Localization.AtPrime y) := by
    have h3 := congrArg (Ideal.map (algebraMap R (Localization.AtPrime y))) hyz
    rw [Ideal.map_span] at h3
    rw [← Localization.AtPrime.map_eq_maximalIdeal, h3, ← Set.range_comp]
    rfl
  have hdim : ringKrullDim (Localization.AtPrime y) = h := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y (Localization.AtPrime y), hh]
    rfl
  obtain ⟨ψ1, hψ1, hψ1X⟩ := excGeneric_completion_ident (p := p) _ hspan hdim
  set K := IsLocalRing.ResidueField (Localization.AtPrime y) with hKdef
  haveI : CharP K p := by
    have h0 := congrArg (IsLocalRing.residue (Localization.AtPrime y))
      (CharP.cast_eq_zero (Localization.AtPrime y) p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  haveI : IsLocalHom ψ1 := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hψ1
  have hc0loc : IsLocalHom ((MvPowerSeries.constantCoeff : MvPowerSeries (Fin h) K →+* K).comp ψ1) := by
    refine ⟨fun q hq => ?_⟩
    have h1 : IsUnit (ψ1 q) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      exact hq
    exact IsLocalHom.map_nonunit q h1
  let ε : K →+* K := IsLocalRing.ResidueField.lift ((MvPowerSeries.constantCoeff).comp ψ1)
  have hε : ∀ q, ε (IsLocalRing.residue _ q) = MvPowerSeries.constantCoeff (ψ1 q) := fun q => rfl
  have hmaxS : ∀ f : MvPowerSeries (Fin h) K, f - C (MvPowerSeries.constantCoeff f) ∈
      maximalIdeal (MvPowerSeries (Fin h) K) := by
    intro f
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
    simp
  have hεsurj : Function.Surjective ε := by
    intro c
    obtain ⟨q, hq⟩ := hψ1.surjective_mod_pow 1 (Ideal.Quotient.mk _ (C c))
    refine ⟨IsLocalRing.residue _ q, ?_⟩
    rw [hε]
    have h1 : ψ1 q - C c ∈ maximalIdeal (MvPowerSeries (Fin h) K) := by
      have := Ideal.Quotient.eq.mp hq
      simpa using this
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, map_sub, constantCoeff_C, sub_eq_zero] at h1
    exact h1
  have hεbij : Function.Bijective ε := ⟨ε.injective, hεsurj⟩
  haveI : CharP (MvPowerSeries (Fin h) K) p :=
    charP_of_injective_ringHom (MvPowerSeries.C : K →+* MvPowerSeries (Fin h) K).injective p
  have hbres : ∀ r : B, algebraMap R y.ResidueField r =
      IsLocalRing.residue (Localization.AtPrime y) (algebraMap R (Localization.AtPrime y) r) := fun r => rfl
  obtain ⟨i1, ⟨hi1mk, hi1b⟩, -⟩ := hB.existsUnique_lift (maximalIdeal (MvPowerSeries (Fin h) K))
    ((Ideal.Quotient.mk _).comp (MvPowerSeries.C.comp ε))
    (fun r : B => ψ1 (algebraMap R (Localization.AtPrime y) r)) (fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, hbres, hε, Ideal.Quotient.eq]
      exact hmaxS _)
  have hi1c : ∀ c, MvPowerSeries.constantCoeff (i1 c) = ε c := by
    intro c
    have h1 := RingHom.congr_fun hi1mk c
    simp only [RingHom.comp_apply] at h1
    have h2 := Ideal.Quotient.eq.mp h1
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, map_sub, constantCoeff_C, sub_eq_zero] at h2
    exact h2
  obtain ⟨σ, ⟨hσC, hσX, hσpow⟩, -⟩ := substitution_existsUnique i1
    (maximalIdeal (MvPowerSeries (Fin h) K)) (fun m => (X m : MvPowerSeries (Fin h) K))
    (fun m => by rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, constantCoeff_X])
  have hσm : ∀ g ∈ seriesMaximalIdeal (Fin h) K, σ g ∈ seriesMaximalIdeal (Fin h) K := by
    intro g hg
    have h1 := hσpow 1
    rw [pow_one, pow_one, seriesMaximalIdeal_eq] at h1
    rw [seriesMaximalIdeal_eq] at hg ⊢
    exact h1 (Ideal.mem_map_of_mem _ hg)
  have hσc : ∀ c, MvPowerSeries.constantCoeff (σ (C c)) = ε c := by
    intro c
    rw [← RingHom.comp_apply σ C, hσC, hi1c]
  have hσbij : Function.Bijective σ := by
    apply substitution_bijective_of_linearIndependent σ hσm
    · have : (fun c : K => MvPowerSeries.constantCoeff (σ (C c))) = ε := funext hσc
      rw [this]
      exact hεbij
    · simp only [hσX]
      exact (isParameters_X (σ := Fin h) (k := K)).linearIndependent
  let e : MvPowerSeries (Fin h) K ≃+* MvPowerSeries (Fin h) K := RingEquiv.ofBijective σ hσbij
  have hσconst : ∀ f, MvPowerSeries.constantCoeff (σ f) = ε (MvPowerSeries.constantCoeff f) := by
    intro f
    have h1 := hσm _ (by
      rw [mem_seriesMaximalIdeal, map_sub, constantCoeff_C, sub_self] :
        f - C (MvPowerSeries.constantCoeff f) ∈ seriesMaximalIdeal (Fin h) K)
    rw [mem_seriesMaximalIdeal, map_sub, map_sub, hσc, sub_eq_zero] at h1
    exact h1
  refine ⟨e.symm.toRingHom.comp ψ1, excGeneric_isLocalCompletion_ringEquiv hψ1 e.symm, fun m => ?_,
    fun r => ?_, fun q => ?_⟩
  · show e.symm (ψ1 _) = _
    rw [hψ1X m, RingEquiv.symm_apply_eq]
    exact (hσX m).symm
  · show e.symm (ψ1 _) = _
    rw [RingEquiv.symm_apply_eq, ← hi1b r]
    show _ = σ (C _)
    rw [← RingHom.comp_apply σ C, hσC]
  · apply ε.injective
    rw [hε, ← hσconst]
    show MvPowerSeries.constantCoeff (σ (e.symm (ψ1 q))) = _
    congr 1
    exact e.apply_symm_apply (ψ1 q)

end Excellent

end LargeCharacteristic

end
