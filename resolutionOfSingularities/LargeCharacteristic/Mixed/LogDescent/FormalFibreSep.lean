import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.PBasisFacts

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logFormalFibreSep_ringEquiv {p : ℕ} [Fact p.Prime] {k k' : Type*} [Field k] [Field k']
    (e : k ≃+* k') : IsPSeparable p e.toRingHom := by
  refine IsPSeparable.of_comp (p := p) (j₂ := e.symm.toRingHom) ?_
  have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id k := by
    ext x
    simp
  rw [h]
  exact isPSeparable_id p

theorem logFormalFibreSep_main {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsDomain O] (hO : IsExcellentRing O) (hp : (ringChar (ResidueField O)).Prime)
    (y₁ : Ideal O) [y₁.IsPrime] (hpy : ((ringChar (ResidueField O) : ℕ) : O) ∈ y₁)
    (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hy' : y' ∈ (y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes)
    (hcomap : y₁ = y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O))) :
    (Localization.localRingHom y₁ y' (algebraMap O (AdicCompletion (maximalIdeal O) O))
        hcomap).Flat ∧
      (maximalIdeal (Localization.AtPrime y₁)).map
          (Localization.localRingHom y₁ y' (algebraMap O (AdicCompletion (maximalIdeal O) O))
            hcomap) =
        maximalIdeal (Localization.AtPrime y') ∧
      IsPSeparable (ringChar (ResidueField O))
        (ResidueField.map (Localization.localRingHom y₁ y'
          (algebraMap O (AdicCompletion (maximalIdeal O) O)) hcomap)) := by
  classical
  set p := ringChar (ResidueField O) with hpdef
  have : Fact p.Prime := ⟨hp⟩
  set φ := Localization.localRingHom y₁ y' (algebraMap O (AdicCompletion (maximalIdeal O) O))
    hcomap with hφ
  have hflat : (algebraMap O (AdicCompletion (maximalIdeal O) O)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨RingHom.Flat.localRingHom hflat y' y₁ hcomap, ?_⟩

  have : IsLocalRing (O ⧸ y₁) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y₁) Ideal.Quotient.mk_surjective
  have : CharP (O ⧸ y₁) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk y₁), Ideal.Quotient.eq_zero_iff_mem]
    exact hpy)
  have hO' : IsExcellentRing (O ⧸ y₁) := ⟨inferInstance, Excellent.gRingStable_quotient y₁ hO.2.1,
    Excellent.finiteTypeStable_jTwo hO.2.2.1, Excellent.finiteTypeStable_universallyCatenary hO.2.2.2⟩
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk y₁) = maximalIdeal (O ⧸ y₁) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y₁)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y₁)) hK
  have hIy : (RingHom.ker (Ideal.Quotient.mk y₁)).map
      (algebraMap O (AdicCompletion (maximalIdeal O) O)) =
      y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
    rw [Ideal.mk_ker]
  let π : AdicCompletion (maximalIdeal O) O →+*
      AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁) :=
    E.toRingHom.comp (Ideal.Quotient.mk _)
  have hπs : Function.Surjective π := E.surjective.comp Ideal.Quotient.mk_surjective
  have hπker : RingHom.ker π = y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
    rw [← hIy]
    ext z
    simp [π, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hπalg : ∀ o : O, π (algebraMap O _ o) =
      algebraMap (O ⧸ y₁) (AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁))
        (Ideal.Quotient.mk y₁ o) := fun o => hE o
  have hIle : y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ y' := hy'.1.2

  set yb := y'.map π with hyb
  have hcomapπ : yb.comap π = y' := by
    rw [hyb, Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, hπker]
    exact sup_eq_left.mpr hIle
  have hybp : yb.IsPrime := Ideal.map_isPrime_of_surjective hπs (by rw [hπker]; exact hIle)
  have hyb0 : yb.comap (algebraMap (O ⧸ y₁) (AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁))) =
      ⊥ := by
    ext a
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.mem_comap, ← hπalg, ← Ideal.mem_comap, hcomapπ, Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem]
    show _ ↔ o ∈ y₁
    rw [hcomap, Ideal.mem_comap]
  have hybmin : yb ∈ ((⊥ : Ideal (O ⧸ y₁)).map (algebraMap (O ⧸ y₁)
      (AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁)))).minimalPrimes := by
    rw [Ideal.map_bot]
    refine ⟨⟨hybp, bot_le⟩, ?_⟩
    intro q hq hqle
    have := hq.1
    have h1 : q.comap π = y' := by
      apply le_antisymm
      · rw [← hcomapπ]
        exact Ideal.comap_mono hqle
      · refine hy'.2 ⟨Ideal.comap_isPrime π q, ?_⟩ (by rw [← hcomapπ]; exact Ideal.comap_mono hqle)
        rw [← hπker, RingHom.ker_eq_comap_bot]
        exact Ideal.comap_mono bot_le
    rw [hyb, ← h1, Ideal.map_comap_of_surjective _ hπs]
  obtain ⟨hmax, j, hj, hjc⟩ :=
    Excellent.excFormalFibre_minimalPrime (p := p) (O := O ⧸ y₁) hO' ⊥ yb hybmin hyb0
  rw [Ideal.map_bot] at hmax
  have hL : ∀ o : O, φ (algebraMap O (Localization.AtPrime y₁) o) =
      algebraMap O (Localization.AtPrime y') o := by
    intro o
    rw [hφ, Localization.localRingHom_to_map, ← IsScalarTower.algebraMap_apply]
  have hI : (maximalIdeal (Localization.AtPrime y₁)).map φ =
      y₁.map (algebraMap O (Localization.AtPrime y')) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
    congr 1
    exact RingHom.ext hL
  refine ⟨?_, ?_⟩
  ·
    rw [hI]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro o ho
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O)
        (Localization.AtPrime y')]
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y') y']
      rw [hcomap] at ho
      exact ho
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap]
      have hz' : π z ∈ yb := Ideal.mem_map_of_mem π hz
      have h0 : algebraMap _ (Localization.AtPrime yb) (π z) = 0 := by
        have hm : algebraMap _ (Localization.AtPrime yb) (π z) ∈
            maximalIdeal (Localization.AtPrime yb) := by
          rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime yb) yb]
          exact hz'
        rw [← hmax, Ideal.mem_bot] at hm
        exact hm
      obtain ⟨⟨t, ht⟩, htz⟩ :=
        (IsLocalization.map_eq_zero_iff yb.primeCompl (Localization.AtPrime yb) _).mp h0
      obtain ⟨s, rfl⟩ := hπs t
      have hs : s ∈ y'.primeCompl := fun hs => ht (Ideal.mem_map_of_mem π hs)
      have hsz : s * z ∈ y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := by
        rw [← hπker, RingHom.mem_ker, map_mul]
        exact htz
      have hu : IsUnit (algebraMap (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y') s) :=
        IsLocalization.map_units (Localization.AtPrime y') (⟨s, hs⟩ : y'.primeCompl)
      rw [← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul,
        IsScalarTower.algebraMap_eq O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y'),
        ← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ hsz
  ·
    have hyy : y' ≤ yb.comap π := hcomapπ.ge
    have hqinj : Function.Injective (Ideal.quotientMap yb π hyy) :=
      Ideal.quotientMap_injective' hcomapπ.le
    let g₃ : (AdicCompletion (maximalIdeal O) O ⧸ y') →+*
        FractionRing (AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁) ⧸ yb) :=
      (algebraMap _ _).comp (Ideal.quotientMap yb π hyy)
    have hg₃ : Function.Injective g₃ := (IsFractionRing.injective _ _).comp hqinj
    let h₃ : y'.ResidueField →+*
        FractionRing (AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁) ⧸ yb) :=
      (IsFractionRing.lift (K := FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y')) hg₃).comp
        (FractionRing.algEquiv (AdicCompletion (maximalIdeal O) O ⧸ y')
          y'.ResidueField).symm.toRingEquiv.toRingHom
    let h₁ : y₁.ResidueField ≃+* FractionRing ((O ⧸ y₁) ⧸ (⊥ : Ideal (O ⧸ y₁))) :=
      (FractionRing.algEquiv (O ⧸ y₁) y₁.ResidueField).symm.toRingEquiv.trans
        (IsFractionRing.ringEquivOfRingEquiv (RingEquiv.quotientBot (O ⧸ y₁)).symm)
    have hsq : h₃.comp (ResidueField.map φ) = j.comp h₁.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (O ⧸ y₁))
      apply Ideal.Quotient.ringHom_ext
      ext o
      simp only [RingHom.comp_apply]
      have eA : algebraMap (O ⧸ y₁) y₁.ResidueField (Ideal.Quotient.mk y₁ o) =
          residue (Localization.AtPrime y₁) (algebraMap O (Localization.AtPrime y₁) o) := by
        rw [Ideal.algebraMap_quotient_residueField_mk,
          IsScalarTower.algebraMap_apply O (Localization.AtPrime y₁) y₁.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq]
      have eC : residue (Localization.AtPrime y') (algebraMap O (Localization.AtPrime y') o) =
          algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y') y'.ResidueField
            (Ideal.Quotient.mk y' (algebraMap O (AdicCompletion (maximalIdeal O) O) o)) := by
        rw [Ideal.algebraMap_quotient_residueField_mk,
          IsScalarTower.algebraMap_apply (AdicCompletion (maximalIdeal O) O)
            (Localization.AtPrime y') y'.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O)
            (Localization.AtPrime y')]
      rw [eA, IsLocalRing.ResidueField.map_residue, hL, eC]
      have eD : ∀ w, h₃ (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y') y'.ResidueField w) =
          g₃ w := by
        intro w
        simp only [h₃, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
        exact IsFractionRing.lift_algebraMap hg₃ w
      rw [eD]
      have eR : h₁.toRingHom (algebraMap (O ⧸ y₁) y₁.ResidueField
          (Ideal.Quotient.mk y₁ o)) = algebraMap ((O ⧸ y₁) ⧸ (⊥ : Ideal (O ⧸ y₁))) _
            (Ideal.Quotient.mk ⊥ (Ideal.Quotient.mk y₁ o)) := by
        change (IsFractionRing.ringEquivOfRingEquiv (RingEquiv.quotientBot (O ⧸ y₁)).symm :
            FractionRing (O ⧸ y₁) ≃+* FractionRing ((O ⧸ y₁) ⧸ (⊥ : Ideal (O ⧸ y₁))))
          ((FractionRing.algEquiv (O ⧸ y₁) y₁.ResidueField).symm
            (algebraMap (O ⧸ y₁) y₁.ResidueField (Ideal.Quotient.mk y₁ o))) = _
        rw [AlgEquiv.commutes, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
        rfl
      rw [← eA, eR, ← RingHom.comp_apply j, hjc, RingHom.comp_apply, Ideal.quotientMap_mk]
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk, hπalg]
    have hsep : IsPSeparable p (h₃.comp (ResidueField.map φ)) := by
      rw [hsq]
      exact (logFormalFibreSep_ringEquiv (p := p) h₁).comp hj
    exact IsPSeparable.of_comp (p := p) hsep

end LargeCharacteristic.Mixed

end
