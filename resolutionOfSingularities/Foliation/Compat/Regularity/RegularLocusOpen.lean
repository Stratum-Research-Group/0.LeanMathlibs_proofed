import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Regularity.CotangentSpaceFinrank
import Foliation.Compat.Regularity.KaehlerFinrankTrdeg
import Foliation.Compat.Regularity.FreeOfFinrankLe
import Foliation.Compat.Algebra.LogCharts
open IsLocalRing TensorProduct KaehlerDifferential Module

universe u
namespace Foliation.Compat.Regularity

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_trdeg_eq_natCast (L : Type u) [Field L] [Algebra k L] [Algebra.EssFiniteType k L] :
    ∃ n : ℕ, Algebra.trdeg k L = n :=
  ⟨finrank L Ω[L⁄k], (finrank_kaehler_eq_trdeg k L).symm⟩

variable (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

theorem isRegularLocalRing_localization_iff_free_kaehler (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) ↔
      Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k] := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.EssFiniteType A (Localization.AtPrime p) := .of_isLocalization _ p.primeCompl
  haveI : Algebra.EssFiniteType k (Localization.AtPrime p) := .comp k A _
  haveI : Algebra.EssFiniteType A (FractionRing A) := .of_isLocalization _ (nonZeroDivisors A)
  haveI : Algebra.EssFiniteType k (FractionRing A) := .comp k A _
  obtain ⟨n, hn⟩ := exists_trdeg_eq_natCast k (FractionRing A)
  obtain ⟨h, d, hh, hd, hhd⟩ := hD A n hn p inferInstance

  haveI : Algebra.FiniteType (Localization.AtPrime p) (ResidueField (Localization.AtPrime p)) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId _ _) IsLocalRing.residue_surjective
  haveI : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime p)) :=
    .comp k (Localization.AtPrime p) _
  have hκ : Algebra.trdeg k (ResidueField (Localization.AtPrime p)) = d := by
    rw [← hd]
    exact (((IsLocalization.algEquiv (nonZeroDivisors (A ⧸ p)) (FractionRing (A ⧸ p))
      p.ResidueField).restrictScalars k).trdeg_eq).symm
  have hfκ : finrank (ResidueField (Localization.AtPrime p))
      Ω[ResidueField (Localization.AtPrime p)⁄k] = d := by
    have := finrank_kaehler_eq_trdeg k (ResidueField (Localization.AtPrime p))
    rw [hκ] at this
    exact_mod_cast this
  have hres := finrank_residueField_tensor_kaehler k (Localization.AtPrime p)
  rw [hfκ] at hres

  letI : Algebra (Localization.AtPrime p) (FractionRing A) :=
    (IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p)
      (g := algebraMap A (FractionRing A)) (fun s => isUnit_iff_ne_zero.mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero (fun h0 => s.2 (by rw [h0]; exact p.zero_mem)))))).toAlgebra
  haveI : IsScalarTower A (Localization.AtPrime p) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq _ x).symm)
  haveI : IsScalarTower k (Localization.AtPrime p) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun x =>
      (IsScalarTower.algebraMap_apply k A (FractionRing A) x).trans
        ((IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (FractionRing A) _).trans
          (congrArg _ (IsScalarTower.algebraMap_apply k A (Localization.AtPrime p) x).symm)))
  haveI : IsFractionRing (Localization.AtPrime p) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl _ _
  have hbc : IsBaseChange (FractionRing A)
      (KaehlerDifferential.map k k (Localization.AtPrime p) (FractionRing A)) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors (Localization.AtPrime p))
      (FractionRing A) _).mp inferInstance
  have hgen : finrank (FractionRing A)
      (FractionRing A ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄k]) = n := by
    rw [hbc.equiv.finrank_eq]
    have := finrank_kaehler_eq_trdeg k (FractionRing A)
    rw [hn] at this
    exact_mod_cast this

  have hdim : ringKrullDim (Localization.AtPrime p) = (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hh]
    rfl
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdim, Nat.cast_inj]
  constructor
  · intro he
    refine free_of_finrank_residueField_le_finrank_fractionRing (FractionRing A) _ ?_
    rw [hres, hgen, he, hhd]
  · intro hfree
    have h1 := Module.finrank_baseChange (S := Localization.AtPrime p)
      (R := ResidueField (Localization.AtPrime p)) (M' := Ω[Localization.AtPrime p⁄k])
    have h2 := Module.finrank_baseChange (S := Localization.AtPrime p)
      (R := FractionRing A) (M' := Ω[Localization.AtPrime p⁄k])
    rw [hres] at h1
    rw [hgen] at h2
    omega

theorem isOpen_regularLocus (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) :
    IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  convert Module.isOpen_freeLocus (R := A) (M := Ω[A⁄k]) using 1
  ext p
  rw [Set.mem_ofPred_eq, Module.mem_freeLocus, isRegularLocalRing_localization_iff_free_kaehler k A hD p.asIdeal]
  have e := (IsLocalizedModule.iso p.asIdeal.primeCompl
    (KaehlerDifferential.map k k A (Localization.AtPrime p.asIdeal))).extendScalarsOfIsLocalization
      p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
  exact ⟨fun H ↦ H.of_equiv' e.symm, fun H ↦ H.of_equiv' e⟩

end Foliation.Compat.Regularity
