import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FunctionFieldModels.CotangentRank
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.KaehlerDifferentialRank
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.FreenessFromResidueRank
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
open IsLocalRing TensorProduct KaehlerDifferential Module

universe u
namespace Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_trdeg_eq_natCast (L : Type u) [Field L] [Algebra k L] [Algebra.EssFiniteType k L] :
    ∃ n : ℕ, Algebra.trdeg k L = n := by
  exact ⟨_, (finrank_kaehlerDifferential_eq_trdeg k L).symm⟩

variable (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

theorem isRegularLocalRing_iff_free_kaehlerDifferential (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) ↔
      Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k] := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have : Algebra.FiniteType (Localization.AtPrime p) (ResidueField (Localization.AtPrime p)) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId _ _) (IsLocalRing.residue_surjective)
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime p)) :=
    Algebra.EssFiniteType.comp k (Localization.AtPrime p) _
  have : Algebra.FormallySmooth k (ResidueField (Localization.AtPrime p)) :=
    Algebra.FormallySmooth.of_perfectField
  have : IsScalarTower k (Localization.AtPrime p) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [IsScalarTower.algebraMap_apply k A (Localization.AtPrime p) x,
        ← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) (FractionRing A),
        ← IsScalarTower.algebraMap_apply k A (FractionRing A)])
  have : Algebra.FormallyEtale (Localization.AtPrime p) (FractionRing A) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (Localization.AtPrime p))
  obtain ⟨n, hn⟩ := exists_trdeg_eq_natCast k (FractionRing A)
  obtain ⟨h, d, hh, hd, hsum⟩ := hD A n hn p inferInstance
  have hκ : finrank (ResidueField (Localization.AtPrime p))
      (ResidueField (Localization.AtPrime p) ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄k]) =
      finrank (ResidueField (Localization.AtPrime p)) (CotangentSpace (Localization.AtPrime p)) + d := by
    rw [Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.finrank_residueField_tensor_kaehlerDifferential]
    congr 1
    have e1 := finrank_kaehlerDifferential_eq_trdeg k (ResidueField (Localization.AtPrime p))
    have e2 : Algebra.trdeg k (ResidueField (Localization.AtPrime p)) =
        Algebra.trdeg k (FractionRing (A ⧸ p)) :=
      (((IsLocalization.algEquiv (nonZeroDivisors (A ⧸ p)) (FractionRing (A ⧸ p)) p.ResidueField).restrictScalars k).trdeg_eq).symm
    exact_mod_cast (e1.trans (e2.trans hd))
  have hK : finrank (FractionRing A)
      (FractionRing A ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄k]) = n := by
    rw [(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Localization.AtPrime p)
      (FractionRing A)).finrank_eq]
    have e1 := finrank_kaehlerDifferential_eq_trdeg k (FractionRing A)
    exact_mod_cast (e1.trans hn)
  have hdim : ringKrullDim (Localization.AtPrime p) = (h : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hh]
    rfl
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdim]
  constructor
  · intro hreg
    have he : finrank (ResidueField (Localization.AtPrime p)) (CotangentSpace (Localization.AtPrime p)) = h := by
      exact_mod_cast hreg
    exact free_of_finrank_residueField_le (FractionRing A) _
      (by rw [hκ, hK, he, ← hsum])
  · intro hfree
    have h1 := Module.finrank_baseChange (S := Localization.AtPrime p)
      (R := ResidueField (Localization.AtPrime p)) (M' := Ω[Localization.AtPrime p⁄k])
    have h2 := Module.finrank_baseChange (S := Localization.AtPrime p)
      (R := FractionRing A) (M' := Ω[Localization.AtPrime p⁄k])
    have : finrank (ResidueField (Localization.AtPrime p)) (CotangentSpace (Localization.AtPrime p)) = h := by
      omega
    exact_mod_cast this

theorem isOpen_regularLocus_primeSpectrum (hD : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k) :
    IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.FinitePresentation A Ω[A⁄k] := Module.finitePresentation_of_finite A _
  convert Module.isOpen_freeLocus (R := A) (M := Ω[A⁄k]) using 1
  ext q
  rw [Set.mem_ofPred_eq, Module.mem_freeLocus_iff_tensor q (Localization.AtPrime q.asIdeal),
    isRegularLocalRing_iff_free_kaehlerDifferential k A hD q.asIdeal]
  exact ⟨fun hf => Module.Free.of_equiv
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A (Localization.AtPrime q.asIdeal)).symm,
    fun hf => Module.Free.of_equiv
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A (Localization.AtPrime q.asIdeal))⟩

end Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen
