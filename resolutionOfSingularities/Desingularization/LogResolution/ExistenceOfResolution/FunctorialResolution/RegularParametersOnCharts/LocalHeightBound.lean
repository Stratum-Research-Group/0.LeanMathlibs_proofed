import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.add_ringKrullDim_quotient_le {R : Type*} [CommRing R] (I : Ideal R) (c : ℕ)
    (h : ∀ q : Ideal R, q.IsPrime → I ≤ q → (c : ℕ∞) ≤ q.height) :
    (c : WithBot ℕ∞) + ringKrullDim (R ⧸ I) ≤ ringKrullDim R := by
  rw [ringKrullDim_quotient]
  rcases isEmpty_or_nonempty (PrimeSpectrum.zeroLocus (R := R) I) with hα | hα
  · rw [Order.krullDim_eq_bot]
    simp
  · have hα' := hα
    obtain ⟨⟨q0, -⟩⟩ := hα'
    have : Nonempty (PrimeSpectrum R) := ⟨q0⟩
    rw [Order.krullDim_eq_iSup_coheight_of_nonempty, ringKrullDim,
      Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
    have e : (c : WithBot ℕ∞) = ((c : ℕ∞) : WithBot ℕ∞) := rfl
    rw [e, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.add_iSup]
    refine iSup_le fun a => le_iSup_of_le a.1 (add_le_add ?_ ?_)
    · rw [← PrimeSpectrum.height_eq_orderHeight]
      exact h _ a.1.isPrime ((PrimeSpectrum.mem_zeroLocus _ _).mp a.2)
    · exact Order.coheight_le_coheight_apply_of_strictMono Subtype.val (fun _ _ h => h) a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.mem_support_iff_chartIdeal_le {p : ℕ} [Fact p.Prime] {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (I : V.IdealSheafData)
    (x : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))) :
    x ∈ ((I.comap χ.c).support : Set _) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ I ≤ (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) from x).asIdeal := by
  show x ∈ (I.comap χ.c).supportSet ↔ _
  rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) (by trivial), Scheme.mem_zeroLocus_iff]
  constructor
  · intro h
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal, Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have h1 : x ∈ (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).inv ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s)} := by
      rw [Scheme.mem_zeroLocus_iff]
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      rw [hf, (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom_inv_id_apply s]
      exact h s hs
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ x).mp h1
  · intro hJ s hs
    have hmem : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s ∈ (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) from x).asIdeal :=
      hJ (Ideal.subset_span ⟨s, hs, rfl⟩)
    have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s) x).mpr hmem
    rw [Scheme.mem_zeroLocus_iff] at h
    exact h s (Set.mem_singleton_iff.mpr ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom_inv_id_apply s).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.codim_le_height_of_mem_minimalPrimes {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))
    (hq : q ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I).minimalPrimes) : (E.c : ℕ∞) ≤ q.height := by
  have hqp : q.IsPrime := hq.1.1
  let x : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) := (⟨q, hqp⟩ : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))
  have hx : x ∈ ((E.I.comap χ.c).support : Set _) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.mem_support_iff_chartIdeal_le χ E.I x).mpr hq.1.2
  have hmin : ∀ y ∈ χ.c ⁻¹' (E.I.support : Set E.EE), y ⤳ x → y = x := by
    intro y hy hyx
    have hy' : y ∈ ((E.I.comap χ.c).support : Set _) := by
      rw [Scheme.IdealSheafData.support_comap]; exact hy
    have hJy := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.mem_support_iff_chartIdeal_le χ E.I y).mp hy'
    have hle : (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) from y) ≤ (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) from x) :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr hyx
    have heq : (show PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) from y).asIdeal = q :=
      le_antisymm hle (hq.2 ⟨PrimeSpectrum.isPrime _, hJy⟩ hle)
    exact PrimeSpectrum.ext heq
  have hx' : χ.c x ∈ (E.I.support : Set E.EE) := by
    have := hx
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  have := χ.et
  have hg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff E.EE _ χ.c (E.I.support : Set E.EE) x).mp ⟨hx', hmin⟩
  have : IsLocallyNoetherian (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))) := by
    have := E.lft; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (χ.c ≫ E.s)
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.ringKrullDim_stalk_eq_of_etale χ.c x (E.reg (χ.c x))
  have h3 : ringKrullDim (Localization.AtPrime q) = q.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height q _
  have h4 : ringKrullDim ((Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).presheaf.stalk x) = ringKrullDim (Localization.AtPrime q) :=
    ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) x).commRingCatIsoToRingEquiv
  have h5 : (q.height : WithBot ℕ∞) = (E.c : WithBot ℕ∞) := by
    rw [← h3, ← h4, hd, E.pure _ hg.1.1 hg.1.2]
  exact le_of_eq (by exact_mod_cast h5.symm)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localHeightBound {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound.{u} p := by
  intro E O _ _ _ Vp χ j hCh hT hJP hP
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.add_ringKrullDim_quotient_le
  intro Q hQ hJQ
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.chartIdeal χ E.I ≤ Q.under (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ) := Ideal.map_le_iff_le_comap.mp hJQ
  have : (Q.under (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le hU
  rw [← IsLocalization.height_under (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j).primeCompl Q]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.codim_le_height_of_mem_minimalPrimes E χ q hqmin).trans (Ideal.height_mono hqle)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localHeightBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localHeightBound

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound
