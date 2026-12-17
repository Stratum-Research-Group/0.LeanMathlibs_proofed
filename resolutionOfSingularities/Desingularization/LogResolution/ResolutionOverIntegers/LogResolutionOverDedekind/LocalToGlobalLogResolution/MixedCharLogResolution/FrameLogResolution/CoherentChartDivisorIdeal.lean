import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalizationCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

theorem not_dvd_of_independentInCotangent {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} (z : Fin n → R) (hz : IndependentInCotangent z)
    {i k : Fin n} (hik : i ≠ k) : ¬ z i ∣ z k := by
  classical
  rintro ⟨c, hc⟩
  have h0 : ∑ l, (Pi.single k 1 - Pi.single i c : Fin n → R) l * z l ∈ maximalIdeal R ^ 2 := by
    have : ∑ l, (Pi.single k 1 - Pi.single i c : Fin n → R) l * z l = 0 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]; ring
    rw [this]; exact Ideal.zero_mem _
  have := hz.2 _ h0 k
  simp [Pi.single_apply, hik.symm] at this

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isCoherentIdeal_spec_chartRing_divisorIdeal (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) :
    IsCoherentIdeal (spec c.A) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0)) := by
  intro A' hA' hA'A
  have hle : c.A ≤ A' := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_forall_mem_spec.2 (fun R hR => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec (hA'A hR) ha)
  exact ⟨{c.f}, Set.finite_singleton _, Set.singleton_subset_iff.2 (hle hc.componentEquation_mem_chartRing), ⟨c.f, Set.mem_singleton _, hc.f0⟩,
    fun R hR => hc.divO R (hA'A hR)⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization


namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem exists_divisor_nonUnitsIn_inter_eq_spanIn (h : ComponentSetting p K) (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (hy : BlowupHypotheses h j0 MM JJ)
    (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c) (e : ℕ) (P : Ideal (c.blowupChart e)) [hP : P.IsPrime]
    (hW : localizationAt (c.blowupChart e) P ∈ normalizedBlowup h.Wa (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e))) (hO : localizationAt (c.blowupChart e) P ≤ h.O)
    (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin h.m → c.fractionChart) (σ : Fin s ↪ Fin h.m) (γ α : Fin r → ℕ)
    (b : Fin h.m → Fin r → ℕ) (hy1 : ∀ i, i ∉ Set.range σ → y i = 1)
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))))
    (hg : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.g, c.chartRing_le_fractionChart hc.unitGenerator_mem_chartRing⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ γ l})
    (hπ' : Ideal.span {blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)} =
        Ideal.span {∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ α l})
    (hf : ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hc.fsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)}) (hα1 : ∀ l, 1 ≤ α l) :
    ∀ j : Fin s, ∃ O ∈ h.D (σ j).succ, localizationAt (c.blowupChart e) P ≤ O ∧
      nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) = spanIn (localizationAt (c.blowupChart e) P) {c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l} := by
  intro j
  have hvarA : IsNormalVariety (spec c.A) := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).spec_var hc.chart
  have hI := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p
  have hJJA : IsCoherentIdeal (spec c.A) JJ := fun A' hA' hA'A => hy.idl A' hA' (hA'A.trans hc.inWa)
  have hJ'A : IsCoherentIdeal (spec c.A) (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)) :=
    (hI.ops hJJA (hI.ops ((hI.ops hJJA hJJA).2.2.1 e) (isCoherentIdeal_spec_chartRing_divisorIdeal h MM c hc)).2.1).1
  have hWbv : IsNormalVariety (normalizedBlowup (spec c.A) (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e))) := (hNb.var hvarA hJ'A).1
  have hAL : c.A ≤ localizationAt (c.blowupChart e) P := (c.chartRing_le_fractionChart.trans (c.fractionChart_le_blowupChart e)).trans (le_localizationAt _ P)
  obtain ⟨RA, hRA, hdA⟩ := exists_mem_spec_chartRing_dominates c e P
  have hLWb : localizationAt (c.blowupChart e) P ∈ normalizedBlowup (spec c.A) (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)) := by
    obtain ⟨R0, hR0, j1, hj1, hj10, N, hN, hLN, hd0⟩ := hW
    have hWav : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
    have : R0 = RA := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWav hR0 (hc.inWa hRA)
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hP) hd0 hdA
    subst this
    exact ⟨R0, hRA, j1, hj1, hj10, N, hN, hLN, hd0⟩
  have : IsRegularLocalRing (localizationAt (c.blowupChart e) P) := isRegularLocalRing_localizationAt _ P hreg
  obtain ⟨xL, YL, uL, w, hind, hYK, hunit, hfsEq, hwU, hπEq, huK, wg, hwg, hgK⟩ :=
    exists_coordinates_localizationAt_blowupChart h MM c hc e P r s x y σ γ α b hy1 hreg hrsp hg hπ' hf
  obtain ⟨_, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (localizationAt (c.blowupChart e) P)
  have : UniqueFactorizationMonoid (localizationAt (c.blowupChart e) P) := hufd
  have hpt : Prime (YL (σ j)) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (by
    have := irreducible_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.natAdd r j)); simpa using this)
  have hjs := j.isLt
  have htu : ¬ YL (σ j) ∣ uL := by
    have := not_dvd_of_independentInCotangent _ hind (i := Fin.castAdd 1 (Fin.natAdd r j)) (k := Fin.natAdd (r + s) 0)
      (by simp [Fin.ext_iff]; omega)
    simpa using this
  have htx : ∀ l, ¬ YL (σ j) ∣ xL l := fun l => by
    have := not_dvd_of_independentInCotangent _ hind (i := Fin.castAdd 1 (Fin.natAdd r j)) (k := Fin.castAdd 1 (Fin.castAdd s l))
      (by simp [Fin.ext_iff]; omega)
    simpa using this
  have htxp : ∀ (n : Fin r → ℕ), ¬ YL (σ j) ∣ ∏ l, xL l ^ n l := fun n hd => by
    obtain ⟨l, -, hl⟩ := (hpt.dvd_finsetProd_iff _).1 hd
    exact htx l (hpt.dvd_of_dvd_pow hl)
  have hg0 : c.g ≠ 0 := hc.g0
  let fL : localizationAt (c.blowupChart e) P := uL * (wg * ∏ l, xL l ^ γ l) ^ e
  have hfL : (fL : K) = c.f := by
    change (uL : K) * ((wg * ∏ l, xL l ^ γ l : localizationAt (c.blowupChart e) P) : K) ^ e = c.f
    rw [← hgK, huK]
    field_simp
  have htf : ¬ YL (σ j) ∣ fL := by
    intro hd
    rcases hpt.dvd_or_dvd hd with h1 | h1
    · exact htu h1
    · have h2 := hpt.dvd_of_dvd_pow h1
      rcases hpt.dvd_or_dvd h2 with h3 | h3
      · exact hpt.not_isUnit (isUnit_of_dvd_unit h3 hwg)
      · exact htxp γ h3
  set q : Ideal (localizationAt (c.blowupChart e) P) := Ideal.span {YL (σ j)} with hqdef
  have hqp : q.IsPrime := (Ideal.span_singleton_prime hpt.ne_zero).2 hpt
  have hLocalizationLe : localizationAt (c.blowupChart e) P ≤ localizationAt (localizationAt (c.blowupChart e) P) q := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hVspec : localizationAt (localizationAt (c.blowupChart e) P) q ∈ spec (localizationAt (c.blowupChart e) P) := ⟨q, hqp, rfl⟩
  have hVWb := (((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).gen hWbv hLWb).1 hVspec).1
  have hVloc : IsLocalSubalgebra (localizationAt (localizationAt (c.blowupChart e) P) q) := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hqp
  have hkey : ∀ a : localizationAt (c.blowupChart e) P, (a : K) ∈ nonUnitsIn (localizationAt (localizationAt (c.blowupChart e) P) q) ↔ a ∈ q := fun a => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hqp a]
    exact ⟨fun h => h.2, fun h => ⟨hLocalizationLe a.2, h⟩⟩
  obtain ⟨RV, ⟨hRV, hdV⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.existsUnique_mem_spec_dominates hVloc (hAL.trans hLocalizationLe)
  have hfU : IsUnitIn RV c.f := by
    by_contra hn
    have h1 : c.f ∈ nonUnitsIn (localizationAt (localizationAt (c.blowupChart e) P) q) := hdV.2 ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRV hc.componentEquation_mem_chartRing, hn⟩
    rw [← hfL, hkey, hqdef, Ideal.mem_span_singleton] at h1
    exact htf h1
  obtain ⟨hOX, -, hOπ⟩ := (h.dd.1 0).2 h.O h.hO
  obtain ⟨hOA, -⟩ := mem_spec_chartRing_and_one_mem_pullback h MM c hc e P hOX hOπ hO
  have hfO : c.f ∈ nonUnitsIn h.O := by
    have h1 : c.f ∈ spanIn h.O {c.f} := Submodule.subset_span rfl
    rw [← hc.divO h.O hOA] at h1
    exact h1.2 h.O h.hO le_rfl
  have hnotO : ¬ RV ≤ h.O := fun hle => hfO.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mono hle hfU)
  have hJJ1 : (1 : K) ∈ JJ RV := by
    rw [hy.jj RV (hc.inWa hRV) (hc.off RV hRV)]
    exact ⟨RV.one_mem, fun hle => absurd hle hnotO⟩
  have hD1 : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) RV := by
    rw [hc.divO RV hRV]
    refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.2 ⟨c.f⁻¹, hfU.2.2, ?_⟩
    field_simp [hfU.2.1]
  have hK1 : (1 : K) ∈ powAddDivisorIdeal JJ (h.D 0) e RV := Submodule.subset_span (Or.inr hD1)
  have h1J : (1 : K) ∈ idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) RV :=
    Submodule.subset_span ⟨1, hJJ1, 1, hK1, (one_mul 1).symm⟩
  have hRVWb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.mem_normalizedBlowup_of_one_mem hNb hvarA hJ'A hRV h1J
  have hVeq : RV = localizationAt (localizationAt (c.blowupChart e) P) q := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWbv hRVWb hVWb hVloc hdV
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.dominates_refl _)
  have hVA : localizationAt (localizationAt (c.blowupChart e) P) q ∈ spec c.A := hVeq ▸ hRV
  have hfsV : c.fs (σ j) ∈ nonUnitsIn (localizationAt (localizationAt (c.blowupChart e) P) q) := by
    rw [hfsEq (σ j), hkey, hqdef, Ideal.mem_span_singleton]
    exact dvd_mul_left _ _
  have hex : ∃ O ∈ h.D (σ j).succ \ {h.O}, localizationAt (localizationAt (c.blowupChart e) P) q ≤ O := by
    by_contra hn
    push Not at hn
    have h1 : (1 : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D (σ j).succ \ {h.O}) (localizationAt (localizationAt (c.blowupChart e) P) q) :=
      ⟨Subalgebra.one_mem _, fun O hO hle => absurd hle (hn O hO)⟩
    rw [hc.divs (σ j) _ hVA] at h1
    obtain ⟨r', hr', hr1⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionLocalChart.mem_spanIn_singleton_iff.1 h1
    have hfs0 : c.fs (σ j) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr1; exact one_ne_zero hr1
    refine hfsV.2 ⟨hfsV.1, hfs0, ?_⟩
    have : (c.fs (σ j))⁻¹ = r' := by
      field_simp
      rw [mul_comm]; exact hr1
    rw [this]; exact hr'
  obtain ⟨O, ⟨hOD, hOne⟩, hVO⟩ := hex
  have hfsO : c.fs (σ j) ∈ nonUnitsIn O := by
    have h2 : c.fs (σ j) ∈ spanIn (localizationAt (localizationAt (c.blowupChart e) P) q) {c.fs (σ j)} := Submodule.subset_span rfl
    rw [← hc.divs (σ j) _ hVA] at h2
    exact h2.2 O ⟨hOD, hOne⟩ hVO
  obtain ⟨j', hj'⟩ := exists_nonUnitsIn_inter_eq_spanIn_of_mem_divisors h MM c hc e P r s x y σ γ α b hy1 hreg hrsp hg hπ' hf hα1 (σ j) O hOD
    (hLocalizationLe.trans hVO) hOne
  have hjj : j' = j := by
    by_contra hne
    have hfsLm : c.fs (σ j) ∈ nonUnitsIn O ∩ (localizationAt (c.blowupChart e) P : Set K) := ⟨hfsO, hAL (hc.fsA (σ j))⟩
    rw [hj', ← hYK (σ j'), mem_spanIn_singleton_iff_dvd] at hfsLm
    obtain ⟨hm, hdv⟩ := hfsLm
    have hdv' : YL (σ j') ∣ (∏ l, xL l ^ b (σ j) l) * YL (σ j) := by
      have e1 : (⟨c.fs (σ j), hm⟩ : localizationAt (c.blowupChart e) P) = (∏ l, xL l ^ b (σ j) l) * YL (σ j) :=
        Subtype.ext (hfsEq (σ j))
      rw [← e1]; exact hdv
    have hpt' : Prime (YL (σ j')) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (by
      have := irreducible_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.natAdd r j')); simpa using this)
    have hjs' := j'.isLt
    rcases hpt'.dvd_or_dvd hdv' with h1 | h1
    · obtain ⟨l, -, hl⟩ := (hpt'.dvd_finsetProd_iff _).1 h1
      have := not_dvd_of_independentInCotangent _ hind (i := Fin.castAdd 1 (Fin.natAdd r j')) (k := Fin.castAdd 1 (Fin.castAdd s l))
        (by simp [Fin.ext_iff]; omega)
      exact this (by simpa using hpt'.dvd_of_dvd_pow hl)
    · have hne' : (j' : ℕ) ≠ j := fun h0 => hne (Fin.ext h0)
      have := not_dvd_of_independentInCotangent _ hind (i := Fin.castAdd 1 (Fin.natAdd r j')) (k := Fin.castAdd 1 (Fin.natAdd r j))
        (by simp [Fin.ext_iff]; omega)
      exact this (by simpa using h1)
  subst hjj
  exact ⟨O, hOD, hLocalizationLe.trans hVO, hj'⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
