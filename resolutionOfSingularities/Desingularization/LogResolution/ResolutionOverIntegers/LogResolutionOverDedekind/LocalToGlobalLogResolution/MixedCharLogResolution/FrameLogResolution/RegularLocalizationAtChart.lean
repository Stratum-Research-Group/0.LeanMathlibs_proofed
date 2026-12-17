import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedDivisorIdealAtChartPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AuslanderBuchsbaum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

section
variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem irreducible_of_independentInCotangent {n : ℕ} (z : Fin n → R) (hz : IndependentInCotangent z) (i : Fin n) : Irreducible (z i) := by
  classical
  refine ⟨fun hu => (maximalIdeal.isMaximal R).ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hz.1 i) hu), ?_⟩
  intro a b hab
  by_contra hc
  push Not at hc
  have ha : a ∈ maximalIdeal R := (mem_maximalIdeal _).2 hc.1
  have hb : b ∈ maximalIdeal R := (mem_maximalIdeal _).2 hc.2
  have hm : z i ∈ maximalIdeal R ^ 2 := by rw [hab, sq]; exact Ideal.mul_mem_mul ha hb
  have := hz.2 (Pi.single i 1) (by simpa [Pi.single_apply] using hm) i
  simp only [Pi.single_eq_same] at this
  exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem not_dvd_apply_succ_of_independentInCotangent {n : ℕ} (z : Fin (n + 1) → R) (hz : IndependentInCotangent z) (j : Fin n) :
    ¬ z 0 ∣ z j.succ := by
  classical
  rintro ⟨c, hc⟩
  have h0 : ∑ i, (Pi.single j.succ 1 - Pi.single 0 c : Fin (n + 1) → R) i * z i ∈ maximalIdeal R ^ 2 := by
    have : ∑ i, (Pi.single j.succ 1 - Pi.single 0 c : Fin (n + 1) → R) i * z i = 0 := by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hc]; ring
    rw [this]; exact Ideal.zero_mem _
  have := hz.2 _ h0 j.succ
  simp [Fin.succ_ne_zero] at this

theorem prod_dvd_of_independentInCotangent [IsDomain R] [UniqueFactorizationMonoid R] :
    ∀ {n : ℕ} (z : Fin n → R), IndependentInCotangent z → ∀ f : R, (∀ i, z i ∣ f) → (∏ i, z i) ∣ f
  | 0, z, _, f, _ => by simp
  | n + 1, z, hz, f, hf => by
    rw [Fin.prod_univ_succ]
    have htail := independentInCotangent_comp_injective z hz Fin.succ (Fin.succ_injective n)
    obtain ⟨t, ht⟩ := prod_dvd_of_independentInCotangent (fun j => z j.succ) htail f (fun j => hf j.succ)
    have hpr : Prime (z 0) := UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_of_independentInCotangent z hz 0)
    have hnd : ¬ z 0 ∣ ∏ j : Fin n, z j.succ := by
      intro hd
      obtain ⟨j, -, hj⟩ := (hpr.dvd_finsetProd_iff _).1 hd
      exact not_dvd_apply_succ_of_independentInCotangent z hz j hj
    have h0 : z 0 ∣ (∏ j : Fin n, z j.succ) * t := ht ▸ hf 0
    obtain ⟨t', rfl⟩ := (hpr.dvd_or_dvd h0).resolve_left hnd
    exact ⟨t', by rw [ht]; ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization


namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem isRegularLocalRing_localizationAt (B : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (P : Ideal B) [P.IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime P)) : IsRegularLocalRing (localizationAt B P) := by
  obtain ⟨E, -⟩ := exists_ringEquiv_localization_localizationAt B P
  exact IsRegularLocalRing.of_ringEquiv E

theorem exists_independentInCotangent_localizationAt {m : ℕ} (c : ChartDatum p K m) (hfsA : ∀ i, c.fs i ∈ c.A) (e : ℕ) (P : Ideal (c.blowupChart e)) [P.IsPrime]
    (r s : ℕ) (x : Fin r → c.fractionChart) (y : Fin m → c.fractionChart) (σ : Fin s ↪ Fin m) (b : Fin m → Fin r → ℕ)
    (hreg : IsRegularLocalRing (Localization.AtPrime P))
    (hrsp : IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l))
            (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e))))
    (hf : ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧
        blowupStalkImage (c.fractionChart_le_blowupChart e) P (⟨c.fs i, c.chartRing_le_fractionChart (hfsA i)⟩ : c.fractionChart) =
          (∏ l, blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) ∈ Ideal.span {algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e)})
    [IsRegularLocalRing (localizationAt (c.blowupChart e) P)] :
    ∃ zL : Fin (s + 1) → localizationAt (c.blowupChart e) P, IndependentInCotangent zL ∧
      (∀ j : Fin s, (zL (Fin.castSucc j) : K) = c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l) ∧
      (zL (Fin.last s) : K) = c.f / c.g ^ e := by
  obtain ⟨E, hE⟩ := exists_ringEquiv_localization_localizationAt (c.blowupChart e) P
  choose Y η hη hfY hYy using hf
  have hYa : ∀ i, ∃ a, Y i = η i * blowupStalkImage (c.fractionChart_le_blowupChart e) P (y i) +
      a * algebraMap _ (Localization.AtPrime P) (c.quotientCoordinate e) := by
    intro i
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hYy i)
    exact ⟨a, by rw [ha]; ring⟩
  choose a ha using hYa
  set X' : Fin r → Localization.AtPrime P := fun l => blowupStalkImage (c.fractionChart_le_blowupChart e) P (x l) with hX'
  set u' := algebraMap (c.blowupChart e) (Localization.AtPrime P) (c.quotientCoordinate e) with hu'
  have hind := independentInCotangent_append_of_isUnit_mul_add X' (fun j => blowupStalkImage (c.fractionChart_le_blowupChart e) P (y (σ j))) (fun j => Y (σ j)) u'
    (fun j => η (σ j)) (fun j => a (σ j)) (fun j => hη _) (fun j => ha _) hrsp
  set z' := Fin.append (Fin.append X' (fun j => Y (σ j))) (fun _ : Fin 1 => u') with hz'
  have hind' := independentInCotangent_map_ringEquiv E _ hind
  let ψ : Localization.AtPrime P →+* K := (localizationAt (c.blowupChart e) P).val.toRingHom.comp E.toRingHom
  have hψ : ∀ t : c.blowupChart e, ψ (algebraMap _ _ t) = t := hE
  have hψp : ∀ t : c.fractionChart, ψ (blowupStalkImage (c.fractionChart_le_blowupChart e) P t) = (t : K) := fun t => hψ _
  have hψinj : Function.Injective ψ := Subtype.val_injective.comp E.injective
  have hX0 : ∀ l, X' l ≠ 0 := fun l => by
    have := ne_zero_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.castAdd s l))
    rw [hz'] at this
    simpa using this
  have hxK : ∀ l, ((x l : c.fractionChart) : K) ≠ 0 := fun l h0 =>
    hX0 l (hψinj (by rw [map_zero, hX', hψp]; exact h0))
  have hYK : ∀ i, ψ (Y i) = c.fs i / ∏ l, ((x l : c.fractionChart) : K) ^ b i l := by
    intro i
    have h1 := congrArg ψ (hfY i)
    rw [map_mul, map_prod] at h1
    simp only [map_pow, hψp] at h1
    rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hxK l)), h1, mul_comm]
  let ι : Fin (s + 1) → Fin (r + s + 1) := fun k =>
    Fin.lastCases (Fin.natAdd (r + s) (0 : Fin 1)) (fun j => Fin.castAdd 1 (Fin.natAdd r j)) k
  have hι : Function.Injective ι := by
    intro k1 k2 h12
    induction k1 using Fin.lastCases with
    | last =>
      induction k2 using Fin.lastCases with
      | last => rfl
      | cast j2 =>
        have := j2.isLt
        simp [ι, Fin.ext_iff] at h12
        omega
    | cast j1 =>
      induction k2 using Fin.lastCases with
      | last =>
        have := j1.isLt
        simp [ι, Fin.ext_iff] at h12
        omega
      | cast j2 =>
        simp [ι, Fin.ext_iff] at h12
        exact congrArg _ (Fin.ext h12)
  refine ⟨fun k => E (z' (ι k)), independentInCotangent_comp_injective _ hind' ι hι, fun j => ?_, ?_⟩
  · simp only [ι, Fin.lastCases_castSucc, hz', Fin.append_left, Fin.append_right]
    exact hYK (σ j)
  · simp only [ι, Fin.lastCases_last, hz', Fin.append_right]
    exact hψ (c.quotientCoordinate e)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
