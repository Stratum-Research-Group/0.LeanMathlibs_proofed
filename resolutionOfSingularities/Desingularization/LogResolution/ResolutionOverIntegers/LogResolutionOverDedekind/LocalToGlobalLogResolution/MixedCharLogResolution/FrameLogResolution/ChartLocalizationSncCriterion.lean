import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryAtLocalizationOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

theorem exists_ringEquiv_localization_localizationAt {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (B : Subalgebra k K) (P : Ideal B)
    [hP : P.IsPrime] : ∃ E : Localization.AtPrime P ≃+* localizationAt B P,
      ∀ b : B, ((E (algebraMap B _ b) : localizationAt B P) : K) = b := by
  have hBL : B ≤ localizationAt B P := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  let _ : Algebra B (localizationAt B P) := (Subalgebra.inclusion hBL).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt B P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP hBL
  refine ⟨(IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (localizationAt B P)).toRingEquiv,
    fun b => ?_⟩
  have hc := (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (localizationAt B P)).commutes b
  exact congrArg Subtype.val hc

theorem independentInCotangent_append_of_isUnit_mul_add {A : Type u} [CommRing A] [IsRegularLocalRing A] {r s : ℕ} (X : Fin r → A) (z Y : Fin s → A)
    (u : A) (η a : Fin s → A) (hη : ∀ j, IsUnit (η j)) (hY : ∀ j, Y j = η j * z j + a j * u)
    (h : IsPartOfRegularSystemOfParameters A (Fin.append (Fin.append X z) (fun _ : Fin 1 => u))) :
    IndependentInCotangent (Fin.append (Fin.append X Y) (fun _ : Fin 1 => u)) := by
  refine independentInCotangent_of_unit_mul_add_mul _ _ (Fin.natAdd (r + s) 0) (Fin.append (Fin.append (fun _ => 1) η) (fun _ => 1))
    (Fin.append (Fin.append (fun _ => 0) a) (fun _ => 0)) (fun i => ?_) (by simp) (by simp) (fun i => ?_)
    (independentInCotangent_of_isPartOfRegularSystemOfParameters _ h)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simpa using hη j
    · simp
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp
      · simpa using hY j
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simp

theorem sncAtLocalizationOfChart_of_boundaryAtLocalizationOfChart (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hB : BoundaryAtLocalizationOfChart.{u} p) : SncAtLocalizationOfChart.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P hP hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  obtain ⟨hbd, hsub⟩ :=
    hB K h j0 MM JJ hy c hc e P hu hπ hW hO hZ r s x y σ γ α b hy1 hα1 hreg hrsp hg hπ' hf
  refine ⟨?_, hsub⟩
  obtain ⟨E, hE⟩ := exists_ringEquiv_localization_localizationAt (c.blowupChart e) P
  have : IsRegularLocalRing (localizationAt (c.blowupChart e) P) := IsRegularLocalRing.of_ringEquiv E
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
  let α' : Fin (r + s + 1) → ℕ := Fin.append (Fin.append α (fun _ => 1)) (fun _ => 1)
  have hα' : ∀ l, 1 ≤ α' l := fun l => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [α'] using hα1 j
      · simp [α']
    · simp [α']
  let ψ : Localization.AtPrime P →+* K := (localizationAt (c.blowupChart e) P).val.toRingHom.comp E.toRingHom
  have hψ : ∀ t : c.blowupChart e, ψ (algebraMap _ _ t) = t := hE
  have hψp : ∀ t : c.fractionChart, ψ (blowupStalkImage (c.fractionChart_le_blowupChart e) P t) = (t : K) := fun t => hψ _
  have hψinj : Function.Injective ψ := Subtype.val_injective.comp E.injective
  have hX0 : ∀ l, X' l ≠ 0 := fun l => by
    have h0 := ne_zero_of_independentInCotangent _ hind (Fin.castAdd 1 (Fin.castAdd s l))
    rw [hz'] at h0
    simpa using h0
  have hxK : ∀ l, ((x l : c.fractionChart) : K) ≠ 0 := fun l h0 =>
    hX0 l (hψinj (by rw [map_zero, hX', hψp]; exact h0))
  obtain ⟨w, hw⟩ := (Ideal.span_singleton_eq_span_singleton).1 hπ'
  have hYK : ∀ i, ψ (Y i) = c.fs i / ∏ l, ((x l : c.fractionChart) : K) ^ b i l := by
    intro i
    have h1 := congrArg ψ (hfY i)
    rw [map_mul, map_prod] at h1
    simp only [map_pow, hψp] at h1
    rw [eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hxK l)), h1, mul_comm]
  have hprod : ∏ i, z' i ^ α' i = (∏ l, X' l ^ α l) * (∏ j, Y (σ j)) * u' := by
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    simp [z', α']
  have hgen : ((∏ i, E (z' i) ^ α' i : localizationAt (c.blowupChart e) P) : K) =
      (c.π₀ * (c.f / c.g ^ e) * ∏ j : Fin s, (c.fs (σ j) / ∏ l, ((x l : c.fractionChart) : K) ^ b (σ j) l)) *
        ((E w : localizationAt (c.blowupChart e) P) : K) := by
    have h1 : ((∏ i, E (z' i) ^ α' i : localizationAt (c.blowupChart e) P) : K) = ψ (∏ i, z' i ^ α' i) := by
      simp [ψ]
    have h2 : ψ u' = c.f / c.g ^ e := hψ (c.quotientCoordinate e)
    have h3 := congrArg ψ hw
    rw [map_mul, hψp] at h3
    rw [h1, hprod, map_mul, map_mul, ← h3, h2, map_prod]
    simp only [hYK]
    change _ = _ * ψ w
    ring
  have hbwd := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.isStrictNormalCrossingsPrincipal_of_regular_monomial (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) (localizationAt (c.blowupChart e) P) (r + s + 1)
    (fun i => E (z' i)) α' (isPartOfRegularSystemOfParameters_of_independentInCotangent _ hind') hα'
    (by rw [hbd, hgen, spanIn_singleton_mul_unit _ _ _ ((w.isUnit).map E)]; rfl)
  exact hbwd.1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncAtChartLocalization

end
