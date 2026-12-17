import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentLinearIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open IsLocalRing

universe w

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.isPrime_map_span_natCast_coord (p : ℕ) [Fact p.Prime] (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LocalizationIsRegular p n S) (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S)
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] (i : Fin n)
    (hp : (p : S) ∈ Q) (ht : C.coord i ∈ Q) :
    ((Ideal.span {(p : S), C.coord i}).map (algebraMap S (Localization.AtPrime Q))).IsPrime := by
  have : IsRegularLocalRing (Localization.AtPrime Q) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates.isRegularLocalRing_localization hR C Q
  obtain ⟨hy, hli⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates.linearIndependent_toCotangent_natCast_coord p hIL C Q (k := 1) (fun _ => i) (fun a b _ => Subsingleton.elim a b) hp
    (fun _ => ht)
  obtain ⟨_, hreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent _ hy hli
  haveI := hreg
  have hd := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain
    (Localization.AtPrime Q ⧸ Ideal.span (Set.range (fun j => algebraMap S (Localization.AtPrime Q)
      ((Fin.cases (p : S) (fun _ : Fin 1 => C.coord i) : Fin (1 + 1) → S) j))))
  have e : Ideal.span (Set.range (fun j => algebraMap S (Localization.AtPrime Q)
      ((Fin.cases (p : S) (fun _ : Fin 1 => C.coord i) : Fin (1 + 1) → S) j))) =
      (Ideal.span {(p : S), C.coord i}).map (algebraMap S (Localization.AtPrime Q)) := by
    rw [Ideal.map_span]
    congr 1
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.cases ⟨_, Or.inl rfl, rfl⟩ (fun j => ⟨_, Or.inr rfl, rfl⟩) j
    · rintro ⟨z, hz | hz, rfl⟩
      · exact ⟨0, by simp [hz]⟩
      · exact ⟨1, by subst hz; rfl⟩
  rw [← e]
  exact (Ideal.Quotient.isDomain_iff_prime _).1 hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_prod_coord_pow_eq_coord_mul_of_exponent_ne_zero {p : ℕ} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {i : Fin n} (hα : C.α i ≠ 0) : ∃ w, ∏ j, C.coord j ^ C.α j = C.coord i * w := by
  have h1 : C.coord i ^ C.α i ∣ ∏ j, C.coord j ^ C.α j :=
    Finset.dvd_prod_of_mem (fun j => C.coord j ^ C.α j) (Finset.mem_univ i)
  have h2 : C.coord i ∣ C.coord i ^ C.α i := dvd_pow_self _ hα
  exact h2.trans h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_natCast_eq_definingEquation_add_coord_mul (p : ℕ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {i : Fin n} (hα : C.α i ≠ 0) : ∃ w, (p : S) = C.definingEquation p + C.coord i * w := by
  obtain ⟨w, hw⟩ := exists_prod_coord_pow_eq_coord_mul_of_exponent_ne_zero C hα
  exact ⟨w * C.g, by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.definingEquation, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, hw]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.definingEquation_mem_span_natCast_coord (p : ℕ) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {i : Fin n} (hα : C.α i ≠ 0) :
    C.definingEquation p ∈ Ideal.span {(p : S), C.coord i} := by
  obtain ⟨w, hw⟩ := exists_natCast_eq_definingEquation_add_coord_mul p C hα
  have : C.definingEquation p = (p : S) - C.coord i * w := by rw [hw]; ring
  rw [this]
  exact sub_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.exists_not_mem_mul_mem_span_or_of_mul_mul_mem (p : ℕ) [Fact p.Prime] (hR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LocalizationIsRegular p n S) (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S)
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] (i : Fin n)
    (hp : (p : S) ∈ Q) (ht : C.coord i ∈ Q) {μ α β : S} (hμ : μ ∉ Q)
    (h : μ * α * β ∈ Ideal.span {(p : S), C.coord i}) :
    (∃ μ', μ' ∉ Q ∧ μ' * α ∈ Ideal.span {(p : S), C.coord i}) ∨
      (∃ μ', μ' ∉ Q ∧ μ' * β ∈ Ideal.span {(p : S), C.coord i}) := by
  set I := Ideal.span {(p : S), C.coord i} with hI
  set L := Localization.AtPrime Q
  have hP := isPrime_map_span_natCast_coord p hR hIL C Q i hp ht
  have hm := Ideal.mem_map_of_mem (algebraMap S L) h
  have hu : IsUnit (algebraMap S L μ) := IsLocalization.map_units L (⟨μ, hμ⟩ : Q.primeCompl)
  rw [map_mul, map_mul, mul_assoc, Ideal.unit_mul_mem_iff_mem _ hu] at hm
  have back : ∀ z : S, algebraMap S L z ∈ I.map (algebraMap S L) → ∃ μ', μ' ∉ Q ∧ μ' * z ∈ I := by
    intro z hz
    obtain ⟨⟨y, m⟩, hym⟩ := (IsLocalization.mem_map_algebraMap_iff Q.primeCompl L).1 hz
    simp only at hym
    rw [← map_mul] at hym
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) hym
    refine ⟨c * m, ?_, ?_⟩
    · exact (Q.primeCompl.mul_mem c.2 m.2 : ((c : S) * m) ∈ Q.primeCompl)
    · have : (c : S) * m * z = c * y := by rw [← hc]; ring
      rw [this]; exact I.mul_mem_left _ y.2
  rcases hP.mem_or_mem hm with h1 | h1
  · exact Or.inl (back α h1)
  · exact Or.inr (back β h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals.coord_not_mem_span_definingEquation (p : ℕ) [Fact p.Prime] (hIL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.CotangentLinearIndependentOfCoordsMem p n S)
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Q : Ideal S) [Q.IsPrime] {i : Fin n}
    (hα : C.α i ≠ 0) (hF : C.definingEquation p ∈ Q) (ht : C.coord i ∈ Q) : C.coord i ∉ Ideal.span {C.definingEquation p} := by
  intro hmem
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hmem
  obtain ⟨w, hw⟩ := exists_natCast_eq_definingEquation_add_coord_mul p C hα
  have hpa : (p : S) = (1 + a * w) * C.definingEquation p := by rw [hw, ← ha]; ring
  have hp : (p : S) ∈ Q := by rw [hpa]; exact Q.mul_mem_left _ hF
  set L := Localization.AtPrime Q
  obtain ⟨hy, hli⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates.linearIndependent_toCotangent_natCast_coord p hIL C Q (k := 1) (fun _ => i) (fun a b _ => Subsingleton.elim a b) hp
    (fun _ => ht)
  have hFm : algebraMap S L (C.definingEquation p) ∈ maximalIdeal L := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hF
  set F := (maximalIdeal L).toCotangent ⟨_, hFm⟩
  set v := fun j => (maximalIdeal L).toCotangent ⟨_, hy j⟩
  have hv0 : v 0 = algebraMap L (ResidueField L) (algebraMap S L (1 + a * w)) • F := by
    rw [algebraMap_smul, ← map_smul]
    show (maximalIdeal L).toCotangent _ = _
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul]
    change algebraMap S L (p : S) = _
    rw [← map_mul, ← hpa]
  have hv1 : v 1 = algebraMap L (ResidueField L) (algebraMap S L a) • F := by
    rw [algebraMap_smul, ← map_smul]
    show (maximalIdeal L).toCotangent _ = _
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_smul, smul_eq_mul]
    change algebraMap S L (C.coord i) = _
    rw [← map_mul, ha]
  set a' := algebraMap L (ResidueField L) (algebraMap S L (1 + a * w))
  set b' := algebraMap L (ResidueField L) (algebraMap S L a)
  have key := Fintype.linearIndependent_iff.1 hli
  have h1 := key ![b', -a'] (by
    rw [Fin.sum_univ_two]
    change b' • v 0 + -a' • v 1 = 0
    rw [hv0, hv1, smul_smul, smul_smul, ← add_smul, show b' * a' + -a' * b' = 0 by ring, zero_smul])
  have ha0 : a' = 0 := by simpa using h1 1
  have h2 := key ![1, 0] (by
    rw [Fin.sum_univ_two]
    change (1 : ResidueField L) • v 0 + (0 : ResidueField L) • v 1 = 0
    rw [hv0, ha0]; simp)
  simpa using h2 0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartPrimeIdeals
