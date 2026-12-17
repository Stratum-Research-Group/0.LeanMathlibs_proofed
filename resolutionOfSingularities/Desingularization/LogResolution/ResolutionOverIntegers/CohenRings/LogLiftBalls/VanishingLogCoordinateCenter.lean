import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialExpansionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentLinearIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StratumMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.QuasiRegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def centerIdeal (V : PerfectCompleteValuation p O) {S : Type w} [CommRing S] (j : S →+* WittVector p O) : Ideal S :=
  letI := UntiltLocalRing.isLocalRing V
  Ideal.comap ((WittVector.constantCoeff : WittVector p O →+* O).comp j) (maximalIdeal O)

theorem mem_centerIdeal_iff (V : PerfectCompleteValuation p O) {S : Type w} [CommRing S] (j : S →+* WittVector p O) (t : S) :
    t ∈ centerIdeal V j ↔ V.v (WittVector.constantCoeff (j t)) < 1 := by
  let _ := UntiltLocalRing.isLocalRing V
  rw [centerIdeal, Ideal.mem_comap, RingHom.comp_apply, IsLocalRing.mem_maximalIdeal,
    UntiltLocalRing.mem_nonunits_iff_v_lt_one V]

instance instIsPrimeCenterIdeal (V : PerfectCompleteValuation p O) {S : Type w} [CommRing S] (j : S →+* WittVector p O) :
    (centerIdeal V j).IsPrime := by
  let _ := UntiltLocalRing.isLocalRing V
  unfold centerIdeal
  exact Ideal.comap_isPrime _ _

variable {n : ℕ} {S : Type w} [CommRing S]

theorem natCast_mem_centerIdeal (V : PerfectCompleteValuation p O) (j : S →+* WittVector p O) : (p : S) ∈ centerIdeal V j := by
  rw [mem_centerIdeal_iff, map_natCast, map_natCast, CharP.cast_eq_zero, map_zero]
  exact zero_lt_one

theorem coord_mem_centerIdeal_of_mem_vanishingLogCoordinates (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : IsLift V C j τ₀) {i : Fin n} (hi : i ∈ vanishingLogCoordinates V C τ₀) : C.coord i ∈ centerIdeal V j := by
  obtain ⟨hix, hv⟩ := Finset.mem_filter.mp hi
  obtain ⟨W, -, hW⟩ := hL.1 i hix
  rw [mem_centerIdeal_iff, hW, map_mul, map_mul]
  have h1 : V.v (WittVector.constantCoeff (WittVector.teichmuller p (τ₀ i))) = V.v (τ₀ i) := by
    congr 1
  rw [h1]
  calc V.v (τ₀ i) * V.v (WittVector.constantCoeff W) ≤ V.v (τ₀ i) * 1 :=
        mul_le_mul_of_nonneg_left (V.le_one _) (zero_le)
    _ < 1 := by rw [mul_one]; exact hv

theorem exists_mem_vanishingLogCoordinates_exponent_ne_zero (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : IsLift V C j τ₀) :
    ∃ i0 ∈ vanishingLogCoordinates V C τ₀, C.α i0 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : V.v (∏ i, τ₀ i ^ C.α i) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hα : C.α i = 0
    · rw [hα, pow_zero, map_one]
    · have hix : i ∈ C.xs := by
        by_contra h; exact hα (C.α_zero i h)
      have : ¬ V.v (τ₀ i) < 1 := fun h => hα (hcon i (Finset.mem_filter.mpr ⟨hix, h⟩))
      rw [map_pow, le_antisymm (V.le_one _) (not_lt.mp this), one_pow]
  exact absurd hL.2.2 (by rw [h1]; exact lt_irrefl 1)

noncomputable def enumVanishingLogCoordinates (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) :
    Fin (vanishingLogCoordinates V C τ₀).card → Fin n :=
  fun q => ((vanishingLogCoordinates V C τ₀).equivFin.symm q : Fin n)

theorem enumVanishingLogCoordinates_injective (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) :
    Function.Injective (enumVanishingLogCoordinates V C τ₀) :=
  fun _ _ h => (vanishingLogCoordinates V C τ₀).equivFin.symm.injective (Subtype.ext h)

theorem enumVanishingLogCoordinates_mem (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) (q) :
    enumVanishingLogCoordinates V C τ₀ q ∈ vanishingLogCoordinates V C τ₀ :=
  ((vanishingLogCoordinates V C τ₀).equivFin.symm q).2

theorem exists_enumVanishingLogCoordinates_eq (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) {i : Fin n}
    (hi : i ∈ vanishingLogCoordinates V C τ₀) :
    ∃ q, enumVanishingLogCoordinates V C τ₀ q = i :=
  ⟨(vanishingLogCoordinates V C τ₀).equivFin ⟨i, hi⟩, by simp [enumVanishingLogCoordinates]⟩

theorem linearIndependent_finCases_sub_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ} (v : Fin (k + 1) → V)
    (hv : LinearIndependent K v) (c : K) (j0 : Fin k) :
    LinearIndependent K (Fin.cases (v 0 - c • v j0.succ) (fun j => v j.succ) : Fin (k + 1) → V) := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  set g' : Fin (k + 1) → K := fun i => g i - (if i = j0.succ then g 0 * c else 0) with hg'
  have hsum : ∑ i, g' i • v i = 0 := by
    simp only [hg', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Fin.sum_univ_succ] at hg ⊢
    simp only [Fin.cases_zero, Fin.cases_succ, smul_sub, smul_smul] at hg
    rw [← hg]
    abel
  have h0 := hv g' hsum
  have hg0 : g 0 = 0 := by
    have := h0 0
    simpa [hg', (Fin.succ_ne_zero j0).symm] using this
  intro i
  have := h0 i
  simp only [hg', hg0, zero_mul, ite_self, sub_zero] at this
  exact this

theorem toCotangent_mul {L : Type*} [CommRing L] [IsLocalRing L] (a h : L) (ha : a ∈ maximalIdeal L)
    (hah : a * h ∈ maximalIdeal L) :
    (maximalIdeal L).toCotangent ⟨a * h, hah⟩ =
      algebraMap L (ResidueField L) h • (maximalIdeal L).toCotangent ⟨a, ha⟩ := by
  have h1 : (⟨a * h, hah⟩ : maximalIdeal L) = h • (⟨a, ha⟩ : maximalIdeal L) :=
    Subtype.ext (by simp [mul_comm])
  rw [algebraMap_smul, h1, map_smul]

theorem toCotangent_sub {L : Type*} [CommRing L] [IsLocalRing L] (a b : L) (ha : a ∈ maximalIdeal L)
    (hb : b ∈ maximalIdeal L) (hab : a - b ∈ maximalIdeal L) :
    (maximalIdeal L).toCotangent ⟨a - b, hab⟩ =
      (maximalIdeal L).toCotangent ⟨a, ha⟩ - (maximalIdeal L).toCotangent ⟨b, hb⟩ := by
  have h1 : (⟨a - b, hab⟩ : maximalIdeal L) = (⟨a, ha⟩ : maximalIdeal L) - ⟨b, hb⟩ := Subtype.ext rfl
  rw [h1, map_sub]

theorem definingEquation_eq_sub_coord_mul (C : StrictLogChart p n S) {i0 : Fin n} (hα : C.α i0 ≠ 0) :
    C.definingEquation p = (p : S) - C.coord i0 * (C.coord i0 ^ (C.α i0 - 1) * (∏ i ∈ Finset.univ.erase i0, C.coord i ^ C.α i) * C.g) := by
  rw [StrictLogChart.definingEquation, StrictLogChart.monomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  congr 1
  have : C.α i0 = (C.α i0 - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hα)).symm
  conv_lhs => rw [this, pow_succ]
  ring

theorem linearIndependent_toCotangent_definingEquation_coord (V : PerfectCompleteValuation p O) (hI : CotangentLinearIndependentOfCoordsMem p n S) (C : StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : IsLift V C j τ₀)
    (hFF : C.definingEquation p ∈ centerIdeal V j) :
    ∃ hf : ∀ q, (Fin.cases (algebraMap S (Localization.AtPrime (centerIdeal V j)) (C.definingEquation p))
        (fun q => algebraMap S (Localization.AtPrime (centerIdeal V j)) (C.coord (enumVanishingLogCoordinates V C τ₀ q))) :
          Fin ((vanishingLogCoordinates V C τ₀).card + 1) → Localization.AtPrime (centerIdeal V j)) q ∈
            maximalIdeal (Localization.AtPrime (centerIdeal V j)),
      LinearIndependent (ResidueField (Localization.AtPrime (centerIdeal V j)))
        (fun q => (maximalIdeal (Localization.AtPrime (centerIdeal V j))).toCotangent ⟨_, hf q⟩) := by
  set z := centerIdeal V j
  set L := Localization.AtPrime z
  have hmemL : ∀ x ∈ z, algebraMap S L x ∈ maximalIdeal L := fun x hx => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
  have hf : ∀ q, (Fin.cases (algebraMap S L (C.definingEquation p)) (fun q => algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ q))) :
      Fin ((vanishingLogCoordinates V C τ₀).card + 1) → L) q ∈ maximalIdeal L := fun q => by
    refine Fin.cases ?_ (fun q => ?_) q
    · simpa using hmemL _ hFF
    · simpa using hmemL _ (coord_mem_centerIdeal_of_mem_vanishingLogCoordinates V C j τ₀ hL (enumVanishingLogCoordinates_mem V C τ₀ q))
  refine ⟨hf, ?_⟩
  obtain ⟨hy, hli⟩ := linearIndependent_toCotangent_natCast_coord p hI C z (enumVanishingLogCoordinates V C τ₀) (enumVanishingLogCoordinates_injective V C τ₀) (natCast_mem_centerIdeal V j)
    (fun q => coord_mem_centerIdeal_of_mem_vanishingLogCoordinates V C j τ₀ hL (enumVanishingLogCoordinates_mem V C τ₀ q))
  obtain ⟨i0, hi0, hα⟩ := exists_mem_vanishingLogCoordinates_exponent_ne_zero V C j τ₀ hL
  obtain ⟨j0, rfl⟩ := exists_enumVanishingLogCoordinates_eq V C τ₀ hi0
  set h := C.coord (enumVanishingLogCoordinates V C τ₀ j0) ^ (C.α (enumVanishingLogCoordinates V C τ₀ j0) - 1) *
    (∏ i ∈ Finset.univ.erase (enumVanishingLogCoordinates V C τ₀ j0), C.coord i ^ C.α i) * C.g with hh
  have hT := linearIndependent_finCases_sub_smul _ hli (algebraMap L (ResidueField L) (algebraMap S L h)) j0
  convert hT using 1
  funext q
  refine Fin.cases ?_ (fun q => ?_) q
  · simp only [Fin.cases_zero, Fin.cases_succ]
    have ha : algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ j0)) ∈ maximalIdeal L :=
      hmemL _ (coord_mem_centerIdeal_of_mem_vanishingLogCoordinates V C j τ₀ hL (enumVanishingLogCoordinates_mem V C τ₀ j0))
    have hah : algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ j0)) * algebraMap S L h ∈ maximalIdeal L :=
      Ideal.mul_mem_right _ _ ha
    have hp : algebraMap S L (p : S) ∈ maximalIdeal L := hmemL _ (natCast_mem_centerIdeal V j)
    have e1 : algebraMap S L (C.definingEquation p) = algebraMap S L (p : S) -
        algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ j0)) * algebraMap S L h := by
      rw [definingEquation_eq_sub_coord_mul C hα, map_sub, map_mul]
    have e2 : (⟨algebraMap S L (C.definingEquation p), hf 0⟩ : maximalIdeal L) =
        ⟨algebraMap S L (p : S) - algebraMap S L (C.coord (enumVanishingLogCoordinates V C τ₀ j0)) * algebraMap S L h,
          e1 ▸ hf 0⟩ := Subtype.ext e1
    rw [e2, toCotangent_sub _ _ hp hah, toCotangent_mul _ _ ha hah]
  · rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.VanishingLogCoordinates
