import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularDescentAlongFlat
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CotangentCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace RegularLocalization

open IsLocalRing

def LocalizationAtPrimeIsRegular : Prop := ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A] (q : Ideal A) [q.IsPrime],
  IsRegularLocalRing (Localization.AtPrime q)

theorem localizationAtPrimeIsRegular : LocalizationAtPrimeIsRegular.{u} := fun A _ _ q _ =>
  (AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing A).isRegularLocalRing_localization q

theorem exists_finite_eq_span_union_of_ofList_le {R : Type*} [CommRing R] (I : Ideal R) (xs : List R) (hJ : Ideal.ofList xs ≤ I)
    (hfg : I.FG) : ∃ T : Set R, T.Finite ∧ T.ncard ≤ (I.map (Ideal.Quotient.mk (Ideal.ofList xs))).spanFinrank ∧
      I = Ideal.span (T ∪ {r | r ∈ xs}) := by
  classical
  set J := Ideal.ofList xs
  have hfg' : (I.map (Ideal.Quotient.mk J)).FG := hfg.map _
  set G := (I.map (Ideal.Quotient.mk J)).generators
  have hG : Ideal.span G = I.map (Ideal.Quotient.mk J) := (I.map _).span_generators
  have hGf : G.Finite := Submodule.FG.finite_generators hfg'
  set σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
  have hσ : ∀ g, Ideal.Quotient.mk J (σ g) = g := Function.surjInv_eq _
  refine ⟨σ '' G, hGf.image σ, ?_, ?_⟩
  · rw [← Submodule.FG.generators_ncard hfg']; exact Set.ncard_image_le hGf
  · rw [Ideal.span_union]
    apply le_antisymm
    · intro x hx
      have h1 : Ideal.Quotient.mk J x ∈ (Ideal.span (σ '' G)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_span, Set.image_image]
        simp only [hσ, Set.image_id']
        rw [hG]; exact Ideal.mem_map_of_mem _ hx
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker] at h1
      exact h1
    · refine sup_le ?_ hJ
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have : Ideal.Quotient.mk J (σ g) ∈ I.map (Ideal.Quotient.mk J) := by
        rw [hσ, ← hG]; exact Ideal.subset_span hg
      exact (Ideal.mem_quotient_iff_mem hJ).1 this

theorem isRegularLocalRing_of_isRegular_quotient {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] (xs : List L)
    (hreg : RingTheory.Sequence.IsRegular L xs) (hQ : IsRegularLocalRing (L ⧸ Ideal.ofList xs)) :
    IsRegularLocalRing L := by
  have hJt : Ideal.ofList xs ≠ ⊤ := fun h => (Ideal.Quotient.nontrivial_iff.1 inferInstance) h
  have hdL := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular xs hreg
  have hemb := PBasisCoefficients.spanFinrank_le_spanFinrank_map_add_length (maximalIdeal L) xs (le_maximalIdeal hJt)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hemb
  have hN := hQ.spanFinrank_maximalIdeal
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hdL, ← hN]; exact_mod_cast hemb

theorem linearIndependent_cotangent_of_krullDim_quotient {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {r : ℕ} (x : Fin r → L)
    (hL : IsRegularLocalRing L) (hQ : IsRegularLocalRing (L ⧸ Ideal.ofList (List.ofFn x)))
    (hdim : ringKrullDim (L ⧸ Ideal.ofList (List.ofFn x)) + r = ringKrullDim L) (hx : ∀ j, x j ∈ maximalIdeal L) :
    LinearIndependent (ResidueField L) (fun j => (maximalIdeal L).toCotangent ⟨x j, hx j⟩) := by
  classical
  set xs := List.ofFn x with hxs
  set m := maximalIdeal L with hm
  have hJt : Ideal.ofList xs ≠ ⊤ := fun h => (Ideal.Quotient.nontrivial_iff.1 inferInstance) h
  obtain ⟨T, hTf, hTc, hT⟩ := exists_finite_eq_span_union_of_ofList_le m xs (le_maximalIdeal hJt) m.fg_of_isNoetherianRing
  rw [hm, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at hTc
  set v : Fin r → CotangentSpace L := fun j => m.toCotangent ⟨x j, hx j⟩ with hv
  set sT : Set m := {y | (y : L) ∈ T}
  have hspan : Submodule.span (ResidueField L) (m.toCotangent '' (sT ∪ {y | (y : L) ∈ xs})) = ⊤ := by
    rw [CotangentSpace.span_image_eq_top_iff]
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype m)
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
    conv_rhs => rw [hT]
    congr 1
    ext y; constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hy
      have hym : y ∈ m := by rw [hT]; exact Ideal.subset_span hy
      exact ⟨⟨y, hym⟩, hy, rfl⟩
  have hsub : m.toCotangent '' (sT ∪ {y | (y : L) ∈ xs}) ⊆ (m.toCotangent '' sT) ∪ Set.range v := by
    rintro _ ⟨y, hy | hy, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · right
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 hy
      exact ⟨j, congrArg m.toCotangent (Subtype.ext hj)⟩
  have htop : (⊤ : Submodule (ResidueField L) (CotangentSpace L)) ≤
      Submodule.span _ (m.toCotangent '' sT) ⊔ Submodule.span _ (Set.range v) := by
    rw [← hspan, ← Submodule.span_union]; exact Submodule.span_mono hsub
  have hsTf : sT.Finite := hTf.preimage Subtype.val_injective.injOn
  have hfT : (m.toCotangent '' sT).Finite := hsTf.image _
  haveI := hfT.fintype
  have hc1 : Module.finrank (ResidueField L) (Submodule.span (ResidueField L) (m.toCotangent '' sT)) ≤ T.ncard := by
    refine (finrank_span_le_card _).trans ?_
    rw [← Set.ncard_eq_toFinset_card']
    refine (Set.ncard_image_le hsTf).trans ?_
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact hw) hTf
  have hV : Module.finrank (ResidueField L) (CotangentSpace L) ≤
      T.ncard + (Set.range v).finrank (ResidueField L) := by
    rw [← finrank_top (ResidueField L) (CotangentSpace L)]
    refine (Submodule.finrank_mono htop).trans ?_
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    exact Nat.add_le_add_right hc1 _
  have hN := hQ.spanFinrank_maximalIdeal
  have hLf := (IsRegularLocalRing.iff_finrank_cotangentSpace L).1 hL
  have heq : Module.finrank (ResidueField L) (CotangentSpace L) =
      (maximalIdeal (L ⧸ Ideal.ofList xs)).spanFinrank + r := by
    have h1 : ((Module.finrank (ResidueField L) (CotangentSpace L) : ℕ) : WithBot ℕ∞) =
        (((maximalIdeal (L ⧸ Ideal.ofList xs)).spanFinrank + r : ℕ) : WithBot ℕ∞) := by
      rw [hLf, ← hdim, ← hN]; push_cast; rfl
    exact_mod_cast h1
  have hle := finrank_range_le_card (R := ResidueField L) v
  rw [Fintype.card_fin] at hle
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  omega

theorem linearIndependent_cotangent_of_isRegular_quotient {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {r : ℕ} (x : Fin r → L)
    (hreg : RingTheory.Sequence.IsRegular L (List.ofFn x))
    (hQ : IsRegularLocalRing (L ⧸ Ideal.ofList (List.ofFn x))) (hx : ∀ j, x j ∈ maximalIdeal L) :
    LinearIndependent (ResidueField L) (fun j => (maximalIdeal L).toCotangent ⟨x j, hx j⟩) := by
  have hdL := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (List.ofFn x) hreg
  rw [List.length_ofFn] at hdL
  exact linearIndependent_cotangent_of_krullDim_quotient x (isRegularLocalRing_of_isRegular_quotient _ hreg hQ) hQ hdL hx

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem isRegular_and_isRegularLocalRing_quotient_of_mem (hK : KunzRegularity.{w} p) (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] (l : List (Fin n))
    (hl : l.Nodup) (hpz : (p : S) ∈ z) (hlz : ∀ i ∈ l, C.coord i ∈ z) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime z)
        (((p : S) :: l.map C.coord).map (algebraMap S (Localization.AtPrime z))) ∧
      IsRegularLocalRing (Localization.AtPrime z ⧸
        Ideal.ofList (((p : S) :: l.map C.coord).map (algebraMap S (Localization.AtPrime z)))) := by
  classical
  have := C.noeth
  set L := Localization.AtPrime z
  have hmem : ∀ r ∈ (p : S) :: l.map C.coord, r ∈ z := by
    intro r hr
    simp only [List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩
    · exact hpz
    · exact hlz i hi
  refine ⟨(PBasisCoefficients.isWeaklyRegular_cons_map_coord_of_nodup C l hl).isRegular_of_isLocalization_of_mem L z hmem, ?_⟩
  have hpx : PBasisCoefficients.primeCoordinateIdeal C l.toFinset ≤ z := by
    refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 hpz) ?_
    rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hlz i (List.mem_toFinset.1 hi)
  have hq : Ideal.ofList (((p : S) :: l.map C.coord).map (algebraMap S L)) =
      (PBasisCoefficients.primeCoordinateIdeal C l.toFinset).map (algebraMap S L) := by
    rw [← Ideal.map_ofList, PBasisCoefficients.ofList_cons_map_coord_eq_primeCoordinateIdeal]
  have : (z.map (Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C l.toFinset))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hpx)
  have h3 := PBasisCoefficients.isRegularLocalRing_localization_quotient_primeCoordinateIdeal hK C l.toFinset (z.map (Ideal.Quotient.mk (PBasisCoefficients.primeCoordinateIdeal C l.toFinset)))
  rw [hq]; exact (PBasisCoefficients.isRegularLocalRing_localization_quotient_iff (PBasisCoefficients.primeCoordinateIdeal C l.toFinset) z hpx).2 h3

theorem isRegularLocalRing_atPrime_of_natCast_mem (hK : KunzRegularity.{w} p) (C : StrictLogChart p n S) (z : Ideal S) [z.IsPrime] (hpz : (p : S) ∈ z) :
    IsRegularLocalRing (Localization.AtPrime z) := by
  have := C.noeth
  obtain ⟨h1, h2⟩ := isRegular_and_isRegularLocalRing_quotient_of_mem hK C z [] List.nodup_nil hpz (by simp)
  exact isRegularLocalRing_of_isRegular_quotient _ h1 h2

theorem natCast_mem_of_isMaximal (C : StrictLogChart p n S) (M : Ideal S) [hM : M.IsMaximal] : (p : S) ∈ M := by
  have := C.complete
  have h := IsAdicComplete.le_jacobson_bot (I := Ideal.span {(p : S), ∏ i, C.τ (MvPolynomial.X i) ^ C.α i}) (R := S)
  have hp : (p : S) ∈ (⊥ : Ideal S).jacobson := h (Ideal.subset_span (Set.mem_insert _ _))
  exact (sInf_le (⟨bot_le, hM⟩ : (⊥ : Ideal S) ≤ M ∧ M.IsMaximal) : (⊥ : Ideal S).jacobson ≤ M) hp

theorem localizationIsRegular_of_localizationAtPrimeIsRegular (hS : LocalizationAtPrimeIsRegular.{w}) (hK : KunzRegularity.{w} p) : ChartDistance.LocalizationIsRegular p n S := by
  intro C z _
  have := C.noeth
  obtain ⟨M, hM, hzM⟩ := Ideal.exists_le_maximal z (Ideal.IsPrime.ne_top inferInstance)
  have hRM : IsRegularLocalRing (Localization.AtPrime M) := isRegularLocalRing_atPrime_of_natCast_mem hK C M (natCast_mem_of_isMaximal C M)
  have hd : Disjoint (M.primeCompl : Set S) z := by
    rw [Set.disjoint_left]; intro a ha haz; exact ha (hzM haz)
  haveI hq : (z.map (algebraMap S (Localization.AtPrime M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl _ z inferInstance hd
  have hcomap : (z.map (algebraMap S (Localization.AtPrime M))).comap (algebraMap S (Localization.AtPrime M)) = z :=
    IsLocalization.under_map_of_isPrime_disjoint M.primeCompl (Localization.AtPrime M) inferInstance hd
  have h1 := hS (Localization.AtPrime M) (z.map (algebraMap S (Localization.AtPrime M)))
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M.primeCompl
    (z.map (algebraMap S (Localization.AtPrime M)))
  have h2 := IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm
  have key : ∀ (J : Ideal S) [J.IsPrime], J = z → IsRegularLocalRing (Localization.AtPrime J) →
      IsRegularLocalRing (Localization.AtPrime z) := by
    rintro J _ rfl h; exact h
  exact key _ hcomap h2

theorem localizationIsRegular_of_kunzRegularity (hK : KunzRegularity.{w} p) : ChartDistance.LocalizationIsRegular p n S := localizationIsRegular_of_localizationAtPrimeIsRegular localizationAtPrimeIsRegular hK

theorem cotangentLinearIndependentOfCoordsMem_of_kunzRegularity (hK : KunzRegularity.{w} p) : ChartDistance.CotangentLinearIndependentOfCoordsMem p n S := by
  intro C z _ k e he hp ht
  have := C.noeth
  set L := Localization.AtPrime z
  set f : Fin (k + 1) → S := Fin.cases (p : S) (fun j => C.coord (e j)) with hf
  have hfz : ∀ j, f j ∈ z := by
    intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simpa [f] using hp
    · simpa [f] using ht j'
  have hmem : ∀ j, algebraMap S L (f j) ∈ maximalIdeal L := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L z _).2 (hfz j)
  obtain ⟨h1, h2⟩ := isRegular_and_isRegularLocalRing_quotient_of_mem hK C z (List.ofFn e) (List.nodup_ofFn.2 he) hp (by
    intro i hi; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi; exact ht j)
  have hlist : ((p : S) :: (List.ofFn e).map C.coord).map (algebraMap S L) =
      List.ofFn (fun j => algebraMap S L (f j)) := by
    simp [f, List.ofFn_succ, List.map_ofFn, Function.comp_def]
  rw [hlist] at h1 h2
  exact ⟨hmem, linearIndependent_cotangent_of_isRegular_quotient _ h1 h2 hmem⟩

end

end RegularLocalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
