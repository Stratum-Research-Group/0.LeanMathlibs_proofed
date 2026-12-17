import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisCoefficients
universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace PBasisCoefficients

open IsLocalRing

theorem exists_natCast_eq_of_nonneg_of_le {x : WithBot ℕ∞} {N : ℕ} (h0 : 0 ≤ x) (h : x ≤ N) : ∃ a : ℕ, x = a := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((N : ℕ∞) : WithBot ℕ∞) := by
        exact h
      exact ENat.natCast_ne_top N (top_le_iff.1 (WithBot.coe_le_coe.1 h'))
    | coe a => exact ⟨a, rfl⟩

theorem setOf_mem_eq_coe_toFinset {R : Type*} [DecidableEq R] (xs : List R) : {r | r ∈ xs} = (xs.toFinset : Set R) := by
  ext; simp

theorem spanFinrank_le_spanFinrank_map_add_length {R : Type*} [CommRing R] (I : Ideal R) (xs : List R) (hJ : Ideal.ofList xs ≤ I) :
    I.spanFinrank ≤ (I.map (Ideal.Quotient.mk (Ideal.ofList xs))).spanFinrank + xs.length := by
  classical
  set J := Ideal.ofList xs
  by_cases hfg : I.FG
  swap
  · rw [Submodule.spanFinrank_of_not_fg hfg]; exact Nat.zero_le _
  have hfg' : (I.map (Ideal.Quotient.mk J)).FG := hfg.map _
  set G := (I.map (Ideal.Quotient.mk J)).generators
  have hG : Ideal.span G = I.map (Ideal.Quotient.mk J) := (I.map _).span_generators
  have hGf : G.Finite := Submodule.FG.finite_generators hfg'
  set σ := Function.surjInv (Ideal.Quotient.mk_surjective (I := J))
  have hσ : ∀ g, Ideal.Quotient.mk J (σ g) = g := Function.surjInv_eq _
  have hI : I = Ideal.span (σ '' G ∪ {r | r ∈ xs}) := by
    rw [Ideal.span_union]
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
  conv_lhs => rw [hI]
  rw [setOf_mem_eq_coe_toFinset] at *
  refine (Submodule.spanFinrank_span_le_ncard_of_finite ((hGf.image σ).union (Finset.finite_toSet _))).trans ?_
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_coe_finset, ← Submodule.FG.generators_ncard hfg']
  exact add_le_add (Set.ncard_image_le hGf) (List.toFinset_card_le _)

theorem isRegularLocalRing_quotient_of_span_sup_eq_of_isRegular {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] (f p0 : L) (xs : List L)
    (hreg : RingTheory.Sequence.IsRegular L (p0 :: xs)) (hf : f ∈ maximalIdeal L)
    (hsup : Ideal.span {f} ⊔ Ideal.ofList xs = Ideal.ofList (p0 :: xs))
    (hQ : IsRegularLocalRing (L ⧸ Ideal.ofList (p0 :: xs))) :
    IsRegularLocalRing (L ⧸ Ideal.span {f}) ∧
      IsRegularLocalRing ((L ⧸ Ideal.span {f}) ⧸ Ideal.ofList (xs.map (Ideal.Quotient.mk (Ideal.span {f})))) ∧
      ringKrullDim ((L ⧸ Ideal.span {f}) ⧸ Ideal.ofList (xs.map (Ideal.Quotient.mk (Ideal.span {f})))) +
        xs.length = ringKrullDim (L ⧸ Ideal.span {f}) := by
  classical
  set F : Ideal L := Ideal.span {f}
  have hFt : F ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal _).1 hf
  have : Nontrivial (L ⧸ F) := Ideal.Quotient.nontrivial_iff.2 hFt
  have : IsLocalRing (L ⧸ F) := IsLocalRing.of_surjective' (Ideal.Quotient.mk F) Ideal.Quotient.mk_surjective
  set X : Ideal (L ⧸ F) := Ideal.ofList (xs.map (Ideal.Quotient.mk F))
  let E : (L ⧸ F) ⧸ X ≃+* L ⧸ Ideal.ofList (p0 :: xs) :=
    (Ideal.quotEquivOfEq (Ideal.map_ofList _ _).symm).trans
      ((DoubleQuot.quotQuotEquivQuotSup F (Ideal.ofList xs)).trans (Ideal.quotEquivOfEq hsup))
  have hX : IsRegularLocalRing ((L ⧸ F) ⧸ X) := IsRegularLocalRing.of_ringEquiv E.symm
  have hdX : ringKrullDim ((L ⧸ F) ⧸ X) = ringKrullDim (L ⧸ Ideal.ofList (p0 :: xs)) :=
    ringKrullDim_eq_of_ringEquiv E
  have hdL := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular (p0 :: xs) hreg
  have hXt : X ≠ ⊤ := by
    intro h
    have : Nontrivial ((L ⧸ F) ⧸ X) := inferInstance
    exact (Ideal.Quotient.nontrivial_iff.1 this) h
  have hLA : ringKrullDim L ≤ ringKrullDim (L ⧸ F) + 1 := by
    refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank F ?_).trans ?_
    · rw [ringJacobson_eq_maximalIdeal]; exact le_maximalIdeal hFt
    · gcongr
      have := Submodule.spanFinrank_span_le_ncard_of_finite (R := L) (Set.finite_singleton f)
      rw [Set.ncard_singleton] at this
      exact_mod_cast this
  have hAX : ringKrullDim (L ⧸ F) ≤ ringKrullDim ((L ⧸ F) ⧸ X) + xs.length := by
    refine (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank X ?_).trans ?_
    · rw [ringJacobson_eq_maximalIdeal]; exact le_maximalIdeal hXt
    · gcongr
      have := Submodule.spanFinrank_span_le_ncard_of_finite (R := L ⧸ F)
        (Finset.finite_toSet (xs.map (Ideal.Quotient.mk F)).toFinset)
      rw [Set.ncard_coe_finset] at this
      have h2 := List.toFinset_card_le (xs.map (Ideal.Quotient.mk F))
      rw [List.length_map] at h2
      rw [show X = Ideal.span ((xs.map (Ideal.Quotient.mk F)).toFinset : Set (L ⧸ F)) by
        rw [← setOf_mem_eq_coe_toFinset]]
      exact_mod_cast this.trans h2
  have hemb : (maximalIdeal (L ⧸ F)).spanFinrank ≤ (maximalIdeal ((L ⧸ F) ⧸ X)).spanFinrank + xs.length := by
    have := spanFinrank_le_spanFinrank_map_add_length (maximalIdeal (L ⧸ F)) (xs.map (Ideal.Quotient.mk F)) (le_maximalIdeal hXt)
    rwa [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, List.length_map] at this
  set N := (maximalIdeal ((L ⧸ F) ⧸ X)).spanFinrank
  have hN : (N : WithBot ℕ∞) = ringKrullDim ((L ⧸ F) ⧸ X) := hX.spanFinrank_maximalIdeal
  obtain ⟨a, ha⟩ := exists_natCast_eq_of_nonneg_of_le (N := N + xs.length) (ringKrullDim_nonneg_of_nontrivial)
    (hAX.trans (by rw [← hN]; norm_cast))
  rw [← hdL, ← hdX, ← hN, ha] at hLA
  rw [← hN, ha] at hAX
  have hLA' : N + (xs.length + 1) ≤ a + 1 := by
    simp only [List.length_cons] at hLA; exact_mod_cast hLA
  have hAX' : a ≤ N + xs.length := by exact_mod_cast hAX
  have haN : a = N + xs.length := by omega
  have hreg' : IsRegularLocalRing (L ⧸ F) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [ha, haN]; exact_mod_cast hemb
  refine ⟨hreg', hX, ?_⟩
  rw [← hN, ha, haN]; norm_cast

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem isWeaklyRegular_of_mul_mem_ofList_take {R : Type*} [CommRing R] (rs : List R)
    (h : ∀ i (hi : i < rs.length), ∀ y : R, rs[i] * y ∈ Ideal.ofList (rs.take i) → y ∈ Ideal.ofList (rs.take i)) :
    RingTheory.Sequence.IsWeaklyRegular R rs := by
  refine ⟨fun i hi => ?_⟩
  have hK : (Ideal.ofList (rs.take i) • ⊤ : Submodule R R) = Ideal.ofList (rs.take i) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hK]
  intro a b hab
  induction a using Submodule.Quotient.induction_on with | _ a => ?_
  induction b using Submodule.Quotient.induction_on with | _ b => ?_
  have hab' : Submodule.Quotient.mk (p := Ideal.ofList (rs.take i)) (rs[i] • a) =
      Submodule.Quotient.mk (rs[i] • b) := hab
  rw [Submodule.Quotient.eq] at hab'
  rw [Submodule.Quotient.eq]
  apply h i hi
  rw [mul_sub]; simpa [smul_eq_mul] using hab'

theorem getElem_not_mem_take_of_nodup {α : Type*} {l : List α} (hl : l.Nodup) (j : ℕ) (hj : j < l.length) :
    l[j] ∉ l.take j := by
  intro hm
  obtain ⟨k, hk, hkj⟩ := List.getElem_of_mem hm
  rw [List.length_take] at hk
  rw [List.getElem_take] at hkj
  have := (List.Nodup.getElem_inj_iff hl).1 hkj
  omega

theorem ofList_cons_map_coord_eq_primeCoordinateIdeal (C : StrictLogChart p n S) (l : List (Fin n)) :
    Ideal.ofList ((p : S) :: l.map C.coord) = primeCoordinateIdeal C l.toFinset := by
  classical
  rw [Ideal.ofList_cons, primeCoordinateIdeal]
  congr 1
  unfold Ideal.ofList
  congr 1
  ext r; simp

theorem isWeaklyRegular_cons_map_coord_of_nodup (C : StrictLogChart p n S) (l : List (Fin n)) (hl : l.Nodup) :
    RingTheory.Sequence.IsWeaklyRegular S ((p : S) :: l.map C.coord) := by
  classical
  apply isWeaklyRegular_of_mul_mem_ofList_take
  intro i hi y hy
  cases i with
  | zero =>
    simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot, List.getElem_cons_zero] at hy ⊢
    exact C.fpair.1 (by simpa [smul_eq_mul] using hy)
  | succ j =>
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.getElem_map] at hy ⊢
    rw [← List.map_take, ofList_cons_map_coord_eq_primeCoordinateIdeal] at hy ⊢
    have hj : j < l.length := by simp at hi; omega
    have hnot : l[j] ∉ (l.take j).toFinset := by
      rw [List.mem_toFinset]; exact getElem_not_mem_take_of_nodup hl j hj
    have hreg := isSMulRegular_coord_quotient_primeCoordinateIdeal C (l.take j).toFinset hnot
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
    apply hreg
    simp only [smul_eq_mul, mul_zero]
    rw [← map_mul]; exact hy

end

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type w} [CommRing S]

theorem isRegularLocalRing_localization_quotient_iff (K z : Ideal S) [z.IsPrime] (hK : K ≤ z)
    [(z.map (Ideal.Quotient.mk K)).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime z ⧸ K.map (algebraMap S (Localization.AtPrime z))) ↔
      IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk K))) := by
  have hM : Algebra.algebraMapSubmonoid (S ⧸ K) z.primeCompl = (z.map (Ideal.Quotient.mk K)).primeCompl := by
    ext y
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.Quotient.algebraMap_eq,
      Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩ h; exact hs ((Ideal.mem_quotient_iff_mem hK).1 h)
    · intro hy
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨s, fun h => hy ((Ideal.mem_quotient_iff_mem hK).2 h), rfl⟩
  have inst : IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ K) z.primeCompl)
      (Localization.AtPrime z ⧸ K.map (algebraMap S (Localization.AtPrime z))) := inferInstance
  rw [hM] at inst
  let e := IsLocalization.algEquiv (z.map (Ideal.Quotient.mk K)).primeCompl
    (Localization.AtPrime z ⧸ K.map (algebraMap S (Localization.AtPrime z)))
    (Localization.AtPrime (z.map (Ideal.Quotient.mk K)))
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv,
    fun _ => IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm⟩

theorem isRegularLocalRing_quotient_definingEquation_and_coords (hK : KunzRegularity.{w} p) (C : StrictLogChart p n S) (I : Finset (Fin n)) (hI : ∃ i ∈ I, 1 ≤ C.α i)
    (z : Ideal S) [z.IsPrime] (hFFz : C.definingEquation p ∈ z) (hIz : ∀ i ∈ I, C.coord i ∈ z) :
    IsRegularLocalRing (Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) (C.definingEquation p)}) ∧
    IsRegularLocalRing ((Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) (C.definingEquation p)}) ⧸
      Ideal.ofList ((I.toList.map (fun i => algebraMap S (Localization.AtPrime z) (C.coord i))).map
        (Ideal.Quotient.mk _))) ∧
    ringKrullDim ((Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) (C.definingEquation p)}) ⧸
      Ideal.ofList ((I.toList.map (fun i => algebraMap S (Localization.AtPrime z) (C.coord i))).map
        (Ideal.Quotient.mk _))) + I.card =
      ringKrullDim (Localization.AtPrime z ⧸ Ideal.span {algebraMap S (Localization.AtPrime z) (C.definingEquation p)}) := by
  classical
  have := C.noeth
  set L := Localization.AtPrime z
  set l := I.toList
  have hl : l.Nodup := Finset.nodup_toList I
  have hlI : l.toFinset = I := Finset.toList_toFinset I
  have hIle : Ideal.span (C.coord '' (I : Set (Fin n))) ≤ z := by
    rw [Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hIz i hi
  have hpz : (p : S) ∈ z := by
    have h1 : (p : S) = C.definingEquation p + C.monomial * C.g := by rw [StrictLogChart.definingEquation]; ring
    rw [h1]; exact add_mem hFFz (Ideal.mul_mem_right _ _ (hIle (monomial_mem_span_coord C I hI)))
  have hmem : ∀ r ∈ (p : S) :: l.map C.coord, r ∈ z := by
    intro r hr
    simp only [List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨i, hi, rfl⟩
    · exact hpz
    · exact hIz i (Finset.mem_toList.1 hi)
  have hreg := (isWeaklyRegular_cons_map_coord_of_nodup C l hl).isRegular_of_isLocalization_of_mem L z hmem
  set xs := l.map (fun i => algebraMap S L (C.coord i))
  have hlist : ((p : S) :: l.map C.coord).map (algebraMap S L) = algebraMap S L p :: xs := by
    simp [xs, List.map_map, Function.comp_def]
  rw [hlist] at hreg
  have hf : algebraMap S L (C.definingEquation p) ∈ IsLocalRing.maximalIdeal L :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L z _).2 hFFz
  have hxs : Ideal.ofList xs = (Ideal.span (C.coord '' (I : Set (Fin n)))).map (algebraMap S L) := by
    rw [Ideal.map_span]; unfold Ideal.ofList; congr 1; ext r; simp [xs, l]
  have hsup : Ideal.span {algebraMap S L (C.definingEquation p)} ⊔ Ideal.ofList xs = Ideal.ofList (algebraMap S L p :: xs) := by
    have h2 := congrArg (Ideal.map (algebraMap S L)) (span_definingEquation_sup_span_coord_eq C I hI)
    rw [primeCoordinateIdeal, Ideal.map_sup, Ideal.map_sup, ← hxs, Ideal.map_span, Ideal.map_span, Set.image_singleton,
      Set.image_singleton] at h2
    rw [Ideal.ofList_cons, h2]
  have hpx : primeCoordinateIdeal C I ≤ z := sup_le (Ideal.span_singleton_le_iff_mem _ |>.2 hpz) hIle
  have hq : Ideal.ofList (algebraMap S L p :: xs) = (primeCoordinateIdeal C I).map (algebraMap S L) := by
    rw [← hlist, ← Ideal.map_ofList, ofList_cons_map_coord_eq_primeCoordinateIdeal, hlI]
  have : (z.map (Ideal.Quotient.mk (primeCoordinateIdeal C I))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hpx)
  have hQ : IsRegularLocalRing (L ⧸ Ideal.ofList (algebraMap S L p :: xs)) := by
    have h3 := isRegularLocalRing_localization_quotient_primeCoordinateIdeal hK C I (z.map (Ideal.Quotient.mk (primeCoordinateIdeal C I)))
    rw [hq]; exact (isRegularLocalRing_localization_quotient_iff (primeCoordinateIdeal C I) z hpx).2 h3
  have h4 := isRegularLocalRing_quotient_of_span_sup_eq_of_isRegular _ _ _ hreg hf hsup hQ
  have hlen : xs.length = I.card := by simp [xs, l]
  rw [hlen] at h4
  exact h4

theorem isRegularLocalRing_localization_quotient_definingEquation (hK : KunzRegularity.{w} p) (C : StrictLogChart p n S) (I : Finset (Fin n)) (hI : ∃ i ∈ I, 1 ≤ C.α i)
    (z : Ideal S) [z.IsPrime] (hFFz : C.definingEquation p ∈ z) (hIz : ∀ i ∈ I, C.coord i ∈ z)
    [(z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})))) := by
  have h1 := (isRegularLocalRing_quotient_definingEquation_and_coords hK C I hI z hFFz hIz).1
  rw [← isRegularLocalRing_localization_quotient_iff _ z ((Ideal.span_singleton_le_iff_mem _).2 hFFz), Ideal.map_span,
    Set.image_singleton]
  exact h1

end

end PBasisCoefficients
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
