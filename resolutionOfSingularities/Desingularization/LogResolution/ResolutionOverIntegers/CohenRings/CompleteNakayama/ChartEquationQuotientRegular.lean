import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularityOfLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FlatRegularQuotientCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

universe u

namespace RegularSystemOfParameters

theorem isPartOfRegularSystemOfParameters_iff {A : Type*} [CommRing A] [IsLocalRing A] {s : ℕ} (x : Fin s → A) :
    IsPartOfRegularSystemOfParameters x ↔ (∀ l, x l ∈ maximalIdeal A) ∧
      ∀ c : Fin s → A, ∑ l, c l * x l ∈ maximalIdeal A ^ 2 → ∀ l, c l ∈ maximalIdeal A := by
  have cot : ∀ (h : ∀ l, x l ∈ maximalIdeal A) (c : Fin s → A),
      ∑ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
        (maximalIdeal A).toCotangent ⟨∑ l, c l * x l, Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (h l)⟩ := by
    intro h c
    have e1 : ∀ l, residue A (c l) • (maximalIdeal A).toCotangent ⟨x l, h l⟩ =
        (maximalIdeal A).toCotangent (c l • ⟨x l, h l⟩) := fun l => by
      rw [map_smul]; exact algebraMap_smul (ResidueField A) (c l) _
    simp only [e1, ← map_sum]
    congr 1
    ext
    simp [smul_eq_mul]
  constructor
  · rintro ⟨h, hli⟩
    refine ⟨h, fun c hc l => ?_⟩
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun l => residue A (c l)) (by rw [cot h c, Ideal.toCotangent_eq_zero]; exact hc) l
    exact (residue_eq_zero_iff _).1 this
  · rintro ⟨h, hc⟩
    refine ⟨h, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose c hcg using fun l => residue_surjective (R := A) (g l)
    have hg' : g = fun l => residue A (c l) := funext fun l => (hcg l).symm
    subst hg'
    rw [cot h c, Ideal.toCotangent_eq_zero] at hg
    exact (residue_eq_zero_iff _).2 (hc c hg l)

theorem isPartOfRegularSystemOfParameters_map_ringEquiv {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (e : A ≃+* B)
    {s : ℕ} (x : Fin s → A) (hx : IsPartOfRegularSystemOfParameters x) : IsPartOfRegularSystemOfParameters (fun l => e (x l)) := by
  have hm : ∀ a : A, e a ∈ maximalIdeal B ↔ a ∈ maximalIdeal A := fun a => by
    simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have hm2 : ∀ b : B, b ∈ maximalIdeal B ^ 2 → e.symm b ∈ maximalIdeal A ^ 2 := by
    intro b hb
    have h1 : maximalIdeal B = (maximalIdeal A).map e := (map_ringEquiv_maximalIdeal e).symm
    rw [h1, ← Ideal.map_pow] at hb
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective).1 hb
    simpa using ha
  rw [isPartOfRegularSystemOfParameters_iff] at hx ⊢
  refine ⟨fun l => (hm _).2 (hx.1 l), fun c hc l => ?_⟩
  have h2 := hm2 _ hc
  simp only [map_sum, map_mul, RingEquiv.symm_apply_apply] at h2
  have := (hm _).2 (hx.2 (fun l => e.symm (c l)) h2 l)
  rwa [RingEquiv.apply_symm_apply] at this

end RegularSystemOfParameters

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.RegularSystemOfParameters

variable {p : ℕ} [Fact p.Prime]

theorem chartEquationQuotientIsRegularComplete : ChartEquationQuotientIsRegularComplete.{u} p := by
  intro hK n S' _ C' g z _ hpz hxz
  classical
  let C : StrictLogChart p n S' := { C' with g := g }
  have hFFe : C.definingEquation p = chartEquation C' g := rfl
  have := C'.noeth
  have hex : ∃ i0, 1 ≤ C'.α i0 ∧ C'.coord i0 ∈ z := by
    have h1 : (∏ i, C'.coord i ^ C'.α i) ∈ z := hxz
    obtain ⟨i0, -, hi0⟩ := (Ideal.IsPrime.prod_mem_iff (p := z) (s := Finset.univ)).1 h1
    refine ⟨i0, ?_, Ideal.IsPrime.mem_of_pow_mem inferInstance _ hi0⟩
    by_contra h0
    have : C'.α i0 = 0 := by omega
    rw [this, pow_zero] at hi0
    exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 hi0)
  obtain ⟨i0, hα0, ht0⟩ := hex
  have hFFz : C.definingEquation p ∈ z := Ideal.sub_mem _ hpz (Ideal.mul_mem_right _ _ hxz)
  have hle : Ideal.span {C.definingEquation p} ≤ z := (Ideal.span_singleton_le_iff_mem _).2 hFFz
  have hz : (z.map (Ideal.Quotient.mk (Ideal.span {chartEquation C' g}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle)
  have hz' : (z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p}))).IsPrime := hz
  refine ⟨(inferInstance : IsNoetherianRing (S' ⧸ Ideal.span {C.definingEquation p})), FrobeniusIdealRefinement.isAdicComplete_quotient_definingEquation C, hz,
    PBasisCoefficients.isRegularLocalRing_localization_quotient_definingEquation hK C {i0} ⟨i0, Finset.mem_singleton_self _, hα0⟩ z hFFz (fun i hi => by rw [Finset.mem_singleton.1 hi]; exact ht0), ?_⟩
  intro s ι hι hιz
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun l => l.elim0, linearIndependent_empty_type⟩
  set I : Finset (Fin n) := Finset.univ.image ι with hI
  have hIα : ∃ i ∈ I, 1 ≤ C.α i :=
    ⟨ι ⟨0, hs⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), C'.α_pos _ (hιz _).1⟩
  have hIz : ∀ i ∈ I, C.coord i ∈ z := by
    intro i hi; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi; exact (hιz k).2
  obtain ⟨hQ, hQX, hdim⟩ := PBasisCoefficients.isRegularLocalRing_quotient_definingEquation_and_coords hK C I hIα z hFFz hIz
  set L := Localization.AtPrime z
  set Q := L ⧸ Ideal.span {algebraMap S' L (C.definingEquation p)}
  set x : Fin s → Q := fun k => Ideal.Quotient.mk _ (algebraMap S' L (C.coord (ι k))) with hxdef
  have hId : Ideal.ofList (List.ofFn x) = Ideal.ofList ((I.toList.map (fun i => algebraMap S' L (C.coord i))).map
      (Ideal.Quotient.mk (Ideal.span {algebraMap S' L (C.definingEquation p)}))) := by
    unfold Ideal.ofList; congr 1; ext r
    simp only [Set.mem_setOf_eq, List.mem_ofFn, List.mem_map, Finset.mem_toList, hI, Finset.mem_image,
      Finset.mem_univ, true_and, hxdef]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, ⟨ι k, ⟨k, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  have hcard : I.card = s := by
    rw [hI, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hx : ∀ k, x k ∈ maximalIdeal Q := by
    intro k
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff L z _).2 ((hιz k).2))
  have hli := RegularLocalization.linearIndependent_cotangent_of_krullDim_quotient x hQ (by rw [hId]; exact hQX) (by rw [hId, ← hcard]; exact hdim) hx
  have hP : IsPartOfRegularSystemOfParameters x := ⟨hx, hli⟩
  obtain ⟨e, he⟩ := RegularQuotientFlatDescent.exists_localization_quotient_ringEquiv C z hFFz
  have h1 := isPartOfRegularSystemOfParameters_map_ringEquiv e x hP
  have h' : (fun l => e (x l)) = fun k => algebraMap (S' ⧸ Ideal.span {C.definingEquation p})
      (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})))) (Ideal.Quotient.mk _ (C.coord (ι k))) :=
    funext fun k => he _
  rw [h'] at h1
  exact h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
