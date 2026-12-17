import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem exists_span_eq_linearIndependent_cotangent {B : Type*} [CommRing B] [IsRegularLocalRing B] (I : Ideal B)
    (hIm : I ≤ maximalIdeal B) [IsRegularLocalRing (B ⧸ I)] :
    ∃ (c : ℕ) (F : Fin c → B) (h : ∀ j, F j ∈ maximalIdeal B), I = Ideal.span (Set.range F) ∧
      LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨F j, h j⟩) := by
  classical
  let κ := ResidueField B
  let T : Set (maximalIdeal B) := {x | (x : B) ∈ I}
  obtain ⟨b, hbS, hbspan, hbli⟩ :=
    exists_linearIndependent κ ((maximalIdeal B).toCotangent '' T)
  have : Finite b := hbli.finite
  let c := Nat.card b
  let eb : Fin c ≃ b := (Finite.equivFin b).symm
  have hx : ∀ j : Fin c, ∃ x : maximalIdeal B, (x : B) ∈ I ∧
      (maximalIdeal B).toCotangent x = (eb j : CotangentSpace B) := fun j => by
    obtain ⟨x, hx, h⟩ := hbS (eb j).2
    exact ⟨x, hx, h⟩
  choose x hxI hxc using hx
  let F : Fin c → B := fun j => (x j : B)
  have hF : ∀ j, F j ∈ maximalIdeal B := fun j => (x j).2
  have hcls : (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
      Subtype.val ∘ eb := funext fun j => hxc j
  have hli : LinearIndependent κ (fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) := by
    rw [hcls]
    exact hbli.comp eb eb.injective
  have hJI : Ideal.span (Set.range F) ≤ I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hxI j)
  obtain ⟨_, hregJ⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent F hF hli
  have hK : Submodule.span κ (Set.range fun j => (maximalIdeal B).toCotangent ⟨F j, hF j⟩) =
      Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage I := by
    rw [hcls, eb.surjective.range_comp, Subtype.range_coe, hbspan]
    rfl
  have hup := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.spanFinrank_maximalIdeal_quotient_le_finrank (Ideal.span (Set.range F)) F hF
    (fun j => Ideal.subset_span ⟨j, rfl⟩)
  rw [hK] at hup
  have hlow := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.finrank_quot_cotangentImage_le_spanFinrank I hIm
  have hdimJ : ringKrullDim (B ⧸ Ideal.span (Set.range F)) ≤
      ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hup.trans hlow)
  have hdimI : ringKrullDim (B ⧸ I) = ((maximalIdeal (B ⧸ I)).spanFinrank : WithBot ℕ∞) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  refine ⟨c, F, hF, le_antisymm ?_ hJI, hli⟩
  intro z hz
  by_contra hzJ
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (B ⧸ Ideal.span (Set.range F))
  let zb := Ideal.Quotient.mk (Ideal.span (Set.range F)) z
  have hz0 : zb ≠ 0 := fun h => hzJ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hz0)
  let f1 : B ⧸ Ideal.span (Set.range F) →+* B ⧸ I := Ideal.Quotient.factor hJI
  have hf1z : ∀ a ∈ Ideal.span {zb}, f1 a = 0 := by
    intro a ha
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    have : f1 zb = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
    rw [this, mul_zero]
  let f2 := Ideal.Quotient.lift (Ideal.span {zb}) f1 hf1z
  have hf2 : Function.Surjective f2 := by
    intro w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
    exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ a), rfl⟩
  have hle := ringKrullDim_le_of_surjective f2 hf2
  have h := (add_le_add hle (le_refl (1 : WithBot ℕ∞))).trans (hdrop.trans hdimJ)
  rw [hdimI] at h
  have h' : (maximalIdeal (B ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal (B ⧸ I)).spanFinrank := by
    exact_mod_cast h
  omega

theorem mem_maximalIdeal_mul_of_mem_sq {B : Type*} [CommRing B] [IsRegularLocalRing B] (I : Ideal B)
    (hIm : I ≤ maximalIdeal B) [IsRegularLocalRing (B ⧸ I)] {x : B} (hxI : x ∈ I)
    (hx2 : x ∈ maximalIdeal B ^ 2) : x ∈ maximalIdeal B * I := by
  obtain ⟨c, F, hF, rfl, hli⟩ := exists_span_eq_linearIndependent_cotangent I hIm
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hxI
  have hind := (linearIndependent_toCotangent_iff F hF).mp hli
  simp only [smul_eq_mul] at hx2 ⊢
  have hr := hind.2 r hx2
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hr i) (Ideal.subset_span ⟨i, rfl⟩)

theorem mem_span_of_sum_mul_eq_zero {B : Type*} [CommRing B] [IsRegularLocalRing B] {k : ℕ} (g : Fin k → B)
    (hg : LinearIndependentCotangent g) (a : Fin k → B) (ha : ∑ i, a i * g i = 0) (i : Fin k) :
    a i ∈ Ideal.span (Set.range g) := by
  classical
  set s : Set (Fin k) := {j | j ≠ i}
  let r' : s → B := fun j => g j
  have hr' : ∀ j, r' j ∈ maximalIdeal B := fun j => hg.1 j
  have hli := (linearIndependent_toCotangent_iff g hg.1).mpr hg
  have hli' : LinearIndependent (ResidueField B)
      (fun j => (maximalIdeal B).toCotangent ⟨r' j, hr' j⟩) :=
    hli.comp (fun j : s => (j : Fin k)) Subtype.val_injective
  obtain ⟨_, hJreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent r' hr' hli'
  set J := Ideal.span (Set.range r')
  have hJ : J = Ideal.span (g '' s) := by rw [Set.image_eq_range]
  have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (B ⧸ J)
  have hJle : J ≤ Ideal.span (Set.range g) := by
    rw [hJ]
    exact Ideal.span_mono (Set.image_subset_range _ _)
  have hsum := Finset.add_sum_erase Finset.univ (fun j => a j * g j) (Finset.mem_univ i)
  rw [ha] at hsum
  have hmem : a i * g i ∈ J := by
    have h1 : a i * g i = -∑ j ∈ Finset.univ.erase i, a j * g j := eq_neg_of_add_eq_zero_left hsum
    rw [h1]
    refine J.neg_mem (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_)
    rw [hJ]
    exact Ideal.subset_span ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
  have hgi : g i ∉ J := by
    intro h
    rw [hJ] at h
    obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination B).mp h
    have hsumf : ∀ c : Fin k →₀ B, ∑ j, c j * g j = Finsupp.linearCombination B g c := by
      intro c
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] <;> simp [smul_eq_mul]
    have hli0 : l i = 0 := (Finsupp.mem_supported' B l).mp hl i (by simp [s])
    have hz : ∑ j, ((Finsupp.single i (1 : B) - l : Fin k →₀ B) j) * g j = 0 := by
      rw [hsumf, map_sub, hlx, Finsupp.linearCombination_single, one_smul, sub_self]
    have h2 := hg.2 _ (by rw [hz]; exact zero_mem _) i
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hli0, sub_zero] at h2
    exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
  have hq : Ideal.Quotient.mk J (a i) * Ideal.Quotient.mk J (g i) = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rcases mul_eq_zero.mp hq with h | h
  · exact hJle (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h) hgi

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsLocusOpen
