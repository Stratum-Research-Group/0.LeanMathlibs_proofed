import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ConormalProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.QuasiRegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness

theorem notMem_span_image_of_linearIndependent_toCotangent {B : Type*} [CommRing B] [IsLocalRing B] {ι : Type*} (r : ι → B)
    (hr : ∀ j, r j ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩))
    (S : Set ι) {i : ι} (hi : i ∉ S) : r i ∉ Ideal.span (r '' S) := by
  intro hmem
  have hle : Ideal.span (r '' S) ≤ maximalIdeal B := by
    rw [Ideal.span_le]; rintro _ ⟨j, -, rfl⟩; exact hr j
  have key : ∀ y (hy : y ∈ Ideal.span (r '' S)),
      (maximalIdeal B).toCotangent ⟨y, hle hy⟩ ∈
        Submodule.span (ResidueField B) ((fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩) '' S) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    | zero =>
      have : (⟨0, hle (Submodule.zero_mem _)⟩ : maximalIdeal B) = 0 := rfl
      rw [this, map_zero]; exact Submodule.zero_mem _
    | add a b ha hb iha ihb =>
      have : (⟨a + b, hle (Submodule.add_mem _ ha hb)⟩ : maximalIdeal B) = ⟨a, hle ha⟩ + ⟨b, hle hb⟩ := rfl
      rw [this, map_add]; exact Submodule.add_mem _ iha ihb
    | smul c a ha iha =>
      have : (⟨c • a, hle (Submodule.smul_mem _ c ha)⟩ : maximalIdeal B) = c • ⟨a, hle ha⟩ := rfl
      rw [this, map_smul, ← algebraMap_smul (ResidueField B)]
      exact Submodule.smul_mem _ _ iha
  exact hli.notMem_span_image hi (key _ hmem)

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal in
theorem mem_span_of_sum_mul_mem_span_sq {B : Type*} [CommRing B] [IsRegularLocalRing B] {c : ℕ} (r : Fin c → B)
    (hr : ∀ j, r j ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨r j, hr j⟩))
    (f : Fin c → B) (hf : ∑ i, f i * r i ∈ Ideal.span (Set.range r) ^ 2) (i : Fin c) :
    f i ∈ Ideal.span (Set.range r) := by
  classical
  have hHQ : NonZeroDivisorCondition r ⊥ Finset.univ := by
    intro S _ k _ hkS g hg
    rw [bot_sup_eq, monomialDegreeIdeal_one] at hg ⊢
    obtain ⟨_, hreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (fun j : ((S : Set (Fin c))) => r j) (fun j => hr j)
      (hli.comp _ Subtype.val_injective)
    have := IsRegularLocalRing.isDomain (B ⧸ Ideal.span (Set.range (fun j : ((S : Set (Fin c))) => r j)))
    rw [Set.image_eq_range] at hg ⊢
    have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (fun j : ((S : Set (Fin c))) => r j))) (r k) *
        Ideal.Quotient.mk _ g = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact hg
    rcases mul_eq_zero.mp h0 with h | h
    · have h' := Ideal.Quotient.eq_zero_iff_mem.mp h
      rw [← Set.image_eq_range] at h'
      exact absurd h' (notMem_span_image_of_linearIndependent_toCotangent r hr hli _ hkS)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have hsq : Ideal.span (Set.range r) ^ 2 ≤ monomialDegreeIdeal r Finset.univ 2 := by
    rw [pow_two, Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    have : r j * r k = monomial r (Pi.single j 1 + Pi.single k 1) := by
      rw [monomial_add, monomial_single, monomial_single]
    show r j * r k ∈ _
    rw [this]
    exact monomial_mem_monomialDegreeIdeal r (fun l hl => absurd (Finset.mem_univ l) hl) (by rw [totalDegree_add, totalDegree_single, totalDegree_single])
  have hsingle : ∀ j k : Fin c, (Pi.single j 1 : Fin c → ℕ) = Pi.single k 1 → j = k := by
    intro j k h
    by_contra hjk
    have := congrFun h j
    simp [hjk] at this
  let T : Finset (Fin c → ℕ) := Finset.univ.image (fun j => Pi.single j 1)
  let cf : (Fin c → ℕ) → B := fun a => ∑ j, if a = Pi.single j 1 then f j else 0
  have hcf : ∀ j, cf (Pi.single j 1) = f j := by
    intro j
    simp only [cf]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; rw [if_neg (fun h => hk (hsingle _ _ h).symm)]
    · simp
  have hsum : ∑ a ∈ T, monomial r a * cf a = ∑ j, f j * r j := by
    rw [Finset.sum_image (fun j _ k _ h => hsingle j k h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [monomial_single, hcf, mul_comm]
  have hmem := isQuasiRegular_of_nonZeroDivisorCondition r Finset.univ ⊥ hHQ 1 T cf (by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨fun l hl => absurd (Finset.mem_univ l) hl, totalDegree_single j⟩)
    (by rw [hsum, bot_sup_eq]; exact hsq hf) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rwa [hcf, bot_sup_eq, monomialDegreeIdeal_one, Finset.coe_univ, Set.image_univ] at hmem

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularQuotientLocalFreeness
