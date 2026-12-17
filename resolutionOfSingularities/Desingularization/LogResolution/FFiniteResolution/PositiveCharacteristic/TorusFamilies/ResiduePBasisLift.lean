import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
universe u

section
variable (p : ℕ) [hp : Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

theorem exists_isPBasis_subset (hf : Module.Finite (frobeniusFieldRange p κ) κ) (S : Set κ)
    (hS : ∀ E : Subfield κ, S ⊆ E → ∀ x, x ∈ E) :
    ∃ m, ∃ t : Fin m → κ, (∀ i, t i ∈ S) ∧ IsPBasis p t := by
  classical
  have hbound : ∀ m (t : Fin m → κ), IsPIndependent p t → m ≤ Module.finrank (frobeniusFieldRange p κ) κ := by
    intro m t ht
    have h1 := (linearIndependent_pMonomial_of_isPIndependent p ht).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  let P : ℕ → Prop := fun m => ∃ t : Fin m → κ, (∀ i, t i ∈ S) ∧ IsPIndependent p t
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, fun i => i.elim0, fun a ha I => ?_⟩
    rw [Fintype.sum_unique] at ha
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    convert (pow_eq_zero_iff hp.out.ne_zero).mp ha
  obtain ⟨t, htS, ht⟩ : P (Nat.findGreatest P (Module.finrank (frobeniusFieldRange p κ) κ)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, htS, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht⟩
  have hSV : S ⊆ pMonomialSubfield p t := by
    intro s hs
    by_contra hfs
    have h1 := isPIndependent_cons p ht hfs
    have hmem : ∀ i, (Fin.cons s t : Fin (_ + 1) → κ) i ∈ S := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hs
      · simpa using htS j
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ _ h1) ⟨_, hmem, h1⟩
  exact hS (pMonomialSubfield p t) hSV f

theorem card_eq_of_isPBasis {m n : ℕ} {t : Fin m → κ} {t' : Fin n → κ} (ht : IsPBasis p t) (ht' : IsPBasis p t') :
    m = n := by
  have h1 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht
  have h2 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht'
  simp only [Fintype.card_fin] at h1 h2
  exact Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) [IsLocalRing R]

theorem coe_sum_prod_pow_mul_pow {d : ℕ} (w : Fin d → R) (c : (Fin d → Fin (ringExpChar K)) → R) :
    ((∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ ringExpChar K : R) : K) =
      ∑ β, (∏ i, (w i : K) ^ (β i : ℕ)) * (c β : K) ^ ringExpChar K := by
  simp

theorem residue_sum_prod_pow_mul_pow {d : ℕ} (w : Fin d → R) (c : (Fin d → Fin (ringExpChar K)) → R) :
    residue R (∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ ringExpChar K) =
      ∑ β, pMonomial (ringExpChar K) (fun i => residue R (w i)) β * residue R (c β) ^ ringExpChar K := by
  simp [pMonomial, map_sum, map_prod]

variable [hp : Fact (ringExpChar K).Prime] [CharP (ResidueField R) (ringExpChar K)]

theorem isPBasis_residue_of_isResiduePBasisLift {d : ℕ} (W : Fin d → K) (hR : IsResiduePBasisLift R W) :
    IsPBasis (ringExpChar K) (fun i => residue R ⟨W i, hR.1 i⟩) := by
  set w : Fin d → R := fun i => ⟨W i, hR.1 i⟩ with hw
  refine isPBasis_of_forall_eq_sum_of_isPIndependent (ringExpChar K) (fun x => ?_) (fun a ha β => ?_)
  · obtain ⟨f, rfl⟩ := residue_surjective x
    obtain ⟨c, hcR, hc⟩ := hR.2.1 f f.2
    set c' : (Fin d → Fin (ringExpChar K)) → R := fun β => ⟨c β, hcR β⟩
    have key : (f : K) - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K =
        ((f - ∑ β, (∏ i, w i ^ (β i : ℕ)) * c' β ^ ringExpChar K : R) : K) := by
      rw [Subalgebra.coe_sub, coe_sum_prod_pow_mul_pow]
    rw [key, coe_mem_nonUnitsIn_iff_residue_eq_zero, map_sub, sub_eq_zero, residue_sum_prod_pow_mul_pow] at hc
    exact ⟨fun β => residue R (c' β), hc⟩
  · choose c hc using fun β => residue_surjective (a β)
    have h0 : ∑ β, (∏ i, W i ^ (β i : ℕ)) * (c β : K) ^ ringExpChar K ∈ nonUnitsIn R := by
      have key : ∑ β, (∏ i, W i ^ (β i : ℕ)) * (c β : K) ^ ringExpChar K =
          ((∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ ringExpChar K : R) : K) := (coe_sum_prod_pow_mul_pow R w c).symm
      rw [key, coe_mem_nonUnitsIn_iff_residue_eq_zero, residue_sum_prod_pow_mul_pow]
      simp only [hc]; exact ha
    have := hR.2.2 (fun β => (c β : K)) (fun β => (c β).2) h0 β
    rw [← hc β]
    exact (coe_mem_nonUnitsIn_iff_residue_eq_zero R (c β)).1 this

theorem isResiduePBasisLift_of_isPBasis_residue {d : ℕ} (W : Fin d → K) (hW : ∀ i, W i ∈ R)
    (h : IsPBasis (ringExpChar K) (fun i => residue R ⟨W i, hW i⟩)) : IsResiduePBasisLift R W := by
  set w : Fin d → R := fun i => ⟨W i, hW i⟩ with hw
  refine ⟨hW, fun f hf => ?_, fun c hcR hc β => ?_⟩
  · obtain ⟨a, ha, -⟩ := h (residue R ⟨f, hf⟩)
    choose c hc using fun β => residue_surjective (a β)
    refine ⟨fun β => (c β : K), fun β => (c β).2, ?_⟩
    have key : f - ∑ β, (∏ i, W i ^ (β i : ℕ)) * (c β : K) ^ ringExpChar K =
        ((⟨f, hf⟩ - ∑ β, (∏ i, w i ^ (β i : ℕ)) * c β ^ ringExpChar K : R) : K) := by
      rw [Subalgebra.coe_sub, coe_sum_prod_pow_mul_pow]
    rw [key, coe_mem_nonUnitsIn_iff_residue_eq_zero, map_sub, sub_eq_zero, residue_sum_prod_pow_mul_pow]
    simp only [hc]; exact ha
  · set c' : (Fin d → Fin (ringExpChar K)) → R := fun β => ⟨c β, hcR β⟩
    have key : ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ ringExpChar K =
        ((∑ β, (∏ i, w i ^ (β i : ℕ)) * c' β ^ ringExpChar K : R) : K) := (coe_sum_prod_pow_mul_pow R w c').symm
    rw [key, coe_mem_nonUnitsIn_iff_residue_eq_zero, residue_sum_prod_pow_mul_pow] at hc
    have := isPIndependent_of_isPBasis (ringExpChar K) h _ hc β
    exact (coe_mem_nonUnitsIn_iff_residue_eq_zero R (c' β)).2 this

theorem exists_isResiduePBasisLift_mem {d : ℕ} (W : Fin d → K) (hRW : IsResiduePBasisLift R W) (S : Set K) (hSR : S ⊆ R)
    (hgen : ∀ E : Subfield (ResidueField R), Set.range (algebraMap k (ResidueField R)) ⊆ E →
      (∀ s (hs : s ∈ S), residue R ⟨s, hSR hs⟩ ∈ E) → ∀ x, x ∈ E) :
    ∃ W' : Fin d → K, (∀ i, W' i ∈ S ∨ W' i ∈ Set.range (algebraMap k K)) ∧ IsResiduePBasisLift R W' := by
  classical
  have hpb := isPBasis_residue_of_isResiduePBasisLift R W hRW
  have hfin : Module.Finite (frobeniusFieldRange (ringExpChar K) (ResidueField R)) (ResidueField R) :=
    Module.Finite.of_basis (monomialBasis (ringExpChar K) hpb)
  let S' : Set (ResidueField R) :=
    Set.range (algebraMap k (ResidueField R)) ∪ {x | ∃ s, ∃ hs : s ∈ S, x = residue R ⟨s, hSR hs⟩}
  obtain ⟨m, t, htS, ht⟩ := exists_isPBasis_subset (ringExpChar K) hfin S' fun E hE x =>
    hgen E (fun y hy => hE (Or.inl hy)) (fun s hs => hE (Or.inr ⟨s, hs, rfl⟩)) x
  have hmd : m = d := card_eq_of_isPBasis (ringExpChar K) ht hpb
  subst hmd
  have hlift : ∀ i, ∃ y : K, ∃ hy : y ∈ R, (y ∈ S ∨ y ∈ Set.range (algebraMap k K)) ∧ residue R ⟨y, hy⟩ = t i := by
    intro i
    rcases htS i with ⟨a, ha⟩ | ⟨s, hs, hst⟩
    · refine ⟨algebraMap k K a, R.algebraMap_mem a, Or.inr ⟨a, rfl⟩, ?_⟩
      rw [← ha]
      have : (⟨algebraMap k K a, R.algebraMap_mem a⟩ : R) = algebraMap k R a := rfl
      rw [this, ← residueAlgHom_apply, AlgHom.commutes]
    · exact ⟨s, hSR hs, Or.inl hs, hst.symm⟩
  choose y hyR hyS hyt using hlift
  refine ⟨y, hyS, isResiduePBasisLift_of_isPBasis_residue R y hyR ?_⟩
  have : (fun i => residue R ⟨y i, hyR i⟩) = t := funext hyt
  rw [this]; exact ht

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
