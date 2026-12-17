import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {κ R : Type u} [Field κ] [CommRing R] [Module κ R] {ι : Type*} {σ : Type*}

noncomputable def basisCoeffComponent (B : Module.Basis ι κ R) (b : ι) : MvPolynomial σ R →+ MvPolynomial σ κ where
  toFun G := AddMonoidAlgebra.map ((Finsupp.lapply b).comp B.repr.toLinearMap).toAddMonoidHom G
  map_zero' := by ext m; exact (coeff_addMonoidAlgebraMap _ _ m).trans (by simp)
  map_add' := by
    intro x y; ext m
    rw [MvPolynomial.coeff_add_apply]
    refine (coeff_addMonoidAlgebraMap _ _ m).trans ?_
    rw [coeff_addMonoidAlgebraMap, coeff_addMonoidAlgebraMap, MvPolynomial.coeff_add_apply, map_add]

lemma coeff_basisCoeffComponent (B : Module.Basis ι κ R) (b : ι) (G : MvPolynomial σ R) (β : σ →₀ ℕ) :
    coeff β (basisCoeffComponent B b G) = B.repr (coeff β G) b := rfl

lemma support_basisCoeffComponent_subset (B : Module.Basis ι κ R) (b : ι) (G : MvPolynomial σ R) :
    (basisCoeffComponent B b G).support ⊆ G.support := by
  intro β hβ
  rw [mem_support_iff, coeff_basisCoeffComponent] at hβ
  rw [mem_support_iff]
  intro h; rw [h] at hβ; simp at hβ

variable (φ : κ →+* R) (hs : ∀ (c : κ) (r : R), c • r = φ c * r)
include hs

lemma basisCoeffComponent_C_mul_map (B : Module.Basis ι κ R) (b : ι) (r : R) (H : MvPolynomial σ κ) :
    basisCoeffComponent B b (C r * map φ H) = B.repr r b • H := by
  ext β
  rw [coeff_basisCoeffComponent, coeff_C_mul, coeff_map, AddMonoidAlgebra.coeff_smul_apply, mul_comm, ← hs, map_smul,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

lemma basisCoeffComponent_mem_of_mem_span (B : Module.Basis ι κ R) (b : ι) (S : Submodule κ (MvPolynomial σ κ))
    {G : MvPolynomial σ R} (hG : G ∈ Submodule.span R (map φ '' (S : Set (MvPolynomial σ κ)))) :
    basisCoeffComponent B b G ∈ S := by
  suffices ∀ r : R, basisCoeffComponent B b (r • G) ∈ S by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs', rfl⟩ := hx
    intro r
    rw [smul_eq_C_mul, basisCoeffComponent_C_mul_map φ hs]
    exact S.smul_mem _ hs'
  | zero => intro r; simp
  | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact S.add_mem (hx r) (hy r)
  | smul a x _ hx => intro r; rw [smul_smul]; exact hx _

lemma basisCoeffComponent_mem_of_mem_map (B : Module.Basis ι κ R) (b : ι) (I : Ideal (MvPolynomial σ κ))
    {G : MvPolynomial σ R} (hG : G ∈ I.map (map φ)) : basisCoeffComponent B b G ∈ I := by
  classical
  suffices ∀ h : MvPolynomial σ R, basisCoeffComponent B b (h * G) ∈ I by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs', rfl⟩ := hx
    intro h
    have e : h * map φ s = ∑ β ∈ h.support, C (coeff β h) * map φ (monomial β 1 * s) := by
      conv_lhs => rw [h.as_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_mul, map_monomial, φ.map_one, ← mul_assoc, C_mul_monomial, mul_one]
    rw [e, map_sum]
    refine I.sum_mem fun β _ => ?_
    rw [basisCoeffComponent_C_mul_map φ hs, smul_eq_C_mul]
    exact I.mul_mem_left _ (I.mul_mem_left _ hs')
  | zero => intro h; simp
  | add x y _ _ hx hy => intro h; rw [mul_add, map_add]; exact I.add_mem (hx h) (hy h)
  | smul a x _ hx => intro h; rw [smul_eq_mul, ← mul_assoc]; exact hx _

lemma exists_finset_eq_sum_C_mul_map_basisCoeffComponent (B : Module.Basis ι κ R) (G : MvPolynomial σ R) :
    ∃ T : Finset ι, G = ∑ b ∈ T, C (B b) * map φ (basisCoeffComponent B b G) := by
  classical
  refine ⟨G.support.biUnion fun β => (B.repr (coeff β G)).support, ?_⟩
  ext β
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, coeff_basisCoeffComponent]
  have hsub : (B.repr (coeff β G)).support ⊆ G.support.biUnion fun β => (B.repr (coeff β G)).support := by
    by_cases hb : β ∈ G.support
    · exact Finset.subset_biUnion_of_mem (fun β => (B.repr (coeff β G)).support) hb
    · rw [notMem_support_iff.mp hb]; simp
  have h2 := B.linearCombination_repr (coeff β G)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
  rw [← Finset.sum_subset hsub] at *
  · conv_lhs => rw [← h2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hs, mul_comm]
  · intro b _ hb
    rw [Finsupp.notMem_support_iff.mp hb, φ.map_zero, mul_zero]

lemma mem_map_of_forall_basisCoeffComponent_mem (B : Module.Basis ι κ R) (I : Ideal (MvPolynomial σ κ)) (G : MvPolynomial σ R)
    (h : ∀ b, basisCoeffComponent B b G ∈ I) : G ∈ I.map (map φ) := by
  obtain ⟨T, hT⟩ := exists_finset_eq_sum_C_mul_map_basisCoeffComponent φ hs B G
  rw [hT]
  exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h b))

lemma mem_span_map_of_forall_basisCoeffComponent_mem (B : Module.Basis ι κ R) (S : Set (MvPolynomial σ κ)) (G : MvPolynomial σ R)
    (h : ∀ b, basisCoeffComponent B b G ∈ S) : G ∈ Submodule.span R (map φ '' S) := by
  obtain ⟨T, hT⟩ := exists_finset_eq_sum_C_mul_map_basisCoeffComponent φ hs B G
  rw [hT]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h b, rfl⟩)

end Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm
