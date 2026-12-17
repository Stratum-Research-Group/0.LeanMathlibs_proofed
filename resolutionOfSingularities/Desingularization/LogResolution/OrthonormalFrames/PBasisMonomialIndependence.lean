import Desingularization.LogResolution.OrthonormalFrames.PthPowersLinearIndependence
import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation
universe u
namespace Desingularization.LogResolution.DeckTransformations.PthPowers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.DeckTransformations.TateSubring

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) (ρ : (Fin j → Fin p) × (Fin m → Fin p) → E)
    (hρ : ∀ α, ρ α ∈ Subfield.closure (tateSubring (K' := K') hG.1 : Set E))
    (h0 : ∑ α, basisVarMonomial u w α * ρ α ^ p = 0) (α : (Fin j → Fin p) × (Fin m → Fin p)) : ρ α = 0 := by
  have := norm_le_of_mem_closure_tateSubring_of_norm_sum_le hO hG hρ le_rfl (by rw [h0, norm_zero, zero_pow hp.out.ne_zero]) α
  exact norm_le_zero_iff.1 this

lemma memTateAlgebra_basisVarMonomial (hw : ∀ k, ‖w k‖ ≤ 1) (α : (Fin j → Fin p) × (Fin m → Fin p)) : Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w (basisVarMonomial u w α) := by
  unfold basisVarMonomial basisMonomial
  exact memTateAlgebra_mul hw (memTateAlgebra_prod hw _ _ fun i _ => memTateAlgebra_pow hw (memTateAlgebra_of_mem (u i).2) _)
    (memTateAlgebra_prod hw _ _ fun k _ => memTateAlgebra_pow hw ⟨1, memTateAlgebra_variable k⟩ _)

end

end Desingularization.LogResolution.DeckTransformations.PthPowers

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.TateSubring Desingularization.LogResolution.DeckTransformations.PthPowers

theorem pBasisMonomialsIndependent {p : ℕ} [hp : Fact p.Prime] : PBasisMonomialsIndependent.{u} p := by
  intro E _ _ _ _ K' A j m s u w y b hK hO hG hTA hbA hyA hspan hgen c hcA hrel
  classical
  by_contra hc0
  obtain ⟨I0, hI0⟩ := Function.ne_iff.1 hc0
  obtain ⟨J0, hJ0⟩ := Function.ne_iff.1 hI0
  set α0 : (Fin j → Fin p) × (Fin m → Fin p) := (I0, J0)
  let My : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => evalMonomial (fun i => (u i : E)) γ.1 * evalMonomial y γ.2
  let cc : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => c γ.1 γ.2
  have hrel' : ∑ γ, My γ * cc γ ^ p = 0 := by rw [Fintype.sum_prod_type]; exact hrel
  have ha : cc α0 ≠ 0 := hJ0
  have haA : cc α0 ∈ A := hcA I0 J0
  have hw := hG.1
  set L0 := Subfield.closure (tateSubring (K' := K') hw : Set E) with hL0
  have hTA' : ∀ z, Desingularization.LogResolution.DeckTransformations.TateSubring.MemTateAlgebra K' w z → z ∈ A := fun z ⟨ρ, h⟩ => hTA z ρ h
  obtain ⟨S, hSsub, hSspan, hSind⟩ := exists_linearIndependent L0 (Set.range b)
  haveI : Fintype S := ((Set.finite_range b).subset hSsub).fintype
  have hAspan : ∀ z ∈ A, z ∈ Submodule.span L0 (Set.range (Subtype.val : S → E)) := by
    intro z hz
    rw [Subtype.range_coe, hSspan]
    obtain ⟨d, hd, rfl⟩ := hspan z hz
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem (Submodule.span L0 (Set.range b)) (⟨d i, mem_closure_tateSubring_of_memTateAlgebra hw (hd i)⟩ : L0)
      (Submodule.subset_span ⟨i, rfl⟩)
    simpa [Subfield.smul_def] using this
  haveI hne : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h1 := hAspan 1 A.one_mem
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hv := linearIndependent_pthPowers_mul_mul (p := p) (L := L0) (basisVarMonomial u w) (fun α => mem_closure_tateSubring_of_memTateAlgebra hw (memTateAlgebra_basisVarMonomial hw α)) (Desingularization.LogResolution.DeckTransformations.PthPowers.eq_zero_of_sum_basisVarMonomial_mul_pow_eq_zero hO hG)
    (Subtype.val : S → E) hSind (cc α0 ^ p) (pow_ne_zero _ ha)
  let N : {β // β ≠ α0} × S → E := fun x => My x.1 * (x.2 : E) ^ p
  refine false_of_linearIndependent_prod_subset_span α0 _ hv N ?_
  rintro ⟨β, k⟩
  have hkA : (k : E) ∈ A := by
    obtain ⟨i, hi⟩ := hSsub k.2
    rw [← hi]; exact hbA i
  obtain ⟨d, hdA, hz⟩ := hgen (basisVarMonomial u w β * k) (A.mul_mem (hTA' _ (memTateAlgebra_basisVarMonomial hw β)) hkA)
  let dd : (Fin j → Fin p) × (Fin m → Fin p) → E := fun γ => d γ.1 γ.2
  have hz' : basisVarMonomial u w β * k = ∑ γ, My γ * dd γ ^ p := by rw [hz, Fintype.sum_prod_type]
  have e1 : ∀ γ, My γ * (cc α0 * dd γ - cc γ * dd α0) ^ p =
      cc α0 ^ p * (My γ * dd γ ^ p) - dd α0 ^ p * (My γ * cc γ ^ p) := by
    intro γ; rw [sub_pow_char, mul_pow, mul_pow]; ring
  have key : cc α0 ^ p * (basisVarMonomial u w β * k) =
      ∑ γ ∈ Finset.univ.erase α0, My γ * (cc α0 * dd γ - cc γ * dd α0) ^ p := by
    rw [Finset.sum_erase _ (by rw [mul_comm (cc α0) (dd α0), sub_self, zero_pow hp.out.ne_zero, mul_zero])]
    simp_rw [e1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel', mul_zero, sub_zero, hz']
  show cc α0 ^ p * (basisVarMonomial u w β * k) ∈ _
  rw [key]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ' : γ ≠ α0 := Finset.ne_of_mem_erase hγ
  have hg := hAspan _ (A.sub_mem (A.mul_mem haA (hdA γ.1 γ.2)) (A.mul_mem (hcA γ.1 γ.2) (hdA I0 J0)))
  have := mul_pow_mem_span_pthPowers (p := p) (Subtype.val : S → E) (My γ) hg
  exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨(⟨γ, hγ'⟩, k'), rfl⟩) this

end Desingularization.LogResolution.DeckTransformations
