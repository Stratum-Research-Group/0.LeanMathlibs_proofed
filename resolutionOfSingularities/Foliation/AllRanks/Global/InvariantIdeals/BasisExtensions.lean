import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverSpanTools

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification
open Statement.CompleteModels
open Statement.RationalCharts

section Basis

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_extensions_of_basis [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C) {n : ℕ}
    (b : Module.Basis (Fin n) C (foliationLogDerivations K F C P)) :
    ∃ θ : Fin n → Derivation k E E, ∀ i, θ i ∈ foliationLogDerivationExtensions K F C P ∧
      ∀ c : C, θ i c = (((b i : Derivation k C C) c : C) : E) := by
  choose θ hθ using fun i => (tsharp_existsUnique_ext K hK F C P hKC (b i : Derivation k C C) (b i).2).exists
  exact ⟨θ, hθ⟩

theorem eq_sum_smul_of_basis_extensions [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C) {n : ℕ}
    (b : Module.Basis (Fin n) C (foliationLogDerivations K F C P)) (θ : Fin n → Derivation k E E)
    (hθ : ∀ i, θ i ∈ foliationLogDerivationExtensions K F C P ∧ ∀ c : C, θ i c = (((b i : Derivation k C C) c : C) : E))
    (η : Derivation k E E) (hη : η ∈ foliationLogDerivationExtensions K F C P) : ∃ a : Fin n → C, η = ∑ i, (a i : E) • θ i := by
  obtain ⟨-, hηC, -⟩ := (mem_foliationLogDerivationExtensions_iff K F C P η).1 hη
  set δ : foliationLogDerivations K F C P := ⟨restrictDerivationSubalgebra C η hηC, restrictDerivationSubalgebra_mem_foliationLogDerivations K F C P η hη hηC⟩ with hδ
  refine ⟨fun i => b.repr δ i, ?_⟩
  apply derivation_ext_of_agree_on_chart K hK C hKC
  intro c hc
  have h1 : η c = (((δ : Derivation k C C) ⟨c, hc⟩ : C) : E) := rfl
  have h2 : (((δ : Derivation k C C) ⟨c, hc⟩ : C) : E) =
      ((((∑ i, b.repr δ i • b i : foliationLogDerivations K F C P) : Derivation k C C) ⟨c, hc⟩ : C) : E) := by
    rw [b.sum_repr δ]
  rw [h1, h2, derivation_finsetSum_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [(hθ i).2 ⟨c, hc⟩]

set_option maxHeartbeats 800000 in
theorem linearIndependent_basis_extensions [CharZero k] (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (P : Set E) {n : ℕ} (b : Module.Basis (Fin n) C (foliationLogDerivations K F C P)) (θ : Fin n → Derivation k E E)
    (hθ : ∀ i, θ i ∈ foliationLogDerivationExtensions K F C P ∧ ∀ c : C, θ i c = (((b i : Derivation k C C) c : C) : E)) :
    LinearIndependent E θ := by
  classical
  have hDP : ∀ i, θ i ∈ derivationsPreserving (fractionFieldIn C) := fun i x hx =>
    der_mem_fractionFieldIn C (θ i) ((mem_foliationLogDerivationExtensions_iff K F C P (θ i)).1 (hθ i).1).2.1 hx
  refine linearIndependent_extensions (fractionFieldIn C) (fun i => restrictDerivationSubfield (fractionFieldIn C) (θ i) (hDP i)) ?_ θ (fun i a => rfl)
  have hbli := Fintype.linearIndependent_iff.1 b.linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨d, hd, hd0, hdg⟩ := exists_common_denominator C (Finset.univ.image (fun j => (g j : E)))
    (by intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact (g j).2)
  have ha : ∀ j, d * (g j : E) ∈ C := fun j => hdg _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  set a : Fin n → C := fun j => ⟨d * g j, ha j⟩ with hadef
  have hsum : ∑ j, a j • b j = 0 := by
    apply Subtype.ext
    apply Derivation.ext
    intro c
    apply Subtype.ext
    have h1 := congrArg (fun D : Derivation k (fractionFieldIn C) (fractionFieldIn C) =>
      ((D ⟨(c : E), mem_fractionFieldIn_of_mem C c.2⟩ : fractionFieldIn C) : E)) hg
    simp only [derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at h1
    push_cast at h1
    simp only [Submodule.coe_sum, Submodule.coe_smul, derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Derivation.zero_apply]
    push_cast
    have h3 : ∀ j, (((b j : Derivation k C C) c : C) : E) = θ j c := fun j => ((hθ j).2 c).symm
    simp only [h3, hadef]
    have h4 : ∑ j, d * (g j : E) * θ j c = d * ∑ j, (g j : E) * θ j c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    rw [h4]
    have h5 : ∑ j, (g j : E) * θ j c = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rfl
    rw [h5, mul_zero]
  have h6 := hbli a hsum i
  have h7 : d * (g i : E) = 0 := congrArg Subtype.val h6
  rcases mul_eq_zero.1 h7 with h | h
  · exact absurd h hd0
  · exact Subtype.ext h

theorem linearIndependent_restrictDerivationSubalgebra [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) {C' : Subalgebra k E}
    (hKC' : K ≤ fractionFieldIn C') {n : ℕ} (θ : Fin n → Derivation k E E) (hli : LinearIndependent E θ)
    (hpres : ∀ i, ∀ c ∈ C', θ i c ∈ C') :
    LinearIndependent C' (fun i => restrictDerivationSubalgebra C' (θ i) (hpres i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : ∑ j, (c j : E) • θ j = 0 := by
    apply derivation_ext_of_agree_on_chart K hK C' hKC'
    intro x hx
    have h1 := congrArg (fun D : Derivation k C' C' => ((D ⟨x, hx⟩ : C') : E)) hc
    simp only [derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply] at h1
    push_cast at h1
    rw [derivation_finsetSum_apply, Derivation.zero_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
    rw [← h1]
    rfl
  have := (Fintype.linearIndependent_iff.1 hli) (fun j => (c j : E)) h0 i
  exact Subtype.ext this

theorem exists_mem_span_restrictDerivationSubalgebra_of_mem_derivationSpan {C' : Subalgebra k E} {n : ℕ} (θ : Fin n → Derivation k E E)
    (hpres : ∀ i, ∀ c ∈ C', θ i c ∈ C') (η : Derivation k E E) (hη : η ∈ derivationSpan (C' : Set E) (Set.range θ)) :
    ∃ δ ∈ Submodule.span C' (Set.range fun i => restrictDerivationSubalgebra C' (θ i) (hpres i)), ∀ c : C', η c = ((δ c : C') : E) := by
  obtain ⟨m, c, η', hc, hη', rfl⟩ := hη
  choose idx hidx using hη'
  refine ⟨∑ j, (⟨c j, hc j⟩ : C') • restrictDerivationSubalgebra C' (θ (idx j)) (hpres _), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx j, rfl⟩))
  · intro x
    rw [derivation_finsetSum_apply, derivation_finsetSum_apply]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← hidx j]
    rfl

end Basis

end Foliation.AllRanks.Global.InvariantIdeals
