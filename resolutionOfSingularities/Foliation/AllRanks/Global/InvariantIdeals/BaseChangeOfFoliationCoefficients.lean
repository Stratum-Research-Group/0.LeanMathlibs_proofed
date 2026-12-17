import Foliation.AllRanks.Global.InvariantIdeals.FiniteDimensionalFoliation

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts

section KF

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

set_option maxHeartbeats 1000000 in
theorem exists_extension_basis (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) [Module.Finite K F] :
    ∃ (D : Fin (Module.finrank K F) → Derivation k K K) (θ : Fin (Module.finrank K F) → Derivation k E E),
      (∀ i, D i ∈ F) ∧ LinearIndependent K D ∧ (∀ i, ∀ a : K, θ i (a : E) = ((D i a : K) : E)) ∧
      LinearIndependent E θ ∧ extendedFoliation K F = Submodule.span E (Set.range θ) := by
  classical
  haveI : Module.Free K F := Module.Free.of_divisionRing K F
  let b := Module.finBasis K F
  let D : Fin (Module.finrank K F) → Derivation k K K := fun i => (b i : Derivation k K K)
  have hD : LinearIndependent K D := b.linearIndependent.map' F.subtype (Submodule.ker_subtype F)
  have hex : ∀ i, ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = ((D i a : K) : E) :=
    fun i => exists_derivation_extension K hK (D i)
  choose θ hθ using hex
  have hind : LinearIndependent E θ := linearIndependent_extensions K D hD θ hθ
  refine ⟨D, θ, fun i => (b i).2, hD, hθ, hind, le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.2
    rintro η ⟨Dη, hDη, hη⟩
    let c := b.repr ⟨Dη, hDη⟩
    have hDsum : (⟨Dη, hDη⟩ : F) = ∑ i, c i • b i := (b.sum_repr ⟨Dη, hDη⟩).symm
    have heq : η = ∑ i, ((c i : K) : E) • θ i := by
      apply derivation_ext_of_algebraic K hK
      intro a
      rw [hη]
      have : Dη = ∑ i, c i • D i := by
        have := congrArg Subtype.val hDsum
        simpa using this
      rw [this, derivation_finsetSum_apply, derivation_finsetSum_apply]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, hθ, MulMemClass.coe_mul]
    rw [heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨D i, (b i).2, hθ i⟩

theorem coeffs_mem_of_derivationsPreserving (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    {ι : Type*} [Fintype ι] (D : ι → Derivation k K K) (θ : ι → Derivation k E E)
    (hθ : ∀ i, ∀ a : K, θ i (a : E) = ((D i a : K) : E)) (hind : LinearIndependent E θ)
    (e : ι → E) (hpres : ∑ i, e i • θ i ∈ derivationsPreserving K') : ∀ i, e i ∈ K' := by
  classical
  have h1 : LinearIndepOn K' id ({1} : Set E) := (linearIndepOn_singleton_iff (R := K') (v := id) (i := (1 : E))).2 one_ne_zero
  let β := Module.Basis.extend h1
  have hβ : ∀ x, β x = (x : E) := fun x => by simp [β]
  let one : h1.extend (Set.subset_univ _) := ⟨1, h1.subset_extend _ (Set.mem_singleton 1)⟩
  have hβone : β one = 1 := hβ one

  have hzero : ∀ b, b ≠ one → ∀ i, β.repr (e i) b = 0 := by
    intro b hb
    rw [Fintype.linearIndependent_iff] at hind
    intro i0
    suffices hs : ∑ i, ((β.repr (e i) b : K') : E) • θ i = 0 by
      have := hind (fun i => ((β.repr (e i) b : K') : E)) hs i0
      exact_mod_cast this
    apply derivation_ext_of_algebraic K hK
    intro a
    rw [Derivation.zero_apply, derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, hθ]

    have hmem : (∑ i, e i • θ i) (a : E) ∈ K' := hpres (a : E) (hKK' a.2)
    rw [derivation_finsetSum_apply] at hmem
    simp only [Derivation.smul_apply, smul_eq_mul, hθ] at hmem
    let d : ι → K' := fun i => ⟨((D i a : K) : E), hKK' (D i a).2⟩
    have hsum : (∑ i, d i • e i : E) = ((⟨_, hmem⟩ : K') : E) := by
      simp only [Algebra.smul_def]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_comm]
      rfl
    have hrep : β.repr (∑ i, d i • e i : E) b = 0 := by
      rw [hsum]
      have : (((⟨_, hmem⟩ : K') : E)) = (⟨_, hmem⟩ : K') • β one := by
        rw [hβone, Algebra.smul_def, mul_one]
        rfl
      rw [this, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hb),
        smul_zero]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul] at hrep
    have := congrArg (fun x : K' => (x : E)) hrep
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [d, mul_comm]
  intro i
  have hrepr : β.repr (e i) = Finsupp.single one (β.repr (e i) one) := by
    ext b
    by_cases hb : b = one
    · subst hb
      simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hb), hzero b hb i]
  have : e i = ((β.repr (e i) one : K') : E) := by
    conv_lhs => rw [← β.repr.symm_apply_apply (e i), hrepr]
    rw [Module.Basis.repr_symm_single, hβone, Algebra.smul_def, mul_one]
    rfl
  rw [this]
  exact (β.repr (e i) one).2

end KF

end Foliation.AllRanks.Global.InvariantIdeals
