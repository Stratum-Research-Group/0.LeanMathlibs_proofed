import Foliation.AllRanks.Global.InvariantIdeals.DerivationExtensionToClosure

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts

section Fin

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

def evalAtFinset (K' : IntermediateField k E) (s : Finset K') : Derivation k E E →ₗ[E] (s → E) where
  toFun θ := fun g => θ ((g : K') : E)
  map_add' θ η := by
    ext g
    simp
  map_smul' c θ := by
    ext g
    simp

theorem der_finiteDimensional (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    (A : Subalgebra k K') (hfg : A.FG) (hfr : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    FiniteDimensional E (Derivation k E E) := by
  obtain ⟨s, hs⟩ := hfg
  have hinj : Function.Injective (evalAtFinset K' s) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro θ hθ
    have hgen : ∀ g ∈ s, θ ((g : K') : E) = 0 := fun g hg => congrFun hθ ⟨g, hg⟩
    have hA : ∀ a : K', a ∈ A → θ (a : E) = 0 := by
      intro a ha
      rw [← hs] at ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => exact hgen x hx
      | algebraMap r =>
        have : ((algebraMap k K' r : K') : E) = algebraMap k E r := rfl
        rw [this, Derivation.map_algebraMap]
      | add x y _ _ hx hy =>
        rw [IntermediateField.coe_add, map_add, hx, hy, add_zero]
      | mul x y _ _ hx hy =>
        rw [IntermediateField.coe_mul, Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    have hK' : ∀ x : K', θ (x : E) = 0 := by
      intro x
      obtain ⟨a, ha, b, hbA, hb0, rfl⟩ := hfr x
      have hb' : (b : E) ≠ 0 := fun h => hb0 (Subtype.ext h)
      have h1 : θ (a : E) = 0 := hA a ha
      have h2 : θ (b : E) = 0 := hA b hbA
      have hab : (a : E) = ((a / b : K') : E) * (b : E) := by
        rw [IntermediateField.coe_div]
        field_simp
      have h3 := congrArg θ hab
      rw [Derivation.leibniz, h1, h2, smul_zero, zero_add, smul_eq_mul] at h3
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact absurd h hb'
      · exact h
    exact derivation_ext_of_algebraic K hK θ 0 (fun a => by rw [hK' ⟨a, hKK' a.2⟩]; rfl)
  exact Module.Finite.of_injective (evalAtFinset K' s) hinj

theorem linearIndependent_extensions (K : IntermediateField k E) {ι : Type*} [Fintype ι] (D : ι → Derivation k K K)
    (hD : LinearIndependent K D) (θ : ι → Derivation k E E) (hθ : ∀ i, ∀ a : K, θ i (a : E) = ((D i a : K) : E)) :
    LinearIndependent E θ := by
  classical
  rw [Fintype.linearIndependent_iff] at hD ⊢
  intro e he
  let β := Module.Free.chooseBasis K E
  have hcoef : ∀ b, ∀ i, β.repr (e i) b = 0 := by
    intro b
    apply hD (fun i => β.repr (e i) b)
    ext a
    have h0 : ∑ i, e i * ((D i a : K) : E) = 0 := by
      have := congrArg (fun φ : Derivation k E E => φ (a : E)) he
      simpa [derivation_finsetSum_apply, hθ] using this
    have h1 : ∑ i, (D i a) • e i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Algebra.smul_def, mul_comm]
      rfl
    have h2 := congrArg (fun x => β.repr x b) h1
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
    rw [derivation_finsetSum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply]
    have h3 : ∑ x, (β.repr (e x)) b * (D x) a = 0 := by simpa [mul_comm] using h2
    rw [h3]
  intro i
  have : β.repr (e i) = 0 := by
    ext b
    simpa using hcoef b i
  simpa using this

set_option maxHeartbeats 950000 in
theorem finite_foliation_of_fg (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    (A : Subalgebra k K') (hfg : A.FG) (hfr : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (F : Submodule K (Derivation k K K)) : Module.Finite K F := by
  classical
  haveI := der_finiteDimensional K K' hK hKK' A hfg hfr
  have hrk : Module.rank K F ≤ (Module.finrank E (Derivation k E E) : Cardinal) := by
    apply rank_le
    intro t ht
    let D : t → Derivation k K K := fun i => ((i : F) : Derivation k K K)
    have hD : LinearIndependent K D := ht.map' F.subtype (Submodule.ker_subtype F)
    have hex : ∀ i : t, ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = ((D i a : K) : E) :=
      fun i => exists_derivation_extension K hK (D i)
    choose θ hθ using hex
    have := (linearIndependent_extensions K D hD θ hθ).fintype_card_le_finrank
    simpa using this
  exact Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrk (Cardinal.natCast_lt_aleph0))

theorem finite_foliation_of_isDivisorial (K K' : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (hKK' : K ≤ K')
    (μ : AddValuation K' (WithTop ℤ)) (hdiv : Statement.CompleteModels.IsDivisorial k μ) (F : Submodule K (Derivation k K K)) :
    Module.Finite K F := by
  obtain ⟨A, hfg, _, hfr, _⟩ := hdiv.2.2
  exact finite_foliation_of_fg K K' hK hKK' A hfg hfr F

end Fin

theorem lmu_le_span_of_dual_mem_general (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (K' : IntermediateField k E) (hKK' : K ≤ K') (μ : AddValuation K' (WithTop ℤ))
    (hdiv : Statement.CompleteModels.IsDivisorial k μ)
    (δ : Fin (Module.finrank K F) → Derivation k E E) (hδ : ∀ i, δ i ∈ extendedFoliation K F ∧ δ i ∈ derivationsPreserving K')
    (hind : LinearIndependent E δ) (hM : ∀ j, DualVectorMemLogFormSpan K' μ δ j) :
    foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ) := by
  haveI := finite_foliation_of_isDivisorial K K' hK hKK' μ hdiv F
  exact lmu_le_span_of_dual_mem k E K hK F K' μ hdiv δ hδ hind hM

end Foliation.AllRanks.Global.InvariantIdeals
