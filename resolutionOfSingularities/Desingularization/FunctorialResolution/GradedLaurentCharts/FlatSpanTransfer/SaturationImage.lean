import Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.AdjoinSpan
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturationImage
section

variable {k : Type*} [Field k] {L L' : Type*} [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.mem_span_saturation_image (Ψf : L → L') (X : Subalgebra k L) (X' : Subalgebra k L') (ψ : X →+* X')
    (hψ : ∀ x : X, (ψ x : L') = Ψf x) (hfl : ψ.Flat) (t : L) (ht : t ∈ X) (t' : L') (htt : Ψf t = t')
    (G : Set L) (hG : G ⊆ X) (z : L') (hz : z ∈ X') (N : ℕ)
    (hzN : z * t' ^ N ∈ Submodule.span X' (Ψf '' G)) :
    z ∈ Submodule.span X'
      (Ψf '' {x | x ∈ X ∧ ∃ N : ℕ, ∃ y ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}, x * t ^ N = y}) := by
  let _ : Algebra X X' := ψ.toAlgebra
  have : Module.Flat X X' := hfl
  have hsm : ∀ (a : X) (y : X'), ((a • y : X') : L') = (ψ a : L') * y := fun a y => by
    rw [Algebra.smul_def, Subalgebra.coe_mul, RingHom.algebraMap_toAlgebra]
  have h := Submodule.mem_span_set'.mp hzN
  refine h.elim fun n hn => hn.elim fun c hc => hc.elim fun g hg => ?_
  choose γ hγ hγe using fun i => (g i).2
  have hg' : ∑ i, Ψf (γ i) * (c i : L') = z * t' ^ N := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, hγe, mul_comm]
  let tN : X := (⟨t, ht⟩ : X) ^ N
  let f : Option (Fin n) → X := fun o => o.elim tN (fun i => -(⟨γ i, hG (hγ i)⟩ : X))
  let xs : Option (Fin n) → X' := fun o => o.elim ⟨z, hz⟩ c
  have e1 : ((f none • xs none : X') : L') = t' ^ N * z := by
    show ((tN • (⟨z, hz⟩ : X') : X') : L') = _
    rw [hsm, map_pow, SubmonoidClass.coe_pow, hψ, htt]
  have e2 : ∀ i, ((f (some i) • xs (some i) : X') : L') = -(Ψf (γ i) * c i) := by
    intro i
    show (((-(⟨γ i, hG (hγ i)⟩ : X)) • c i : X') : L') = _
    rw [hsm, map_neg, NegMemClass.coe_neg, hψ, neg_mul]
  have hrel : ∑ o, f o • xs o = 0 := by
    apply Subtype.ext
    rw [Fintype.sum_option, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, e1,
      ZeroMemClass.coe_zero]
    simp only [e2]
    rw [Finset.sum_neg_distrib, hg']
    ring
  have htr : Module.IsTrivialRelation f xs :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine htr.elim fun K hK => hK.elim fun a ha => ha.elim fun y hy => ?_
  have hsat : ∀ j, (a none j : L) ∈
      {x | x ∈ X ∧ ∃ N : ℕ, ∃ y ∈ Submodule.span X {w | w ∈ G ∧ w ∈ X}, x * t ^ N = y} := by
    intro j
    refine ⟨(a none j).2, N, ∑ i, γ i * (a (some i) j : L), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun i _ => ?_
      have h1 := Submodule.smul_mem (Submodule.span X {w | w ∈ G ∧ w ∈ X}) (a (some i) j)
        (Submodule.subset_span (⟨hγ i, hG (hγ i)⟩ : γ i ∈ {w | w ∈ G ∧ w ∈ X}))
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, mul_comm] at h1
      exact h1
    · have hj := congrArg (fun w : X => (w : L)) (hy.2 j)
      simp only [Fintype.sum_option, AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum,
        Subalgebra.coe_mul, ZeroMemClass.coe_zero] at hj
      have hf0 : ((f none : X) : L) = t ^ N := SubmonoidClass.coe_pow _ _
      have hfs : ∀ i, ((f (some i) : X) : L) = -γ i := fun i => NegMemClass.coe_neg _
      simp only [hf0, hfs, neg_mul, Finset.sum_neg_distrib] at hj
      rw [mul_comm]
      exact (add_neg_eq_zero.mp hj)
  have hz' : z = ∑ j, ((a none j • y j : X') : L') := by
    have h1 := congrArg (fun w : X' => (w : L')) (hy.1 none)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    exact h1
  rw [hz']
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 := Submodule.smul_mem (Submodule.span X' (Ψf '' {x | x ∈ X ∧ ∃ N : ℕ, ∃ y ∈
    Submodule.span X {w | w ∈ G ∧ w ∈ X}, x * t ^ N = y})) (y j)
    (Submodule.subset_span ⟨_, hsat j, rfl⟩)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, mul_comm, ← hψ] at h1
  rw [hsm]
  exact h1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturationImage
