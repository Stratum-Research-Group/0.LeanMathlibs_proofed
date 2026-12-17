import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnected
open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen

variable {C N : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]

theorem apply_zero_of_mem_tensorSpectrum {x : N ⊗[C] N → ℝ} (hx : x ∈ tensorSpectrum C N N) : x 0 = 0 := by
  have := hx.2.2 0 0
  simpa using this

theorem apply_neg_one_of_mem_tensorSpectrum {x : N ⊗[C] N → ℝ} (hx : x ∈ tensorSpectrum C N N) : x (-1) = 1 := by
  have := hx.2.2 (-1) 1
  rw [TensorProduct.neg_tmul, Algebra.TensorProduct.one_def.symm] at this
  simpa using this

theorem apply_nonneg_of_mem_tensorSpectrum {x : N ⊗[C] N → ℝ} (hx : x ∈ tensorSpectrum C N N) (z : N ⊗[C] N) : 0 ≤ x z := by
  have h1 := hx.2.1 z (-z)
  have h2 : x (-z) = x z := by
    rw [show -z = -1 * z by ring, hx.1, apply_neg_one_of_mem_tensorSpectrum hx, one_mul]
  rw [add_neg_cancel, apply_zero_of_mem_tensorSpectrum hx, h2, max_self] at h1
  exact h1

theorem exists_forall_mem_tensorSpectrum_le (z : N ⊗[C] N) : ∃ M : ℝ, ∀ x ∈ tensorSpectrum C N N, x z ≤ M := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x hx => (apply_zero_of_mem_tensorSpectrum hx).le⟩
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun x hx => (hx.2.2 a b).le⟩
  | add y z hy hz =>
    obtain ⟨M₁, h₁⟩ := hy
    obtain ⟨M₂, h₂⟩ := hz
    exact ⟨max M₁ M₂, fun x hx => (hx.2.1 y z).trans (max_le_max (h₁ x hx) (h₂ x hx))⟩

theorem isClosed_tensorSpectrum : IsClosed (tensorSpectrum C N N) := by
  have e : tensorSpectrum C N N = (⋂ a, ⋂ b, {x : N ⊗[C] N → ℝ | x (a * b) = x a * x b}) ∩
      ((⋂ a, ⋂ b, {x : N ⊗[C] N → ℝ | x (a + b) ≤ max (x a) (x b)}) ∩
        ⋂ (a : N), ⋂ (b : N), {x : N ⊗[C] N → ℝ | x (a ⊗ₜ b) = ‖a‖ * ‖b‖}) := by
    ext x; simp [tensorSpectrum]
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (continuous_apply _) ((continuous_apply a).max (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) continuous_const

theorem isCompact_tensorSpectrum : IsCompact (tensorSpectrum C N N) := by
  choose M hM using (exists_forall_mem_tensorSpectrum_le (C := C) (N := N))
  have hK : IsCompact (Set.pi Set.univ fun z : N ⊗[C] N => Set.Icc (0 : ℝ) (M z)) :=
    isCompact_univ_pi fun z => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_tensorSpectrum ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun z => ⟨apply_nonneg_of_mem_tensorSpectrum hx z, hM z x hx⟩

def separableDiagonalLocus (C N : Type u) [NormedField C] [NormedField N] [NormedAlgebra C N] :
    Set (N ⊗[C] N → ℝ) :=
  {x | x ∈ tensorSpectrum C N N ∧ ∀ a : N, IsSeparable C a → x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0}

theorem exists_finset_isSeparable_of_isClopen (U : Set (N ⊗[C] N → ℝ)) (hU : IsClopen ((↑) ⁻¹' U : Set (tensorSpectrum C N N)))
    (x0 : N ⊗[C] N → ℝ) (hx0 : x0 ∈ separableDiagonalLocus C N) (hx0U : x0 ∈ U) (hconn : IsPreconnected (separableDiagonalLocus C N)) :
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ tensorSpectrum C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU.isOpen
  obtain ⟨O', hO', hOU'⟩ := isOpen_induced_iff.mp hU.compl.isOpen
  obtain ⟨F', hF', hFU'⟩ := isClosed_induced_iff.mp hU.compl.isClosed
  have memO : ∀ x (hx : x ∈ tensorSpectrum C N N), x ∈ O ↔ x ∈ U := fun x hx => by
    have := congrArg (fun S : Set (tensorSpectrum C N N) => (⟨x, hx⟩ : tensorSpectrum C N N) ∈ S) hOU
    simpa using this
  have memO' : ∀ x (hx : x ∈ tensorSpectrum C N N), x ∈ O' ↔ x ∉ U := fun x hx => by
    have := congrArg (fun S : Set (tensorSpectrum C N N) => (⟨x, hx⟩ : tensorSpectrum C N N) ∈ S) hOU'
    simpa using this
  have memF' : ∀ x (hx : x ∈ tensorSpectrum C N N), x ∈ F' ↔ x ∉ U := fun x hx => by
    have := congrArg (fun S : Set (tensorSpectrum C N N) => (⟨x, hx⟩ : tensorSpectrum C N N) ∈ S) hFU'
    simpa using this
  have step1 : separableDiagonalLocus C N ⊆ U := by
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn O O' hO hO' (fun x hx => by
        by_cases h : x ∈ U
        · exact Or.inl ((memO x hx.1).mpr h)
        · exact Or.inr ((memO' x hx.1).mpr h))
        (by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hx h1 h2
          exact (memO' x hx.1).mp h2 ((memO x hx.1).mp h1)) with h | h
    · exact fun x hx => (memO x hx.1).mp (h hx)
    · exact absurd hx0U ((memO' x0 hx0.1).mp (h hx0))
  by_contra hne
  push_neg at hne
  let ι := {a : N // IsSeparable C a}
  let t : ι → Set (N ⊗[C] N → ℝ) := fun a => {x | x (a.1 ⊗ₜ 1 - 1 ⊗ₜ a.1) = 0}
  have hK : IsCompact (tensorSpectrum C N N ∩ F') := isCompact_tensorSpectrum.inter_right hF'
  obtain ⟨x, ⟨hxS, hxF⟩, hxt⟩ := hK.inter_iInter_nonempty t
    (fun a => isClosed_eq (continuous_apply _) continuous_const) (fun u => by
      obtain ⟨x, hx, hxs, hxU⟩ := hne (u.map (Function.Embedding.subtype _)) (by
        intro a ha
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
        exact b.2)
      refine ⟨x, ⟨hx, (memF' x hx).mpr hxU⟩, ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      exact hxs i.1 (Finset.mem_map.mpr ⟨i, hi, rfl⟩))
  simp only [Set.mem_iInter] at hxt
  exact (memF' x hxS).mp hxF (step1 ⟨hxS, fun a ha => hxt ⟨a, ha⟩⟩)

end Desingularization.LogResolution.AlgClosedValuedFields.TensorSpectrumClopen
