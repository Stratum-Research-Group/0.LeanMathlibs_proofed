import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GeometricConnectedness
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum

variable {C N : Type u} [NormedField C] [NormedField N] [NormedAlgebra C N]

theorem zero_mem_spectrum {x : N ⊗[C] N → ℝ} (hx : x ∈ specPair C N N) : x 0 = 0 := by
  have := hx.2.2 0 0
  simpa using this

theorem neg_one_mem_spectrum {x : N ⊗[C] N → ℝ} (hx : x ∈ specPair C N N) : x (-1) = 1 := by
  have := hx.2.2 (-1) 1
  rw [TensorProduct.neg_tmul, Algebra.TensorProduct.one_def.symm] at this
  simpa using this

theorem spectrum_nonneg {x : N ⊗[C] N → ℝ} (hx : x ∈ specPair C N N) (z : N ⊗[C] N) : 0 ≤ x z := by
  have h1 := hx.2.1 z (-z)
  have h2 : x (-z) = x z := by
    rw [show -z = -1 * z by ring, hx.1, neg_one_mem_spectrum hx, one_mul]
  rw [add_neg_cancel, zero_mem_spectrum hx, h2, max_self] at h1
  exact h1

theorem bddAbove_spectrum (z : N ⊗[C] N) : ∃ M : ℝ, ∀ x ∈ specPair C N N, x z ≤ M := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, fun x hx => (zero_mem_spectrum hx).le⟩
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun x hx => (hx.2.2 a b).le⟩
  | add y z hy hz =>
    obtain ⟨M₁, h₁⟩ := hy
    obtain ⟨M₂, h₂⟩ := hz
    exact ⟨max M₁ M₂, fun x hx => (hx.2.1 y z).trans (max_le_max (h₁ x hx) (h₂ x hx))⟩

theorem isClosed_spectrum : IsClosed (specPair C N N) := by
  have e : specPair C N N = (⋂ a, ⋂ b, {x : N ⊗[C] N → ℝ | x (a * b) = x a * x b}) ∩
      ((⋂ a, ⋂ b, {x : N ⊗[C] N → ℝ | x (a + b) ≤ max (x a) (x b)}) ∩
        ⋂ (a : N), ⋂ (b : N), {x : N ⊗[C] N → ℝ | x (a ⊗ₜ b) = ‖a‖ * ‖b‖}) := by
    ext x; simp [specPair]
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (continuous_apply _) ((continuous_apply a).max (continuous_apply b))
  · exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) continuous_const

theorem isCompact_spectrum : IsCompact (specPair C N N) := by
  choose M hM using (bddAbove_spectrum (C := C) (N := N))
  have hK : IsCompact (Set.pi Set.univ fun z : N ⊗[C] N => Set.Icc (0 : ℝ) (M z)) :=
    isCompact_univ_pi fun z => isCompact_Icc
  refine hK.of_isClosed_subset isClosed_spectrum ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  exact fun z => ⟨spectrum_nonneg hx z, hM z x hx⟩

def maximalSubring (C N : Type u) [NormedField C] [NormedField N] [NormedAlgebra C N] :
    Set (N ⊗[C] N → ℝ) :=
  {x | x ∈ specPair C N N ∧ ∀ a : N, IsSeparable C a → x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0}

theorem exists_reduction (U : Set (N ⊗[C] N → ℝ)) (hU : IsClopen ((↑) ⁻¹' U : Set (specPair C N N)))
    (x0 : N ⊗[C] N → ℝ) (hx0 : x0 ∈ maximalSubring C N) (hx0U : x0 ∈ U) (hconn : IsPreconnected (maximalSubring C N)) :
    ∃ s : Finset N, (∀ a ∈ s, IsSeparable C a) ∧
      ∀ x ∈ specPair C N N, (∀ a ∈ s, x (a ⊗ₜ 1 - 1 ⊗ₜ a) = 0) → x ∈ U := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU.isOpen
  obtain ⟨O', hO', hOU'⟩ := isOpen_induced_iff.mp hU.compl.isOpen
  obtain ⟨F', hF', hFU'⟩ := isClosed_induced_iff.mp hU.compl.isClosed
  have memO : ∀ x (hx : x ∈ specPair C N N), x ∈ O ↔ x ∈ U := fun x hx => by
    have := congrArg (fun S : Set (specPair C N N) => (⟨x, hx⟩ : specPair C N N) ∈ S) hOU
    simpa using this
  have memO' : ∀ x (hx : x ∈ specPair C N N), x ∈ O' ↔ x ∉ U := fun x hx => by
    have := congrArg (fun S : Set (specPair C N N) => (⟨x, hx⟩ : specPair C N N) ∈ S) hOU'
    simpa using this
  have memF' : ∀ x (hx : x ∈ specPair C N N), x ∈ F' ↔ x ∉ U := fun x hx => by
    have := congrArg (fun S : Set (specPair C N N) => (⟨x, hx⟩ : specPair C N N) ∈ S) hFU'
    simpa using this
  have step1 : maximalSubring C N ⊆ U := by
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
  have hK : IsCompact (specPair C N N ∩ F') := isCompact_spectrum.inter_right hF'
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

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ClopenSpectrum
