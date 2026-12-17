import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [hp : Fact p.Prime]

theorem finrank_frobeniusFieldRange_eq_of_finiteDimensional {K M : Type*} [Field K] [Field M] [CharP K p] [CharP M p] [Algebra K M]
    [FiniteDimensional K M] (e : ℕ) [FiniteDimensional (frobeniusFieldRange p K) K]
    (h : Module.finrank (frobeniusFieldRange p K) K = p ^ e) :
    FiniteDimensional (frobeniusFieldRange p M) M ∧ Module.finrank (frobeniusFieldRange p M) M = p ^ e := by
  set φ := algebraMap K M with hφ
  set C : Subfield M := φ.fieldRange with hCdef
  set A : Subfield M := (frobeniusFieldRange p K).map φ with hAdef
  have hC : C = (⊤ : Subfield K).map φ := φ.fieldRange_eq_map
  have hAC : A ≤ C := by
    rintro _ ⟨c, _, rfl⟩; exact RingHom.mem_fieldRange.2 ⟨c, rfl⟩
  have hAB : A ≤ frobeniusFieldRange p M := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := (mem_frobeniusFieldRange p).1 hc
    rw [map_pow]; exact pow_mem_frobeniusFieldRange p _
  have h1 : Subfield.relfinrank A C = p ^ e := by
    rw [hC, hAdef, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right, h]
  have hcomp : (frobenius M p).comp φ = φ.comp (frobenius K p) := by
    ext k; simp [frobenius_def, map_pow]
  have hA' : A = C.map (frobenius M p) := by
    rw [hC, Subfield.map_map, hcomp, ← Subfield.map_map, hAdef, frobeniusFieldRange, RingHom.fieldRange_eq_map]
  have hB' : frobeniusFieldRange p M = (⊤ : Subfield M).map (frobenius M p) := RingHom.fieldRange_eq_map _
  have h2 : Subfield.relfinrank A (frobeniusFieldRange p M) = Subfield.relfinrank C ⊤ := by
    rw [hA', hB', Subfield.relfinrank_map_map]
  have h3 := (Subfield.relfinrank_mul_relfinrank hAC (le_top : C ≤ ⊤)).trans
    (Subfield.relfinrank_mul_relfinrank hAB (le_top : frobeniusFieldRange p M ≤ ⊤)).symm
  rw [h1, h2] at h3
  have hfin : Module.Finite C M := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := M)
    have key : ∀ x ∈ Submodule.span K (s : Set M), x ∈ Submodule.span C (s : Set M) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul k y _ hy =>
        have : k • y = (⟨φ k, k, rfl⟩ : C) • y := by
          rw [Algebra.smul_def]; rfl
        rw [this]; exact Submodule.smul_mem _ _ hy
    exact ⟨⟨s, top_unique fun x _ => key x (by rw [hs]; trivial)⟩⟩
  have hr : 0 < Subfield.relfinrank C ⊤ := by
    rw [Subfield.relfinrank_top_right]; exact Module.finrank_pos
  have hs : Subfield.relfinrank (frobeniusFieldRange p M) ⊤ = p ^ e := by
    rw [mul_comm] at h3
    exact (Nat.eq_of_mul_eq_mul_left hr h3).symm
  rw [Subfield.relfinrank_top_right] at hs
  refine ⟨Module.finite_of_finrank_pos ?_, hs⟩
  rw [hs]; exact pow_pos hp.out.pos _

end Desingularization.LogResolution.PBasisDegree.PDegree
