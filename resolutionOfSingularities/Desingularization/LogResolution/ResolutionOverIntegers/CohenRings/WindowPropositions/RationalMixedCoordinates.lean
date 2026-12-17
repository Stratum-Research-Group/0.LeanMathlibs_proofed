import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TwoFamilyChains
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedCoordsLinearTerms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DerivationOfMixedCoordsPBasis
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModuloUnits
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
variable {k K : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K]

include k in
theorem one_lt_ringExpChar : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos (k := k)

omit [Desingularization.LogResolution.FFiniteCharPos k] in
theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨P, -, rfl⟩ := h
  exact fun f hf => Algebra.subset_adjoin (Or.inl hf)

omit [Desingularization.LogResolution.FFiniteCharPos k] in
theorem allCoords_mem {A : Subalgebra k K} {r : ℕ} {C : MixedCoordinates K r} (hE : MixedCoordsIsPBasisOfChart A C) (u) : C.allCoords u ∈ A := by
  have := hE.1 (finSumFinEquiv (Sum.map id finSumFinEquiv u))
  rcases u with u | u <;> simpa [MixedCoordinates.finCoords] using this

theorem mem_closure_pow_ringExpChar_union_allCoords {A R : Subalgebra k K} {r : ℕ} {C : MixedCoordinates K r} (hE : MixedCoordsIsPBasisOfChart A C) (hR : R ∈ spec A) :
    ∀ f ∈ R, f ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar K} ∪ Set.range C.allCoords) := by
  have hAR := le_of_mem_spec hR
  have hp := one_lt_ringExpChar (k := k) (K := K)
  have hA : ∀ a ∈ A, a ∈ Subring.closure ({x | ∃ g ∈ R, x = g ^ ringExpChar K} ∪ Set.range C.allCoords) := by
    obtain ⟨h, hpb⟩ := hE
    intro a ha
    obtain ⟨c, hc, -⟩ := hpb ⟨a, ha⟩
    have ha' : a = ∑ α, (c α : K) ^ ringExpChar k * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial C.finCoords α := by
      have := congrArg Subtype.val hc
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial] at this ⊢
      push_cast at this
      exact this
    rw [ha']
    refine sum_mem fun α _ => mul_mem (Subring.subset_closure (Or.inl ⟨c α, hAR (c α).2, by
      rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]⟩)) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
    exact Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  obtain ⟨P, hP, hRP⟩ := hR
  intro f hf
  have hf' := hf
  rw [hRP] at hf'
  clear hf
  induction hf' using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hA x hx
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
      have e : (b : K)⁻¹ = (b : K) ^ (ringExpChar K - 1) * ((b : K)⁻¹) ^ ringExpChar K := by
        obtain ⟨m, hm⟩ : ∃ m, ringExpChar K = m + 1 := ⟨ringExpChar K - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, one_mul]
      rw [e]
      refine mul_mem (pow_mem (hA _ b.2) _) (Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩))
      rw [hRP]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  | algebraMap c => exact hA _ (A.algebraMap_mem c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

omit [Desingularization.LogResolution.FFiniteCharPos k] in
theorem isRationalModulo_zero_of_eq_map {σ : Type} (R : Subalgebra k K) (P : MvPolynomial σ R) {F : MvPowerSeries σ K}
    (h : F = (MvPolynomial.map (R.val : R →+* K) P : MvPolynomial σ K)) : IsRationalModulo (R : Set K) 0 F := by
  classical
  refine ⟨1, MvPolynomial.map (R.val : R →+* K) P, 0, fun d => ?_, fun d => ?_, by simp, fun d => ?_, by simp [h]⟩
  · rw [MvPolynomial.coeff_one]; split_ifs
    exacts [R.one_mem, R.zero_mem]
  · rw [MvPolynomial.coeff_map]; exact (P.coeff d).2
  · rw [map_zero]; exact R.zero_mem
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModuloUnits

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.RationalModuloUnits

theorem rationalOfMixedCoordinates (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : RationalAtOfMixedTaylorPresentation κ := by
  intro K _ _ j F q A R r Cc T _ hE hT hq hR hRX h1
  have hAR := le_of_mem_spec hR
  have hall : ∀ u, Cc.allCoords u ∈ R := fun u => hAR (allCoords_mem hE u)
  obtain ⟨-, -, e, hX, hθ, hω⟩ := hq
  refine ⟨⟨one_lt_ringExpChar (k := κ), fun f hf => hf.1, fun f hf => Subring.closure_mono ?_ (mem_closure_pow_ringExpChar_union_allCoords hE hR f hf)⟩,
    fun m hm => ⟨1, ?_, isRationalModulo_zero_of_eq_map R 1 (by simp)⟩⟩
  · refine Set.union_subset_union_right _ ?_
    rintro _ ⟨u, rfl⟩
    refine ⟨hall u, ?_⟩
    rcases u with i | a | b
    · exact isRationalModulo_zero_of_eq_map R (MvPolynomial.C ⟨_, hall (.inl i)⟩) (by simpa [MixedCoordinates.allCoords] using hX i)
    · exact isRationalModulo_zero_of_eq_map R (MvPolynomial.C ⟨_, hall (.inr (.inl a))⟩ + MvPolynomial.C ⟨T, hAR hT⟩ *
        MvPolynomial.X (e (.inl a))) (by simpa [MixedCoordinates.allCoords] using hθ a)
    · exact isRationalModulo_zero_of_eq_map R (MvPolynomial.C ⟨_, hall (.inr (.inr b))⟩ + MvPolynomial.X (e (.inr b)))
        (by simpa [MixedCoordinates.allCoords] using hω b)
  · obtain ⟨-, n, hn⟩ := hm.2.2 (Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, h1⟩ : (1 : K) ∈ pullback F.X F.π R)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
    rw [one_pow, Subalgebra.smul_def, smul_eq_mul] at hc
    rw [div_one]
    exact ⟨hm.1, hm.2.1, by rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2⟩
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
