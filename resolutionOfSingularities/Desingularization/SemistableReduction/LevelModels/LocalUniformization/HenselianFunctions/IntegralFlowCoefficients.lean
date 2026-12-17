import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CastChart

theorem coeff_mem_of_mul_prod_eq_one {Ω : Type u} [Field Ω] (R : Subring Ω) {ι : Type} (s : Finset ι) (w : ι → PowerSeries Ω)
    (hw : ∀ i ∈ s, ∀ e, PowerSeries.coeff e (w i) ∈ R) (h0 : ∀ i ∈ s, PowerSeries.constantCoeff (w i) = 1)
    (V : PowerSeries Ω) (hV : V * ∏ i ∈ s, w i = 1) : ∀ e, PowerSeries.coeff e V ∈ R := by
  classical
  let w' : ι → PowerSeries R := fun i => PowerSeries.mk fun e =>
    if h : PowerSeries.coeff e (w i) ∈ R then ⟨PowerSeries.coeff e (w i), h⟩ else 0
  have hmap : ∀ i ∈ s, PowerSeries.map R.subtype (w' i) = w i := by
    intro i hi
    ext e
    simp [w', hw i hi e]
  have hW : PowerSeries.map R.subtype (∏ i ∈ s, w' i) = ∏ i ∈ s, w i := by
    rw [map_prod]
    exact Finset.prod_congr rfl hmap
  have hc : PowerSeries.constantCoeff (∏ i ∈ s, w' i) = 1 := by
    apply R.subtype_injective
    have e1 : R.subtype (PowerSeries.constantCoeff (∏ i ∈ s, w' i)) =
        PowerSeries.constantCoeff (PowerSeries.map R.subtype (∏ i ∈ s, w' i)) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map]
    rw [e1, hW, map_prod, Finset.prod_eq_one h0, map_one]
  obtain ⟨U, hU⟩ : IsUnit (∏ i ∈ s, w' i) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hc]; exact isUnit_one)
  have hVU : V = PowerSeries.map R.subtype ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
    have e2 : (∏ i ∈ s, w i) * PowerSeries.map R.subtype ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = 1 := by
      rw [← hW, ← hU, ← map_mul, Units.mul_inv, map_one]
    calc V = V * ((∏ i ∈ s, w i) * PowerSeries.map R.subtype ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
            rw [e2, mul_one]
      _ = PowerSeries.map R.subtype ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
            rw [← mul_assoc, hV, one_mul]
  intro e
  rw [hVU, PowerSeries.coeff_map]
  exact (PowerSeries.coeff e ((U⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)).2

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {y : Ω} (hy : y ∈ C.R) : y ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hy' : y ∈ (C.R : Set Ω) := hy
  rw [hR] at hy'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hy'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem coeff_div_complementCoord_mem_ring_of_flowCoeffsIntegral {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : Ω) (h : FlowCoeffsIntegral A C z)
    (f : L) (hf : (f : Ω) = C.x0) (e : ℕ) : z ^ e * A.coeff e f / C.x0 ∈ C.R := by
  classical
  have hπ : algebraMap k Ω C.π ≠ 0 := fun h0 => C.pi_ne ((map_eq_zero _).1 h0)
  have hx : ∀ i, C.x i ≠ 0 := fun i h0 => hπ (by
    rw [← C.prod_eq, Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero])
  let S : L →+* PowerSeries Ω :=
    (PowerSeries.rescale z).comp ((PowerSeries.map (algebraMap L Ω)).comp A.τ.toRingHom)
  have hS : ∀ (g : L) (e : ℕ), PowerSeries.coeff e (S g) = z ^ e * A.coeff e g := by
    intro g e
    simp only [S, RingHom.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
    rfl
  let fi : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_ring C (C.x_mem i).1⟩
  have hprod : f * ∏ i, fi i = algebraMap k L C.π := by
    apply Subtype.ext
    have e1 : ((f * ∏ i, fi i : L) : Ω) = (f : Ω) * ∏ i, ((fi i : L) : Ω) := by
      push_cast; rfl
    rw [e1, hf]
    exact C.prod_eq
  have hSπ : S (algebraMap k L C.π) = PowerSeries.C (algebraMap k Ω C.π) := by
    ext e
    rw [hS]
    have e1 : A.τ (algebraMap k L C.π) = PowerSeries.C (algebraMap k L C.π) := by
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
    have e2 : A.coeff e (algebraMap k L C.π) =
        ((PowerSeries.coeff e (PowerSeries.C (algebraMap k L C.π)) : L) : Ω) := by
      show ((PowerSeries.coeff e (A.τ (algebraMap k L C.π)) : L) : Ω) = _
      rw [e1]
    rw [e2, PowerSeries.coeff_C, PowerSeries.coeff_C]
    by_cases he : e = 0
    · subst he; simp
    · simp [he]
  have hV : (PowerSeries.C C.x0⁻¹ * S f) * ∏ i ∈ Finset.univ, (PowerSeries.C (C.x i)⁻¹ * S (fi i)) = 1 := by
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm, ← map_prod S, ← map_mul S, hprod, hSπ, ← map_prod, ← map_mul,
      ← map_mul, ← C.prod_eq, Finset.prod_inv_distrib, ← mul_inv,
      inv_mul_cancel₀ (by rw [C.prod_eq]; exact hπ), map_one]
  have key := coeff_mem_of_mul_prod_eq_one C.R.toSubring Finset.univ (fun i => PowerSeries.C (C.x i)⁻¹ * S (fi i))
    (fun i _ e => by
      rw [PowerSeries.coeff_C_mul, hS, mul_comm, ← div_eq_mul_inv]
      exact h.2 i (fi i) rfl e)
    (fun i _ => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul, hS, pow_zero, one_mul]
      have e0 : A.coeff 0 (fi i) = C.x i := by
        have := A.τ0 (fi i)
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
        show ((PowerSeries.coeff 0 (A.τ (fi i)) : L) : Ω) = _
        rw [this]
      rw [e0, inv_mul_cancel₀ (hx i)])
    _ hV e
  rw [PowerSeries.coeff_C_mul, hS, mul_comm, ← div_eq_mul_inv] at key
  exact key

end CastChart
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
