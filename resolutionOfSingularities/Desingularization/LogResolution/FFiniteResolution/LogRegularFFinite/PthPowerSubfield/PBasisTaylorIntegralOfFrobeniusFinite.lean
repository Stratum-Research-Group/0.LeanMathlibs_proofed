import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubringFiniteness
open MvPowerSeries Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LogCoordinateClosure

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem zpow_mem_of_mem_of_inv_mem {T : Subring K} (x : K) (hx : x ∈ T) (hi : x⁻¹ ∈ T) (n : ℤ) : x ^ n ∈ T := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact T.pow_mem hx m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact T.pow_mem hi m

private theorem prod_zpow_mem_closure_pow_union_logCoordinates (p : ℕ) [Fact p.Prime] {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)
    (a : Fin r → ℤ) :
    ((∏ i, e i ^ a i : Kˣ) : K) ∈ Subring.closure ({x | ∃ b : K, x = b ^ p} ∪ Set.range (logCoordinates e y W)) := by
  set T := Subring.closure ({x | ∃ b : K, x = b ^ p} ∪ Set.range (logCoordinates e y W))
  have he : ∀ i, (e i : K) ∈ T := fun i => Subring.subset_closure (Or.inr ⟨Sum.inl i, rfl⟩)
  have hei : ∀ i, ((e i : K))⁻¹ ∈ T := by
    intro i
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have h0 : (e i : K) ≠ 0 := (e i).ne_zero
    have key : ∀ m : ℕ, (e i : K) ^ m * ((e i : K)⁻¹) ^ (m + 1) = ((e i : K))⁻¹ := fun m => by
      rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
    have h2 := key (p - 1)
    rw [Nat.sub_add_cancel hp1] at h2
    rw [← h2]
    exact T.mul_mem (T.pow_mem (he i) _) (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
  rw [Units.coe_prod]
  exact T.prod_mem fun i _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_mem_of_mem_of_inv_mem _ (he i) (hei i) _

theorem isPBasis_and_coeffsIn_of_subset_closure (p : ℕ) [Fact p.Prime] [CharP k p] (A : Subalgebra k K) {r c d : ℕ}
    (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hfrac : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hgen : (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ p} ∪
      {f | ∃ a ∈ Q, f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y ∪ Set.range W))
    (hmono : ∀ a ∈ Q, ((∏ i, e i ^ a i : Kˣ) : K) ∈ A) (hy : ∀ i, y i ∈ A) (hW : ∀ i, W i ∈ A)
    (hD : HasPDegree p K (r + c + d)) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates e y W) ∧
    ∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ →
      ∀ f ∈ A, CoeffsIn (A : Set K) (τ f) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set G : Set K := {f | ∃ a ∈ Q, f = ((∏ i, e i ^ a i : Kˣ) : K)} ∪ Set.range y ∪ Set.range W with hGdef
  have hgen' : ((A.toSubring : Subring K) : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A.toSubring, x = a ^ p} ∪ G) := by
    intro x hx
    have h1 := hgen hx
    simp only [hGdef, Set.union_assoc] at h1 ⊢
    exact h1
  refine ⟨?_, ?_⟩
  · refine Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield.isPBasis_of_forall_mem_closure p (logCoordinates e y W) (r + c + d) (by simp [add_assoc]) hD ?_
    refine Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubfield.forall_mem_closure_pow_union_range_of_subset_closure p (logCoordinates e y W) A.toSubring G hfrac hgen' ?_
    rintro g ((⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact prod_zpow_mem_closure_pow_union_logCoordinates p e y W a
    · exact Subring.subset_closure (Or.inr ⟨Sum.inr (Sum.inl i), rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨Sum.inr (Sum.inr i), rfl⟩)
  · intro τ hτ f hf
    refine Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients.coeff_mem_of_subset_closure p A.toSubring G hgen' τ.toRingHom (fun f => hτ.1 f) ?_ f hf
    rintro g ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients.coeff_map_prod_zpow_mem A.toSubring e a (hmono a ha) Sum.inl τ.toRingHom (fun i => hτ.2.1 i)
    · intro dd
      have h := hτ.2.2.1 i
      change coeff dd (τ (y i)) ∈ A.toSubring
      rw [h]
      exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients.coeff_C_add_X_mem A.toSubring (y i) (hy i) _ dd
    · intro dd
      have h := hτ.2.2.2 i
      change coeff dd (τ (W i)) ∈ A.toSubring
      rw [h]
      exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LowDegreeCoefficients.coeff_C_add_X_mem A.toSubring (W i) (hW i) _ dd

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LogCoordinateClosure

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

universe u

theorem logChartRingPBasisTaylorIntegral_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    LogChartRingPBasisTaylorIntegral k := by
  intro K _ _ π A r c d e Q y W a₀ hch
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have hPA := hch.2.2.2.2.1.1
  have hG := hch.2.2.2.2.1.2
  have hD := hch.2.2.2.2.2.1
  unfold IsGeneratedByPthPowersAndMonomials at hG
  rw [hq] at hG hD ⊢
  exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LogCoordinateClosure.isPBasis_and_coeffsIn_of_subset_closure p A e Q y W hch.1.2.1 hG
    (fun a ha => hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))))
    (fun i => hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
    (fun i => hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))) hD

theorem logCoordPBasisTaylorIntegralOfFG_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    LogCoordPBasisTaylorIntegralOfFG k := by
  intro K _ _ π R hpt C
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hq : ringExpChar K = p := ringExpChar.eq K p
  obtain ⟨A, hAfg, hAfrac, P, hP, rfl⟩ := hpt
  have hfin := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.PthPowerSubring.finite_subringOfPowers_localizationAt p A hAfg P hP
  have hgen := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.ModuleFiniteClosure.subset_closure_pow_monomials_of_moduleFinite p C hfin
  have hAR : ∀ x ∈ A, x ∈ Desingularization.LogRegularModels.localizationAt A P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfrac : ∀ x : K, ∃ a ∈ Desingularization.LogRegularModels.localizationAt A P, ∃ b ∈ Desingularization.LogRegularModels.localizationAt A P, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAfrac x
    exact ⟨a, hAR a ha, b, hAR b hb, hb0, rfl⟩
  have hres : IsResidueFieldPBasis p (Desingularization.LogRegularModels.localizationAt A P) C.W := hq ▸ C.res
  have hD : HasPDegree p K (C.r + C.c + C.d) := hq ▸ C.dim
  have main := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LogCoordinateClosure.isPBasis_and_coeffsIn_of_subset_closure p (Desingularization.LogRegularModels.localizationAt A P) C.e C.Q C.y C.W hfrac hgen
    (fun a ha => Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LocalRingParameters.laurentMonomial_mem_of_mem_monoid C ha) (fun i => (Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PthPowerFiniteness.LocalRingParameters.parameters_mem_nonUnits C i).1) hres.1 hD
  refine ⟨?_, ?_⟩
  · unfold IsGeneratedByPthPowersAndMonomials
    rw [hq]
    exact hgen
  · rw [hq]
    exact main

theorem logCoordPBasisTaylorIntegral_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    LogCoordPBasisTaylorIntegral k := fun K _ _ π R hpt =>
  logCoordPBasisTaylorIntegralOfFG_of_frobeniusFinite k p K π R (hpt.elim fun A hA => ⟨A, hA.1.1, hA.1.2.1, hA.2⟩)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
