import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

variable {σ : Type*} {R : Type*} [CommRing R]

noncomputable abbrev augmentationIdeal (σ : Type*) (R : Type*) [CommRing R] : Ideal (MvPowerSeries σ R) :=
  RingHom.ker (constantCoeff (σ := σ) (R := R))

theorem constantCoeff_subst_of_constantCoeff_eq_zero {τ : Type*} [Finite σ] {E : σ → MvPowerSeries τ R}
    (hE : ∀ i, constantCoeff (E i) = 0) (F : MvPowerSeries σ R) :
    constantCoeff (subst E F) = constantCoeff F := by
  have ha : HasSubst E := hasSubst_of_constantCoeff_zero hE
  have hF : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  have h2 : constantCoeff (F - C (constantCoeff F)) = 0 := by simp
  conv_lhs => rw [hF]
  rw [subst_add ha, map_add, constantCoeff_subst_eq_zero ha hE h2, add_zero]
  rw [← coe_substAlgHom ha, c_eq_algebraMap, AlgHom.commutes, ← c_eq_algebraMap]
  simp

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement

open MvPowerSeries

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isUnit_finset_prod_of_forall_isUnit {M : Type*} [CommMonoid M] {ι : Type*} (s : Finset ι) (f : ι → M)
    (hf : ∀ i, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one (fun i _ => hf i)

theorem exists_prod_pow_eq_teichmuller_mul_unit {ι : Type*} [Fintype ι] (g : ι → WittVector p O) (b : ι → ℕ) (c : ι → O)
    (hg : ∀ i, b i ≠ 0 → ∃ w : WittVector p O, IsUnit w ∧
      g i = WittVector.teichmuller p (c i) * w) :
    ∃ W : WittVector p O, IsUnit W ∧
      ∏ i, g i ^ b i = WittVector.teichmuller p (∏ i, c i ^ b i) * W := by
  have : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      g i ^ b i = WittVector.teichmuller p (c i ^ b i) * w := by
    intro i
    by_cases hb : b i = 0
    · exact ⟨1, isUnit_one, by simp [hb]⟩
    · obtain ⟨w, hw, he⟩ := hg i hb
      exact ⟨w ^ b i, hw.pow _, by rw [he, mul_pow, map_pow]⟩
  choose w hw he using this
  refine ⟨∏ i, w i, isUnit_finset_prod_of_forall_isUnit _ _ hw, ?_⟩
  rw [Finset.prod_congr rfl (fun i _ => he i), Finset.prod_mul_distrib, map_prod]

theorem v_eq_one_of_isUnit (V : PerfectCompleteValuation p O) {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h1 : V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 := V.le_one (u : O)
  have h3 := V.le_one ((u⁻¹ : Oˣ) : O)
  refine le_antisymm h2 ?_
  calc (1 : NNReal) = V.v (u : O) * V.v ((u⁻¹ : Oˣ) : O) := h1.symm
    _ ≤ V.v (u : O) := mul_le_of_le_one_right' h3

theorem v_eq_of_teichmuller_mul_unit_eq (V : PerfectCompleteValuation p O) {c c' : O} {W W' : WittVector p O} (hW : IsUnit W)
    (hW' : IsUnit W')
    (h : WittVector.teichmuller p c * W = WittVector.teichmuller p c' * W') :
    V.v c = V.v c' := by
  have h0 := congrArg (WittVector.constantCoeff (p := p) (R := O)) h
  have hc : ∀ d : O, WittVector.constantCoeff (WittVector.teichmuller p d) = d := fun d =>
    WittVector.teichmuller_coeff_zero p d
  rw [map_mul, map_mul, hc, hc] at h0
  have := congrArg V.v h0
  rwa [map_mul, map_mul, v_eq_one_of_isUnit V (hW.map _), v_eq_one_of_isUnit V (hW'.map _), mul_one, mul_one] at this

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement
