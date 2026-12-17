import Desingularization.LogResolution.StableChartRefinement.FlowFamilyExistence
import Desingularization.LocalUniformization.ResolutionBasic
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.CastField
import Desingularization.LocalUniformization.ResolutionAndUniformization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem normValuation_eq_nnnorm (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
  intro c hc
  rw [normValuation_eq_nnnorm]
  ext
  simpa using hB.triv c hc

theorem trdeg_adjoinTuple_lt {K : IntermediateField k Ω} (h : IsSmall K) {N : ℕ} (a : Fin N → Ω) :
    IsSmall (adjoinTuple K a) :=
  h.adjoinTuple a

theorem of_mem_of_nnnorm_lt_one (hB : IsLargeHahnField k Ω) {K : IntermediateField k Ω} (hK : IsSmallFiniteTypeOverGround κg K) {x : Ω} (hx : x ∈ K)
    (h0 : ‖x‖₊ ≠ 0) (h1 : ‖x‖₊ < 1) : IsValuedFunctionFieldOverGround κg K :=
  ⟨hK, x, hx, fun h => h0 (by rw [h, nnnorm_zero]), by exact_mod_cast h1⟩

theorem adjoinTuple_sup_adjoin_of_nnnorm_le_one (hB : IsLargeHahnField k Ω) {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A)
    {m : ℕ} (b : Fin m → Ω) (hb : ∀ i, ‖b i‖₊ ≤ 1) :
    IsAffineModel κg (normValuation Ω) (adjoinTuple K b) (A ⊔ Algebra.adjoin k (Set.range b)) := by
  classical
  have h := hA.sup_adjoin (normValuation_algebraMap_eq_one hB) (Finset.univ.image b) (by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact hb i)
  have e : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by simp
  rw [e] at h
  exact h

def mkOfFamiliesAndExpansions {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a) (grp : ∀ t, (FF t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF t).IsTorusAction K₀ T i)
    (m : ℕ) (Ax : Fin m → FormalFlow (adjoinTuple K₀ T)) (var : Fin m → Fin j) (fam : Fin m → Fin n) (par : Fin m → Fin N)
    (isAx : ∀ l, IsFlowFamily (Ax l) (T (var l)) (par l) (FF (fam l))) (var_norm : ∀ l, ‖T (var l)‖₊ = (Ax l).radius)
    (fix_vars : ∀ l, ∀ i ∈ Set.range var, ∀ f : adjoinTuple K₀ T, (f : Ω) = T i → (Ax l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ Set.range var, (FF t).IsSemiInvariant (T i)) (axG : ∀ l, (Ax l).IsAffineOver κg) : FlowConfiguration κg K₀ j T N a n :=
  { family := FF, grp := grp, tori := tori, m := m, Ax := Ax, var := var, fam := fam, par := par, isAx := isAx,
    var_norm := var_norm, V := Set.range var, var_mem := fun l => ⟨l, rfl⟩, expansion_adjoinedVar_eq_C := fix_vars, semi := semi,
    rigid := fun _ => False, isTightAt_of_rigid := fun _ h => h.elim, axG := axG }

end ChartCast
end Desingularization.LogResolution.PushedBall
