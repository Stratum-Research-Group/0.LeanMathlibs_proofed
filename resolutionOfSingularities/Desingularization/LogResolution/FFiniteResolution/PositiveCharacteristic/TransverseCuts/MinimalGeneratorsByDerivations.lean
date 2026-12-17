import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ExtendByZero
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem extendByZero_zero : extendByZero ρ (0 : K) = 0 := by rw [extendByZero_of_mem ξ.zero_mem]; exact map_zero ρ

theorem isMinimalGenerators_of_derivation (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) {n : ℕ} (z z0 : Fin n → K) (D : Fin n → Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hz : nonUnitsIn ξ = spanIn ξ (Set.range z)) (hz0 : ∀ j, z0 j ∈ nonUnitsIn ξ) (hD : ∀ m, ∀ g ∈ ξ, D m g ∈ ξ)
    (hDz : ∀ m j, D m (z0 j) = if m = j then 1 else 0) : IsMinimalGenerators ξ z := by
  refine ⟨hz, fun g hg hsq l => ?_⟩
  have hzN : ∀ l, z l ∈ nonUnitsIn ξ := fun l => by rw [hz]; exact Submodule.subset_span ⟨l, rfl⟩
  let v : Fin n → (Fin n → K') := fun l m => extendByZero ρ (D m (z l))
  have hspan : ⊤ ≤ Submodule.span K' (Set.range v) := by
    rw [← (Pi.basisFun K' (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : z0 j ∈ Submodule.span ξ (Set.range z) := by
      have := hz0 j; rw [hz] at this; exact this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hj
    have hc' : z0 j = ∑ l, (c l : K) * z l := by
      rw [← hc]; apply Finset.sum_congr rfl; intro l _; rw [Subalgebra.smul_def, smul_eq_mul]
    have : (Pi.basisFun K' (Fin n)) j = ∑ l, extendByZero ρ (c l : K) • v l := by
      ext m
      simp only [Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      rw [← extendByZero_derivation_sum hξl hρ (D m) (hD m) (fun l => (c l : K)) z (fun l => (c l).2) hzN, ← hc', hDz]
      by_cases h : m = j
      · subst h; simp [extendByZero_one]
      · simp [h, extendByZero_zero]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hli : LinearIndependent K' v := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  have hsum : ∑ l, extendByZero ρ (g l) • v l = 0 := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
    rw [← extendByZero_derivation_sum hξl hρ (D m) (hD m) g z hg hzN]
    exact extendByZero_eq_zero_of_mem_nonUnitsIn hρ (derivation_mem_nonUnitsIn_of_mem_sq hξl (D m) (hD m) hsq)
  have := Fintype.linearIndependent_iff.1 hli _ hsum l
  exact (extendByZero_eq_zero_iff hρ (hg l)).1 this

theorem derivation_mem_of_mem_spec (hξ : ξ ∈ spec R) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (hDR : ∀ g ∈ R, D g ∈ R) : ∀ g ∈ ξ, D g ∈ ξ := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  intro g hg
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 g hg
  have hs0 : s ≠ 0 := hsu.2.1
  have e : D (a / s) = s⁻¹ * (D a - a / s * D s) := by
    have h1 : a = a / s * s := by rw [div_mul_cancel₀ _ hs0]
    have h2 : D a = a / s * D s + s * D (a / s) := by
      conv_lhs => rw [h1]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h2]; field_simp; ring
  rw [e]
  exact ξ.mul_mem hsu.2.2 (ξ.sub_mem (hRξ (hDR a ha)) (ξ.mul_mem hg (hRξ (hDR s hs))))

theorem range_append {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    Set.range (Fin.append x y) = Set.range x ∪ Set.range y := by
  ext w; constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left i => left; exact ⟨i, by simp⟩
    | right l => right; exact ⟨l, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m l, by simp⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
