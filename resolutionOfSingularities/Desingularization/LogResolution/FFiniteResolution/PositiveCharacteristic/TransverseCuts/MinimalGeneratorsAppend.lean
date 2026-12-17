import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MinimalGeneratorsByDerivations
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isMinimalGenerators_append_of_closureIdeal (hS : RegularParameterProperties k) {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) {c : ℕ} (b : Fin c ↪ Fin C.c)
    (hcl : closureIdeal ξ R = spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))))
    (x : Fin C.r → K) (y : Fin c → K) (hgen : nonUnitsIn ξ = spanIn ξ (Set.range x ∪ Set.range y)) :
    IsMinimalGenerators ξ (Fin.append x y) := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).1
  obtain ⟨D, hD⟩ := hS.coord C hR hsnc
  obtain ⟨-, hDR, hDt, -⟩ := hD
  let P : Fin (C.r + c) → Fin (C.r + C.c + C.d) :=
    Fin.append (fun i => Fin.castAdd C.d (Fin.castAdd C.c i))
      (fun l => Fin.castAdd C.d (Fin.natAdd C.r (b l)))
  have hP : Function.Injective P := by
    rw [Fin.append_injective_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simpa using h
    · intro i j h
      exact b.injective (by simpa using h)
    · intro i l h
      have := congrArg Fin.val h
      simp at this
      omega
  let z0 : Fin (C.r + c) → K := Fin.append (fun i => (C.e i : K)) (fun l => C.y (b l))
  have ht : ∀ j, Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W (P j) = z0 j := by
    intro j
    induction j using Fin.addCases with
    | left i => simp [P, z0]
    | right l => simp [P, z0]
  apply isMinimalGenerators_of_derivation hξl hρ _ z0 (fun m => D (P m))
  · rw [range_append]
    exact hgen
  · intro j
    have : z0 j ∈ closureIdeal ξ R := by
      rw [hcl, ← range_append]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  · intro m
    exact derivation_mem_of_mem_spec hξ _ (hDR (P m))
  · intro m j
    rw [← ht, hDt]
    simp only [hP.eq_iff]

theorem isUnitIn_prod {S : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn S (f i)) :
    IsUnitIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn S) (fun _ _ => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_one S) h

theorem isUnitIn_pow {S : Subalgebra k K} {x : K} (hx : IsUnitIn S x) (n : ℕ) : IsUnitIn S (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul ih hx

theorem isUnitIn_zpow {S : Subalgebra k K} {x : K} (hx : IsUnitIn S x) (n : ℤ) : IsUnitIn S (x ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv (isUnitIn_pow hx _)

theorem isUnitIn_of_pow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℕ} (hn : 0 < n)
    (h : IsUnitIn S (x ^ n)) : IsUnitIn S x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_comm] at h
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h hx (S.pow_mem hx m)

theorem isUnitIn_of_zpow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℤ} (hn : n ≠ 0)
    (h : IsUnitIn S (x ^ n)) : IsUnitIn S x := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · have e : x ^ n = ((x ^ (-n).toNat) : K)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [e] at h
    have := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv h
    rw [inv_inv] at this
    exact isUnitIn_of_pow hx (by omega) this
  · have e : x ^ n = x ^ n.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e] at h
    exact isUnitIn_of_pow hx (by omega) h

theorem isUnitIn_of_mul_isUnitIn {S : Subalgebra k K} {x y : K} (hxy : IsUnitIn S (x * y)) (hy : IsUnitIn S y) :
    IsUnitIn S x := by
  have : x = x * y * y⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hy.2.1, mul_one]
  rw [this]
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hxy (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hy)

theorem spanIn_subset_closureIdeal (hξ : ξ ∈ spec R) {T : Set K} (hT : T ⊆ closureIdeal ξ R) : spanIn R T ⊆ closureIdeal ξ R := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).1
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact (mem_closureIdeal_iff hRξ).2 ⟨R.zero_mem, ξ.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_closureIdeal_iff hRξ).1 hy
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.add_mem hx1 hy1, add_mem_nonUnitsIn hξl hx2 hy2⟩
  | smul s x _ hx =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    rw [Subalgebra.smul_def]
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.mul_mem s.2 hx1, mul_mem_nonUnitsIn hξl (hRξ s.2) hx2⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
