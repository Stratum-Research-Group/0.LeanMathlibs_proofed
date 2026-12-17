import Desingularization.SemistableReduction.SncBlowups.MinimalGeneratingOfDerivation
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals.ExistsSncLogCoordOfResidue
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isMinimalGenerating_append_of_logCoord (hS : SncLogCoordProperties k) {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSncLogCoord C)
    (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) (hρ : IsResidueMap ξ ρ) {c : ℕ} (b : Fin c ↪ Fin C.c)
    (hcl : closureIdeal ξ R = Desingularization.LogRegularModels.spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))))
    (x : Fin C.r → K) (y : Fin c → K) (hgen : Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Set.range x ∪ Set.range y)) :
    IsMinimalGeneratingSystem ξ (Fin.append x y) := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hξ).1
  obtain ⟨D, hD⟩ := hS.coord C hR hsnc
  obtain ⟨-, hDR, hDt, -⟩ := hD
  let P : Fin (C.r + c) → Fin (C.r + C.c + C.d) :=
    Fin.append (fun i => Fin.castAdd C.d (Fin.castAdd C.c i)) (fun l => Fin.castAdd C.d (Fin.natAdd C.r (b l)))
  have hP : Function.Injective P := by
    rw [Fin.append_injective_iff]; refine ⟨?_, ?_, ?_⟩
    · intro i j h; simpa using h
    · intro i j h; exact b.injective (by simpa using h)
    · intro i l h
      have := congrArg Fin.val h; simp at this; omega
  let z0 : Fin (C.r + c) → K := Fin.append (fun i => (C.e i : K)) (fun l => C.y (b l))
  have ht : ∀ j, Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W (P j) = z0 j := by
    intro j
    induction j using Fin.addCases with
    | left i => simp [P, z0]
    | right l => simp [P, z0]
  apply isMinimalGenerating_of_derivation hξl hρ _ z0 (fun m => D (P m))
  · rw [range_append]; exact hgen
  · intro j
    have : z0 j ∈ closureIdeal ξ R := by
      rw [hcl, ← range_append]; exact Submodule.subset_span ⟨j, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  · intro m; exact derivation_mem_of_mem_spec hξ _ (hDR (P m))
  · intro m j; rw [← ht, hDt]; simp only [hP.eq_iff]

theorem isUnit_prod {S : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn S (f i)) :
    Desingularization.LogRegularModels.IsUnitIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (Desingularization.LogRegularModels.IsUnitIn S) (fun _ _ => Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul) (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one S) h

theorem isUnit_pow {S : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn S x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn S (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul ih hx

theorem isUnit_zpow {S : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn S x) (n : ℤ) : Desingularization.LogRegularModels.IsUnitIn S (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnit_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv (isUnit_pow hx _)

theorem isUnit_of_pow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℕ} (hn : 0 < n) (h : Desingularization.LogRegularModels.IsUnitIn S (x ^ n)) : Desingularization.LogRegularModels.IsUnitIn S x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_comm] at h
  exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.of_mul_left h hx (S.pow_mem hx m)

theorem isUnit_of_zpow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℤ} (hn : n ≠ 0) (h : Desingularization.LogRegularModels.IsUnitIn S (x ^ n)) : Desingularization.LogRegularModels.IsUnitIn S x := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · have e : x ^ n = ((x ^ (-n).toNat) : K)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [e] at h
    have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv h; rw [inv_inv] at this
    exact isUnit_of_pow hx (by omega) this
  · have e : x ^ n = x ^ n.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e] at h
    exact isUnit_of_pow hx (by omega) h

theorem isUnit_of_mul_isUnit {S : Subalgebra k K} {x y : K} (hxy : Desingularization.LogRegularModels.IsUnitIn S (x * y)) (hy : Desingularization.LogRegularModels.IsUnitIn S y) : Desingularization.LogRegularModels.IsUnitIn S x := by
  have : x = x * y * y⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hy.2.1, mul_one]
  rw [this]; exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hxy (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.inv hy)

theorem span_subset_closureIdeal (hξ : ξ ∈ Desingularization.LogRegularModels.spec R) {T : Set K} (hT : T ⊆ closureIdeal ξ R) : Desingularization.LogRegularModels.spanIn R T ⊆ closureIdeal ξ R := by
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hξ).1
  intro f hf
  unfold Desingularization.LogRegularModels.spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact (mem_closureIdeal_iff hRξ).2 ⟨R.zero_mem, ξ.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_closureIdeal_iff hRξ).1 hy
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.add_mem hx1 hy1, add_mem_nonunits hξl hx2 hy2⟩
  | smul s x _ hx =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    rw [Subalgebra.smul_def]
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.mul_mem s.2 hx1, mul_mem_nonunits hξl (hRξ s.2) hx2⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut
