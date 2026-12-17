import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LinearCoeffDerivation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeff_single_one_one_add_X {σ : Type} [DecidableEq σ] (i v : σ) :
    coeff (Finsupp.single v 1) (1 + X i : MvPowerSeries σ K) = if i = v then 1 else 0 := by
  classical
  by_cases h : i = v
  · subst h; simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X, Finsupp.single_left_inj, h, Ne.symm h]

theorem coeff_single_one_one_add_X_pow {σ : Type} [DecidableEq σ] (i v : σ) (n : ℕ) :
    coeff (Finsupp.single v 1) ((1 + X i : MvPowerSeries σ K) ^ n) = if i = v then (n : K) else 0 := by
  classical
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_single_one_mul, ih, coeff_single_one_one_add_X]
    by_cases h : i = v <;> simp [h, add_comm]

theorem coeff_single_one_prod_one_add_X_pow {σ : Type} [Fintype σ] [DecidableEq σ] (n : σ → ℕ) (v : σ) :
    coeff (Finsupp.single v 1) (∏ i, (1 + X i : MvPowerSeries σ K) ^ n i) = (n v : K) := by
  have key : ∀ s : Finset σ, coeff (Finsupp.single v 1) (∏ i ∈ s, (1 + X i : MvPowerSeries σ K) ^ n i) =
      if v ∈ s then (n v : K) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coeff_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, coeff_single_one_mul, ih, coeff_single_one_one_add_X_pow]
      by_cases hav : a = v
      · subst hav; simp [ha, map_prod]
      · simp [hav, Ne.symm hav, map_prod]
  simpa using key Finset.univ

theorem linearCoeffDerivation_of_mem_component {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (ht : IsTorusPresentation G tor) (h : tor.N = j)
    (v : Fin tor.N) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) :
    linearCoeffDerivation tor.τ tor.id0 v f = (l (Fin.cast h v) : K) * f := by
  classical
  obtain ⟨_, _, h', hP⟩ := ht
  have e := congrArg (coeff (Finsupp.single v 1)) (hP l f hf)
  rw [coeff_single_one_mul, coeff_single_one_mul, coeff_single_one_prod_one_add_X_pow, coeff_single_one_prod_one_add_X_pow] at e
  simp [map_prod, tor.id0, coeff_C] at e
  rw [linearCoeffDerivation_apply]
  have key : (((l (Fin.cast h v)).toNat : ℤ) : K) - (((-l (Fin.cast h v)).toNat : ℤ) : K) = (l (Fin.cast h v) : K) := by
    rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
  push_cast at key
  linear_combination e + f * key

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ R) (hy : y ∈ spanIn R S) :
    x * y ∈ spanIn R S :=
  (Submodule.span R S).smul_mem (⟨x, hx⟩ : R) hy

theorem numMonomials_eq_zero_of_one_mem {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (h1 : (1 : K) ∈ πR) : c.r = 0 := by
  obtain ⟨a₀, ha₀, hcof, hrad⟩ := c.bdry
  have hone : (1 : K) ∈ radicalIn R πR := ⟨R.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  rw [hrad] at hone
  obtain ⟨_, n, hn⟩ := hone
  rw [one_pow] at hn
  have hnot : (1 : K) ∉ nonUnitsIn R := fun h => h.2 (isUnitIn_one R)
  have gen_mem : ∀ a ∈ c.Q, a ≠ 0 → ((∏ i, c.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := fun a ha ha0 => by
    rw [c.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
  have nonU_mul : ∀ x y : K, x ∈ R → y ∈ nonUnitsIn R → x * y ∈ nonUnitsIn R := fun x y hx hy => by
    rw [c.maxl] at hy ⊢; exact mul_mem_spanIn hx hy
  by_cases h0 : a₀ = 0
  · subst h0
    by_contra hr
    have hex : ∃ a ∈ c.Q, a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hle : AddSubgroup.closure (c.Q : Set (Fin c.r → ℤ)) ≤ ⊥ :=
        (AddSubgroup.closure_le ⊥).mpr (fun a ha => by simp [hall a ha])
      rw [c.gen] at hle
      have hi : (Pi.single (⟨0, Nat.pos_of_ne_zero hr⟩ : Fin c.r) (1 : ℤ) : Fin c.r → ℤ) ∈ (⊥ : AddSubgroup _) :=
        hle (AddSubgroup.mem_top _)
      simp at hi
    obtain ⟨a, ha, ha0⟩ := hex
    obtain ⟨m, hm⟩ := hcof a ha
    simp only [smul_zero, zero_sub] at hm
    have h1' := gen_mem a ha ha0
    have h2' := gen_mem (-a) hm (neg_ne_zero.mpr ha0)
    have hprod : ((∏ i, c.e i ^ a i : Kˣ) : K) * ((∏ i, c.e i ^ (-a) i : Kˣ) : K) = 1 := by
      rw [← Units.val_mul, ← Finset.prod_mul_distrib]
      simp [zpow_neg]
    exact hnot (hprod ▸ nonU_mul _ _ h1'.1 h2')
  · have hm := gen_mem a₀ ha₀ h0
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp hn
    exfalso
    apply hnot
    rw [← hx]
    exact nonU_mul _ _ x.2 hm

theorem radicalIn_eq_of_one_mem_spanIn {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ spanIn R I) : radicalIn R I = (R : Set K) := by
  ext f
  exact ⟨fun h => h.1, fun hf => ⟨hf, 0, by simpa using h⟩⟩

noncomputable def toPullback {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) (h1 : (1 : K) ∈ F.π R)
    (c : LogCoordinates R (F.π R)) : LogCoordinates R (pullback F.X F.π R) :=
  ⟨c.r, c.c, c.d, c.e, c.Q, c.y, c.W, c.fg, c.sat, c.gen, c.maxl, c.res, c.dim, by
    obtain ⟨a₀, h1', h2', h3'⟩ := c.bdry
    refine ⟨a₀, h1', h2', ?_⟩
    have hp : (1 : K) ∈ spanIn R (pullback F.X F.π R) :=
      Submodule.subset_span (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, h1⟩)
    rw [radicalIn_eq_of_one_mem_spanIn hp, ← h3', radicalIn_eq_of_one_mem_spanIn (Submodule.subset_span h1)]⟩

theorem logCoordinates_card_eq_of_mixedCoordsIsPBasis {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) {r : ℕ} (C : MixedCoordinates K r)
    (hS : MixedCoordsIsPBasis k C) : c.r + c.c + c.d = r + C.m + C.e := by
  have hpK : ringExpChar K = ringExpChar k := Desingularization.LogResolution.ringExpChar_eq_of_algebra k K
  have hdim := c.dim
  have h2 : HasPDegree (ringExpChar K) K (r + (C.m + C.e)) := by
    refine ⟨hdim.1, C.finCoords, fun f => ?_⟩
    rw [hpK]
    obtain ⟨a, ha, hu⟩ := hS f
    refine ⟨a, ?_, fun b hb => hu b ?_⟩
    · rw [ha]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, mul_comm]
    · rw [hb]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, mul_comm]
  have := Desingularization.LogResolution.FFiniteRings.PDegree.IsPDegree.unique hdim h2
  omega

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LogCoordinateJacobian
