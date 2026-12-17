import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorChartData
open scoped BigOperators
open MvPowerSeries IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX

universe u

section
variable {K : Type*} [CommRing K] {σ : Type}

def HasOrderAtLeast (m : ℕ) (F : MvPowerSeries σ K) : Prop := ∀ N : σ →₀ ℕ, N.degree < m → coeff N F = 0

theorem hasOrderAtLeast_zero_left (F : MvPowerSeries σ K) : HasOrderAtLeast 0 F := fun _ h => absurd h (Nat.not_lt_zero _)

theorem hasOrderAtLeast_zero_right (m : ℕ) : HasOrderAtLeast m (0 : MvPowerSeries σ K) := fun N _ => by rw [map_zero]

theorem hasOrderAtLeast_add {m : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast m F) (hG : HasOrderAtLeast m G) : HasOrderAtLeast m (F + G) :=
  fun N h => by rw [map_add, hF N h, hG N h, add_zero]

theorem hasOrderAtLeast_mul {a b : ℕ} {F G : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) (hG : HasOrderAtLeast b G) : HasOrderAtLeast (a + b) (F * G) := by
  intro N hN
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = N.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [hF _ h1, zero_mul]
  · rw [hG _ (by omega), mul_zero]

theorem hasOrderAtLeast_pow {a : ℕ} {F : MvPowerSeries σ K} (hF : HasOrderAtLeast a F) : ∀ n : ℕ, HasOrderAtLeast (n * a) (F ^ n)
  | 0 => by rw [Nat.zero_mul]; exact hasOrderAtLeast_zero_left _
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact hasOrderAtLeast_mul (hasOrderAtLeast_pow hF n) hF

end

namespace TaylorChartData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Q : TaylorChartData k K)

noncomputable def taylorKillW : K →+* MvPowerSeries Q.TaylorVar K := (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom (fun i => Q.isWVar i = true)).comp Q.τ.toRingHom

theorem coeff_taylorKillW (f : K) (N : Q.TaylorVar →₀ ℕ) :
    coeff N (Q.taylorKillW f) = if (∀ i, Q.isWVar i = true → N i = 0) then coeff N (Q.τ f) else 0 := by
  rw [taylorKillW, RingHom.comp_apply, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.coeff_zeroVarsRingHom]; rfl

theorem taylorKillW_residueFieldPBasisLift (j : Fin Q.L.d) : Q.taylorKillW (Q.L.W j) = C (Q.L.W j) := by
  rw [taylorKillW, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Q.hT.2.2 j, map_add, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, map_mul,
    Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_C, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.ProductsOfOneAddX.zeroVarsRingHom_X]
  simp [isWVar]

theorem coeff_zero_taylorKillW (f : K) : coeff 0 (Q.taylorKillW f) = f := by
  have h : ∀ i, Q.isWVar i = true → (0 : Q.TaylorVar →₀ ℕ) i = 0 := fun _ _ => rfl
  rw [coeff_taylorKillW, if_pos h, coeff_zero_eq_constantCoeff_apply, Q.h0]

def IsApproxConstant (p s : ℕ) (l : K) : Prop := HasOrderAtLeast (p ^ s) (Q.taylorKillW l - C l)

theorem isApproxConstant_zero_exponent (p : ℕ) (l : K) : Q.IsApproxConstant p 0 l := by
  intro N hN
  rw [pow_zero] at hN
  have hN0 : N = 0 := (Finsupp.degree_eq_zero_iff N).1 (by omega)
  subst hN0
  rw [map_sub, coeff_zero_taylorKillW, coeff_zero_C, sub_self]

theorem isApproxConstant_of_taylorKillW_eq_C (p s : ℕ) {l : K} (h : Q.taylorKillW l = C l) : Q.IsApproxConstant p s l := by
  rw [IsApproxConstant, h, sub_self]; exact hasOrderAtLeast_zero_right _

theorem isApproxConstant_residueFieldPBasisLift (p s : ℕ) (j : Fin Q.L.d) : Q.IsApproxConstant p s (Q.L.W j) := Q.isApproxConstant_of_taylorKillW_eq_C p s (Q.taylorKillW_residueFieldPBasisLift j)

theorem isApproxConstant_one (p s : ℕ) : Q.IsApproxConstant p s 1 := Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_one, map_one])

theorem isApproxConstant_add {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f + g) := by
  have : Q.taylorKillW (f + g) - C (f + g) = (Q.taylorKillW f - C f) + (Q.taylorKillW g - C g) := by rw [map_add, map_add]; ring
  rw [IsApproxConstant, this]; exact hasOrderAtLeast_add hf hg

theorem isApproxConstant_mul {p s : ℕ} {f g : K} (hf : Q.IsApproxConstant p s f) (hg : Q.IsApproxConstant p s g) : Q.IsApproxConstant p s (f * g) := by
  have : Q.taylorKillW (f * g) - C (f * g) = (Q.taylorKillW f - C f) * Q.taylorKillW g + C f * (Q.taylorKillW g - C g) := by
    rw [map_mul, map_mul]; ring
  rw [IsApproxConstant, this]
  have h1 := hasOrderAtLeast_mul hf (hasOrderAtLeast_zero_left (Q.taylorKillW g))
  have h2 := hasOrderAtLeast_mul (hasOrderAtLeast_zero_left (C f : MvPowerSeries Q.TaylorVar K)) hg
  rw [Nat.add_zero] at h1; rw [Nat.zero_add] at h2
  exact hasOrderAtLeast_add h1 h2

theorem isApproxConstant_pow {p s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : ∀ n : ℕ, Q.IsApproxConstant p s (f ^ n)
  | 0 => by rw [pow_zero]; exact Q.isApproxConstant_one p s
  | n + 1 => by rw [pow_succ]; exact Q.isApproxConstant_mul (isApproxConstant_pow hf n) hf

theorem isApproxConstant_sum {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Q.isApproxConstant_of_taylorKillW_eq_C p s (by rw [map_zero, map_zero])
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact Q.isApproxConstant_add (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_prod {p s : ℕ} {ι : Type*} (t : Finset ι) (f : ι → K) (hf : ∀ i ∈ t, Q.IsApproxConstant p s (f i)) :
    Q.IsApproxConstant p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Q.isApproxConstant_one p s
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Q.isApproxConstant_mul (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isApproxConstant_pow_char_succ (p : ℕ) [Fact p.Prime] [CharP K p] {s : ℕ} {f : K} (hf : Q.IsApproxConstant p s f) : Q.IsApproxConstant p (s + 1) (f ^ p) := by
  have : CharP (MvPowerSeries Q.TaylorVar K) p := charP_of_injective_ringHom (f := C) MvPowerSeries.C_injective p
  have : Q.taylorKillW (f ^ p) - C (f ^ p) = (Q.taylorKillW f - C f) ^ p := by rw [map_pow, map_pow, sub_pow_char]
  rw [IsApproxConstant, this, pow_succ']
  exact hasOrderAtLeast_pow hf p

theorem residueFieldPBasisLift_mem (j : Fin Q.L.d) : Q.L.W j ∈ Q.R := Q.L.res.1 j

variable [IsLocalRing Q.R]

theorem mem_maximalIdeal_iff (x : Q.R) : x ∈ maximalIdeal Q.R ↔ (x : K) ∈ Desingularization.LogRegularModels.nonUnits Q.R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq, Q.isU_iff]
  exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩

theorem exists_isApproxConstant_lift (p : ℕ) [Fact p.Prime] [CharP K p] (hp : ringExpChar K = p) :
    ∀ s : ℕ, ∀ u : Q.R, ∃ l : Q.R, u - l ∈ maximalIdeal Q.R ∧ Q.IsApproxConstant p s (l : K) := by
  have hres := Q.L.res
  rw [hp] at hres
  intro s
  induction s with
  | zero => exact fun u => ⟨u, by rw [sub_self]; exact Ideal.zero_mem _, Q.isApproxConstant_zero_exponent p _⟩
  | succ s ih =>
    intro u
    obtain ⟨c, hcR, hc⟩ := hres.2.1 u u.2
    choose lf hlf using fun β => ih ⟨c β, hcR β⟩
    let wR : (Fin Q.L.d → Fin p) → Q.R := fun β => ∏ i, (⟨Q.L.W i, Q.residueFieldPBasisLift_mem i⟩ : Q.R) ^ (β i : ℕ)
    have hwR : ∀ β, ((wR β : Q.R) : K) = ∏ i, Q.L.W i ^ (β i : ℕ) := fun β => by
      simp only [wR]; push_cast; rfl
    refine ⟨∑ β, wR β * lf β ^ p, ?_, ?_⟩
    · have h1 : u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p ∈ maximalIdeal Q.R := by
        rw [mem_maximalIdeal_iff]
        have : ((u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p : Q.R) : K) =
            (u : K) - ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * c β ^ p := by
          push_cast
          refine congrArg _ (Finset.sum_congr rfl fun β _ => ?_)
          rw [hwR]
        rw [this]; exact hc
      have h2 : ∀ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p ∈ maximalIdeal Q.R := by
        intro β
        rw [← mul_sub]
        refine Ideal.mul_mem_left _ _ ?_
        obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow (⟨c β, hcR β⟩ : Q.R) (lf β) p
        rw [ht]
        exact Ideal.mul_mem_right _ _ (hlf β).1
      have : u - ∑ β, wR β * lf β ^ p = (u - ∑ β, wR β * (⟨c β, hcR β⟩ : Q.R) ^ p) +
          ∑ β, (wR β * (⟨c β, hcR β⟩ : Q.R) ^ p - wR β * lf β ^ p) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [this]
      exact Ideal.add_mem _ h1 (Ideal.sum_mem _ fun β _ => h2 β)
    · have : ((∑ β, wR β * lf β ^ p : Q.R) : K) = ∑ β, (∏ i, Q.L.W i ^ (β i : ℕ)) * ((lf β : Q.R) : K) ^ p := by
        push_cast
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [hwR]
      rw [this]
      refine Q.isApproxConstant_sum _ _ fun β _ => Q.isApproxConstant_mul (Q.isApproxConstant_prod _ _ fun i _ => Q.isApproxConstant_pow (Q.isApproxConstant_residueFieldPBasisLift p _ i) _) ?_
      exact Q.isApproxConstant_pow_char_succ p (hlf β).2

end TaylorChartData
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TaylorChartOrder
