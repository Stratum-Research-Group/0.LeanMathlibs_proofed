import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.GaussBoundedDualDerivations
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields
import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PrimeSubfield
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
universe u

open scoped NNReal
open PowerSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

noncomputable def toPrimeAlgHomPowerSeries (f : K →+* PowerSeries K) : K →ₐ[(⊥ : Subfield K)] PowerSeries K :=
  { f with
    commutes' := fun c => by
      obtain ⟨n, hn⟩ := Desingularization.LogResolution.exists_natCast_eq_of_mem_primeSubfield K p c
      have hc : c = (n : (⊥ : Subfield K)) := Subtype.ext (by rw [hn]; simp)
      subst hc
      simp only [map_natCast, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe] }

noncomputable def toPrimeAlgHomMvPowerSeries {σ : Type*} (f : K →+* MvPowerSeries σ K) :
    K →ₐ[(⊥ : Subfield K)] MvPowerSeries σ K :=
  { f with
    commutes' := fun c => by
      obtain ⟨n, hn⟩ := Desingularization.LogResolution.exists_natCast_eq_of_mem_primeSubfield K p c
      have hc : c = (n : (⊥ : Subfield K)) := Subtype.ext (by rw [hn]; simp)
      subst hc
      simp only [map_natCast, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe] }

@[simp] theorem toPrimeAlgHomPowerSeries_apply (f : K →+* PowerSeries K) (x : K) : toPrimeAlgHomPowerSeries p f x = f x := rfl
@[simp] theorem toPrimeAlgHomMvPowerSeries_apply {σ : Type*} (f : K →+* MvPowerSeries σ K) (x : K) : toPrimeAlgHomMvPowerSeries p f x = f x := rfl

def toPrimeSubalgebra (A : Subring K) : Subalgebra (⊥ : Subfield K) K :=
  { A with
    algebraMap_mem' := fun c => by
      obtain ⟨n, hn⟩ := Desingularization.LogResolution.exists_natCast_eq_of_mem_primeSubfield K p c
      change (c : K) ∈ A
      rw [hn]; exact natCast_mem A n }

end

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

theorem twistedDerivation_map_one {R : Type*} [CommRing R] (Φ Ψ : K →+* R) (E : K →+ R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) : E 1 = 0 := by
  have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
  have h2 : E 1 + E 1 = E 1 + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2

theorem twistedDerivation_evalMonomial_eq_zero {R : Type*} [CommRing R] (Φ Ψ : K →+* R) (E : K →+ R)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y) {n N : ℕ} (τ : Fin n → K) (h0 : ∀ i, E (τ i) = 0)
    (I : Fin n → Fin N) : E (evalMonomial τ I) = 0 := by
  have hpow : ∀ y, E y = 0 → ∀ m : ℕ, E (y ^ m) = 0 := by
    intro y hy m
    induction m with
    | zero => rw [pow_zero]; exact twistedDerivation_map_one Φ Ψ E hE
    | succ m ih => rw [pow_succ', hE, ih, hy]; ring
  unfold evalMonomial
  refine Finset.prod_induction _ (fun y => E y = 0) (fun a b ha hb => ?_) (twistedDerivation_map_one Φ Ψ E hE)
    (fun i _ => hpow _ (h0 i) _)
  rw [hE, ha, hb]; ring

theorem le_order_sum {σ : Type*} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K) (b : ℕ∞)
    (h : ∀ i ∈ s, b ≤ (f i).order) : b ≤ (∑ i ∈ s, f i).order := by
  refine Finset.sum_induction f (fun g => b ≤ g.order) (fun f g hf hg => ?_) (by simp) h
  exact MvPowerSeries.le_order (fun d hd => by
    rw [map_add, MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hd hf),
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hd hg), add_zero])

theorem twistedDerivation_eq_zero_of_pBasis {σ : Type*} (Φ Ψ : K →+* MvPowerSeries σ K) (E : K →+ MvPowerSeries σ K)
    (hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y)
    (hE0 : ∀ x, MvPowerSeries.constantCoeff (E x) = 0)
    (hp : ∀ x, ∃ u, E (x ^ p) = E x ^ p * u) {n : ℕ} (τ : Fin n → K)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p) (h0 : ∀ i, E (τ i) = 0)
    (x : K) : E x = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ m : ℕ, ∀ x, (m : ℕ∞) ≤ (E x).order := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine MvPowerSeries.nat_le_order (fun d hd => ?_)
        have hd0 : d = 0 := by
          have : d.degree = 0 := by omega
          exact (Finsupp.degree_eq_zero_iff d).1 this
        subst hd0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hE0 x
      · obtain ⟨a, ha⟩ := hdec x
        rw [ha, map_sum]
        refine le_order_sum _ _ _ (fun I _ => ?_)
        obtain ⟨u, hu⟩ := hp (a I)
        rw [hE, twistedDerivation_evalMonomial_eq_zero Φ Ψ E hE τ h0 I, zero_mul, add_zero, hu]
        refine le_trans ?_ MvPowerSeries.le_order_mul
        refine le_trans ?_ le_add_self
        refine le_trans ?_ MvPowerSeries.le_order_mul
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (MvPowerSeries.le_order_pow _)
        refine le_trans ?_ (nsmul_le_nsmul_right (ih (a I)) p)
        rw [nsmul_eq_mul]
        have : ((m + 1 : ℕ) : ℕ∞) ≤ ((p * m : ℕ) : ℕ∞) := by
          exact_mod_cast (by nlinarith : m + 1 ≤ p * m)
        simpa using this
  have htop : (E x).order = ⊤ := by
    by_contra h
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
    have := key (m + 1) x
    rw [← hm] at this
    exact absurd (Nat.cast_le.1 this) (by omega)
  exact MvPowerSeries.order_eq_top_iff.1 htop

end

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
  {M : Type*} [AddCommGroup M] [Module K M]

theorem derivation_eq_zero_of_pBasis (δ : Derivation ℤ K M) {n : ℕ} (τ : Fin n → K)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p) (hτ : ∀ i, δ (τ i) = 0)
    (g : K) : δ g = 0 := by
  have hmon : ∀ I : Fin n → Fin p, δ (evalMonomial τ I) = 0 := by
    intro I
    unfold evalMonomial
    refine Finset.prod_induction _ (fun y => δ y = 0) (fun a b ha hb => ?_) δ.map_one_eq_zero
      (fun i _ => ?_)
    · rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · rw [Derivation.leibniz_pow, hτ i, smul_zero, smul_zero]
  have hpp : ∀ a : K, δ (a ^ p) = 0 := by
    intro a
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]
  obtain ⟨a, ha⟩ := hdec g
  rw [ha, map_sum]
  refine Finset.sum_eq_zero (fun I _ => ?_)
  rw [Derivation.leibniz, hmon, hpp, smul_zero, smul_zero, add_zero]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal
open PowerSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

theorem leibniz_pow_succ {R : Type*} [CommRing R] (D : R → R) (hD : ∀ x y, D (x * y) = x * D y + D x * y)
    (x : R) (m : ℕ) : D (x ^ (m + 1)) = ((m + 1 : ℕ) : R) * x ^ m * D x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', hD, ih]; push_cast; ring

theorem leibniz_pow_eq_zero_of_natCast_eq_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (hR : (p : R) = 0) (D : R → R)
    (hD : ∀ x y, D (x * y) = x * D y + D x * y) (x : R) : D (x ^ p) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).one_lt; omega⟩
  have h := leibniz_pow_succ D hD x m
  rw [← hm, hR, zero_mul, zero_mul] at h
  exact h

section
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [CharP K p]
  {n : ℕ} {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem coeffwiseDerivative_zero (j : Fin n) : coeffwiseDerivative T j 0 = 0 := by
  have h := coeffwiseDerivative_sub (T := T) j 0 0
  simp only [sub_self] at h
  exact h

theorem coeffwiseDerivative_map_eq_sum_of_pBasis (hc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) {τ : Fin n → K}
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    (φ : K →ₐ[k] PowerSeries K) (hφ : ∀ g, constantCoeff (φ g) = g) (j : Fin n) (g : K) :
    coeffwiseDerivative T j (φ g) = ∑ i, φ (taylorDerivative T i g) * coeffwiseDerivative T j (φ (τ i)) := by
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  have hpP : (p : PowerSeries K) = 0 := by
    rw [← map_natCast (PowerSeries.C (R := K)), hpK, map_zero]
  have hdT : ∀ i (x : K), taylorDerivative T i (x ^ p) = 0 := fun i x =>
    leibniz_pow_eq_zero_of_natCast_eq_zero p hpK (taylorDerivative T i) (taylorDerivative_mul hc i) x
  have hdP : ∀ f : PowerSeries K, coeffwiseDerivative T j (f ^ p) = 0 := fun f =>
    leibniz_pow_eq_zero_of_natCast_eq_zero p hpP (coeffwiseDerivative T j) (coeffwiseDerivative_mul hc j) f
  let E : K →+ MvPowerSeries Unit K :=
    { toFun := fun g => (coeffwiseDerivative T j (φ g) - ∑ i, φ (taylorDerivative T i g) * coeffwiseDerivative T j (φ (τ i)) : PowerSeries K)
      map_zero' := by simp [coeffwiseDerivative_zero]
      map_add' := fun x y => by
        simp only [map_add, coeffwiseDerivative_add, add_mul, Finset.sum_add_distrib]; ring }
  have hEv : ∀ x, E x = coeffwiseDerivative T j (φ x) - ∑ i, φ (taylorDerivative T i x) * coeffwiseDerivative T j (φ (τ i)) := fun _ => rfl
  have hE : ∀ x y, E (x * y) = (φ : K →+* PowerSeries K) x * E y + E x * (φ : K →+* PowerSeries K) y := by
    intro x y
    simp only [hEv, RingHom.coe_coe, map_mul, coeffwiseDerivative_mul hc, taylorDerivative_mul hc, map_add,
      add_mul, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    have h1 : ∀ i, φ x * φ (taylorDerivative T i y) * coeffwiseDerivative T j (φ (τ i)) =
        φ x * (φ (taylorDerivative T i y) * coeffwiseDerivative T j (φ (τ i))) := fun i => by ring
    have h2 : ∀ i, φ (taylorDerivative T i x) * φ y * coeffwiseDerivative T j (φ (τ i)) =
        φ (taylorDerivative T i x) * coeffwiseDerivative T j (φ (τ i)) * φ y := fun i => by ring
    simp only [h1, h2]; ring
  have hcd : ∀ f, PowerSeries.constantCoeff (coeffwiseDerivative T j f) = taylorDerivative T j (PowerSeries.constantCoeff f) := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffwiseDerivative, coeff_zero_eq_constantCoeff_apply]
  have hE0 : ∀ x, MvPowerSeries.constantCoeff (E x) = 0 := by
    intro x
    show PowerSeries.constantCoeff (coeffwiseDerivative T j (φ x) - ∑ i, φ (taylorDerivative T i x) * coeffwiseDerivative T j (φ (τ i))) = 0
    rw [map_sub, map_sum]
    simp only [map_mul, hcd, hφ, taylorDerivative_coordinate hτ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, sub_self]
  have hp : ∀ x, ∃ u, E (x ^ p) = E x ^ p * u := fun x => ⟨0, by
    rw [mul_zero, hEv, map_pow, hdP]
    simp [hdT]⟩
  have h0 : ∀ l, E (τ l) = 0 := by
    intro l
    rw [hEv]
    simp only [taylorDerivative_coordinate hτ]
    simp [apply_ite φ]
  have hz := twistedDerivation_eq_zero_of_pBasis p (φ : K →+* PowerSeries K) (φ : K →+* PowerSeries K) E hE hE0 hp τ hdec h0 g
  exact sub_eq_zero.1 hz

end

section
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [CharP K p]
  {n : ℕ}

theorem iteratedTaylorRingHom_eq_shiftedTaylorSubst_of_pBasis (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g) (hTc : ∀ x, MvPowerSeries.constantCoeff (T x) = x)
    {τ : Fin n → K} (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, MvPowerSeries.constantCoeff (ε i) = 0)
    (h : ∀ i, iteratedTaylorRingHom θ (τ i) = shiftedTaylorSubst θ T ε (τ i)) (g : K) : iteratedTaylorRingHom θ g = shiftedTaylorSubst θ T ε g := by
  haveI : CharP (MvPowerSeries (Option Unit) K) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Option Unit) (R := K)) p
  let Φ : K →+* MvPowerSeries (Option Unit) K := iteratedTaylorRingHom θ
  let Ψ : K →+* MvPowerSeries (Option Unit) K := (shiftedTaylorAlgHom θ T hε0 : K →+* MvPowerSeries (Option Unit) K)
  have hΨ : ∀ x, Ψ x = shiftedTaylorSubst θ T ε x := fun x => shiftedTaylorAlgHom_apply θ T hε0 x
  let E : K →+ MvPowerSeries (Option Unit) K := Φ.toAddMonoidHom - Ψ.toAddMonoidHom
  have hEv : ∀ x, E x = Φ x - Ψ x := fun _ => rfl
  have hE : ∀ x y, E (x * y) = Φ x * E y + E x * Ψ y := by
    intro x y; rw [hEv, hEv, hEv, map_mul, map_mul]; ring
  have hE0 : ∀ x, MvPowerSeries.constantCoeff (E x) = 0 := by
    intro x
    rw [hEv, map_sub, hΨ, constantCoeff_shiftedTaylorSubst θ T hθc hTc hε0 x]
    show MvPowerSeries.constantCoeff (iteratedTaylorRingHom θ x) - x = 0
    rw [constantCoeff_iteratedTaylorRingHom θ hθc x, sub_self]
  have hp : ∀ x, ∃ u, E (x ^ p) = E x ^ p * u := fun x => ⟨1, by
    rw [mul_one, hEv, hEv, map_pow, map_pow, sub_pow_char]⟩
  have h0 : ∀ i, E (τ i) = 0 := fun i => by rw [hEv, hΨ]; exact sub_eq_zero.2 (h i)
  have hz := twistedDerivation_eq_zero_of_pBasis p Φ Ψ E hE hE0 hp τ hdec h0 g
  rw [hEv, hΨ] at hz
  exact sub_eq_zero.1 hz

end

section
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [CharP K p]
  {n : ℕ} {T : K →ₐ[k] MvPowerSeries (Fin n) K}

noncomputable def differentialDefect (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K) : K →+ Ω[K⁄ℤ] where
  toFun g := KaehlerDifferential.D ℤ K g - ∑ j, taylorDerivative T j g • KaehlerDifferential.D ℤ K (τ j)
  map_zero' := by simp
  map_add' x y := by simp only [map_add, add_smul, Finset.sum_add_distrib]; abel

theorem kaehlerD_eq_sum_taylorDerivative_smul (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) {τ : Fin n → K}
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p) (g : K) :
    KaehlerDifferential.D ℤ K g = ∑ j, taylorDerivative T j g • KaehlerDifferential.D ℤ K (τ j) := by
  let δ : Derivation ℤ K Ω[K⁄ℤ] := Derivation.mk' (differentialDefect T τ).toIntLinearMap (fun a b => by
    simp only [AddMonoidHom.coe_toIntLinearMap, differentialDefect, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Derivation.leibniz, taylorDerivative_mul hTc, add_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum,
      smul_smul, mul_comm]
    abel)
  have hz := derivation_eq_zero_of_pBasis p δ τ hdec (fun i => by
    show differentialDefect T τ (τ i) = 0
    simp only [differentialDefect, AddMonoidHom.coe_mk, ZeroHom.coe_mk, taylorDerivative_coordinate hτ]
    simp [ite_smul]) g
  exact sub_eq_zero.1 hz

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal
open PowerSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] [CharP K p]
  {S : Type u} [Field S] [Algebra S K] {n : ℕ} {T : K →ₐ[k] MvPowerSeries (Fin n) K} {τ : Fin n → K}

noncomputable def differentialDefectSubalgebra (T : K →ₐ[k] MvPowerSeries (Fin n) K) (C : Subalgebra S K) (hτC : ∀ j, τ j ∈ C) (x : C)
    (hx : ∀ j, taylorDerivative T j x ∈ C) : Ω[C⁄ℤ] :=
  KaehlerDifferential.D ℤ C x - ∑ j, (⟨taylorDerivative T j x, hx j⟩ : C) • KaehlerDifferential.D ℤ C ⟨τ j, hτC j⟩

theorem kaehlerMap_differentialDefectSubalgebra_eq_zero (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    (C : Subalgebra S K) (hτC : ∀ j, τ j ∈ C) (x : C) (hx : ∀ j, taylorDerivative T j x ∈ C) :
    KaehlerDifferential.map ℤ ℤ C K (differentialDefectSubalgebra T C hτC x hx) = 0 := by
  rw [differentialDefectSubalgebra, map_sub, map_sum, KaehlerDifferential.map_D]
  rw [sub_eq_zero, kaehlerD_eq_sum_taylorDerivative_smul p hTc hτ hdec]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [LinearMap.map_smul, KaehlerDifferential.map_D]
  exact (algebraMap_smul K (⟨taylorDerivative T j x, hx j⟩ : C) (KaehlerDifferential.D ℤ K (τ j) : Ω[K⁄ℤ])).symm

theorem map_differentialDefectSubalgebra (B C : Subalgebra S K) (hBC : B ≤ C) (hτB : ∀ j, τ j ∈ B) (x : B)
    (hx : ∀ j, taylorDerivative T j x ∈ B) :
    letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
    KaehlerDifferential.map ℤ ℤ B C (differentialDefectSubalgebra T B hτB x hx) =
      differentialDefectSubalgebra T C (fun j => hBC (hτB j)) (Subalgebra.inclusion hBC x) (fun j => hBC (hx j)) := by
  letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
  rw [differentialDefectSubalgebra, differentialDefectSubalgebra, map_sub, map_sum, KaehlerDifferential.map_D]
  simp only [map_smul, KaehlerDifferential.map_D]
  rfl

theorem isLocalization_of_forall_eq_div (B : Subalgebra S K) (hfrac : ∀ g : K, ∃ a ∈ B, ∃ h ∈ B, g = a / h) :
    IsLocalization (nonZeroDivisors B) K := by
  refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : (y : B) ≠ 0 := nonZeroDivisors.coe_ne_zero y
    have : ((y : B) : K) ≠ 0 := fun h0 => hy (Subtype.ext h0)
    exact isUnit_iff_ne_zero.2 this
  · obtain ⟨a, ha, h, hh, rfl⟩ := hfrac z
    by_cases h0 : h = 0
    · refine ⟨(0, 1), ?_⟩; simp [h0]
    · have hne : (⟨h, hh⟩ : B) ∈ nonZeroDivisors B :=
        mem_nonZeroDivisors_of_ne_zero (fun h1 => h0 (congrArg Subtype.val h1))
      refine ⟨(⟨a, ha⟩, ⟨⟨h, hh⟩, hne⟩), ?_⟩
      show a / h * h = a
      rw [div_mul_cancel₀ _ h0]
  · refine ⟨1, ?_⟩
    have : x = y := Subtype.ext h
    rw [this]

theorem exists_smul_differentialDefectSubalgebra_eq_zero (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p)
    (B : Subalgebra S K) (hfrac : ∀ g : K, ∃ a ∈ B, ∃ h ∈ B, g = a / h)
    (hτB : ∀ j, τ j ∈ B) (x : B) (hx : ∀ j, taylorDerivative T j x ∈ B) :
    ∃ m : B, m ≠ 0 ∧ m • differentialDefectSubalgebra T B hτB x hx = 0 := by
  haveI := isLocalization_of_forall_eq_div B hfrac
  haveI := KaehlerDifferential.isLocalizedModule_map ℤ B K (nonZeroDivisors B)
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B)
    (f := KaehlerDifferential.map ℤ ℤ B K) (x₁ := differentialDefectSubalgebra T B hτB x hx) (x₂ := 0)
    (by rw [kaehlerMap_differentialDefectSubalgebra_eq_zero p hTc hτ hdec, map_zero])
  refine ⟨c, nonZeroDivisors.coe_ne_zero c, ?_⟩
  rw [smul_zero] at hc
  exact hc

theorem differentialDefectSubalgebra_eq_zero_of_smul_eq_zero (B C : Subalgebra S K) (hBC : B ≤ C) (hτB : ∀ j, τ j ∈ B) (x : B)
    (hx : ∀ j, taylorDerivative T j x ∈ B) (m : B) (hm : m • differentialDefectSubalgebra T B hτB x hx = 0)
    (hmC : ((m : K))⁻¹ ∈ C) (hm0 : (m : K) ≠ 0) :
    differentialDefectSubalgebra T C (fun j => hBC (hτB j)) (Subalgebra.inclusion hBC x) (fun j => hBC (hx j)) = 0 := by
  letI : Algebra B C := (Subalgebra.inclusion hBC).toAlgebra
  have h1 := congrArg (KaehlerDifferential.map ℤ ℤ B C) hm
  rw [LinearMap.map_smul, map_zero, map_differentialDefectSubalgebra] at h1
  have hu : IsUnit (Subalgebra.inclusion hBC m) :=
    isUnit_iff_exists_inv.2 ⟨⟨(m : K)⁻¹, hmC⟩, Subtype.ext (mul_inv_cancel₀ hm0)⟩
  rw [← algebraMap_smul C m] at h1
  exact (hu.smul_eq_zero).1 h1

def HasPowerDecomposition (A : Subalgebra S K) (G : Finset K) : Prop :=
  ∀ c : S, ∃ (m : ℕ) (σ' : Fin m → K) (a : Fin m → K), (∀ i, σ' i ∈ G) ∧ (∀ i, a i ∈ A) ∧
    algebraMap S K c = ∑ i, σ' i * a i ^ p

theorem differentialDefectSubalgebra_eq_zero_of_generators (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (C : Subalgebra S K)
    (hτC : ∀ j, τ j ∈ C) (hdC : ∀ c ∈ C, ∀ j, taylorDerivative T j c ∈ C) (A : Subalgebra S K) (hAC : A ≤ C)
    (G : Finset K) (hG : Algebra.adjoin S (G : Set K) = A) (hGd : HasPowerDecomposition p A G)
    (hquot : ∀ c ∈ C, ∃ a ∈ A, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ C ∧ c = a * h⁻¹)
    (hgen : ∀ s (hs : s ∈ G), differentialDefectSubalgebra T C hτC ⟨s, hAC (hG ▸ Algebra.subset_adjoin hs)⟩
      (fun j => hdC s (hAC (hG ▸ Algebra.subset_adjoin hs)) j) = 0)
    (x : C) : differentialDefectSubalgebra T C hτC x (fun j => hdC x x.2 j) = 0 := by
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  let dC : Fin n → C → C := fun j c => ⟨taylorDerivative T j c, hdC c c.2 j⟩
  let L0 : C →+ Ω[C⁄ℤ] :=
    { toFun := fun c => KaehlerDifferential.D ℤ C c -
        ∑ j, dC j c • KaehlerDifferential.D ℤ C ⟨τ j, hτC j⟩
      map_zero' := by
        have : ∀ j, dC j 0 = 0 := fun j => Subtype.ext (by simp [dC])
        simp [this]
      map_add' := fun a b => by
        have : ∀ j, dC j (a + b) = dC j a + dC j b := fun j => Subtype.ext (by simp [dC])
        simp only [map_add, this, add_smul, Finset.sum_add_distrib]; abel }
  let δ : Derivation ℤ C Ω[C⁄ℤ] := Derivation.mk' L0.toIntLinearMap (fun a b => by
    have : ∀ j, dC j (a * b) = a * dC j b + b * dC j a := fun j => Subtype.ext (by
      show taylorDerivative T j ((a : K) * b) = (a : K) * taylorDerivative T j b + (b : K) * taylorDerivative T j a
      rw [taylorDerivative_mul hTc]; ring)
    simp only [AddMonoidHom.coe_toIntLinearMap, L0, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Derivation.leibniz, this, add_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul]
    abel)
  have hδ : ∀ c, δ c = differentialDefectSubalgebra T C hτC c (fun j => hdC c c.2 j) := fun c => rfl
  have hgenδ : ∀ s (hs : s ∈ G), δ ⟨s, hAC (hG ▸ Algebra.subset_adjoin hs)⟩ = 0 := fun s hs => by
    rw [hδ]; exact hgen s hs
  have hpC : (p : C) = 0 := Subtype.ext (by simp [hpK])
  have hpow : ∀ y : C, δ (y ^ p) = 0 := by
    intro y
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul C, hpC, zero_smul]
  have hA : ∀ a (ha : a ∈ A), δ ⟨a, hAC ha⟩ = 0 := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin S (G : Set K) := hG ▸ ha
    induction ha' using Algebra.adjoin_induction with
    | mem s hs => exact hgenδ s hs
    | algebraMap c =>
      obtain ⟨m, σ', b, hσ, hb, hc⟩ := hGd c
      have e : (⟨algebraMap S K c, hAC (hG ▸ Subalgebra.algebraMap_mem _ c)⟩ : C) =
          ∑ i, (⟨σ' i, hAC (hG ▸ Algebra.subset_adjoin (hσ i))⟩ : C) * (⟨b i, hAC (hb i)⟩ : C) ^ p :=
        Subtype.ext (by
          refine (show ((⟨algebraMap S K c, hAC (hG ▸ Subalgebra.algebraMap_mem _ c)⟩ : C) : K) = algebraMap S K c from rfl).trans ?_
          rw [hc]; simp)
      rw [e, map_sum]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [Derivation.leibniz, hpow, hgenδ _ (hσ i), smul_zero, smul_zero, add_zero]
    | add x y hx' hy' hx hy =>
      have : (⟨x + y, hAC (hG ▸ Subalgebra.add_mem _ hx' hy')⟩ : C) =
          ⟨x, hAC (hG ▸ hx')⟩ + ⟨y, hAC (hG ▸ hy')⟩ := rfl
      rw [this, map_add, hx (hG ▸ hx'), hy (hG ▸ hy'), add_zero]
    | mul x y hx' hy' hx hy =>
      have : (⟨x * y, hAC (hG ▸ Subalgebra.mul_mem _ hx' hy')⟩ : C) =
          ⟨x, hAC (hG ▸ hx')⟩ * ⟨y, hAC (hG ▸ hy')⟩ := rfl
      rw [this, Derivation.leibniz, hx (hG ▸ hx'), hy (hG ▸ hy'), smul_zero, smul_zero, add_zero]
  obtain ⟨a, ha, h, hh, h0, hhi, hx⟩ := hquot x x.2
  have hxa : (⟨a, hAC ha⟩ : C) = x * ⟨h, hAC hh⟩ :=
    Subtype.ext (by show a = (x : K) * h; rw [hx, mul_assoc, inv_mul_cancel₀ h0, mul_one])
  have e := hA a ha
  rw [hxa, Derivation.leibniz, hA h hh, smul_zero, zero_add] at e
  have hu : IsUnit (⟨h, hAC hh⟩ : C) :=
    isUnit_iff_exists_inv.2 ⟨⟨h⁻¹, hhi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  rw [← hδ]
  exact hu.smul_eq_zero.1 e

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal
open PowerSeries

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

theorem exists_pBasis_decomposition_of_frobenius_finite (h : (frobenius κ p).Finite) :
    ∃ (m : ℕ) (σ : Fin m → κ), ∀ c : κ, ∃ a : Fin m → κ, c = ∑ i, σ i * a i ^ p := by
  let M : Module κ κ := (frobenius κ p).toAlgebra.toModule
  obtain ⟨s, hs⟩ := @Module.Finite.fg_top κ κ _ _ M h
  refine ⟨s.card, fun i => (s.equivFin.symm i : κ), fun c => ?_⟩
  have hc : c ∈ @Submodule.span κ κ _ _ M (s : Set κ) := hs ▸ Submodule.mem_top
  obtain ⟨f, -, hf⟩ := (@Submodule.mem_span_finset κ κ _ _ M s c).1 hc
  refine ⟨fun i => f (s.equivFin.symm i), ?_⟩
  rw [← hf, ← Finset.sum_coe_sort s]
  refine Fintype.sum_equiv s.equivFin _ _ (fun x => ?_)
  simp only [Equiv.symm_apply_apply]
  show frobenius κ p (f x) * x = x * f x ^ p
  rw [frobenius_def, mul_comm]

end

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {S : Type u} [Field S] [Algebra S K]
  {v : Valuation K ℝ≥0}

def strictDenominatorLocalizationOver (θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K) (A : Subalgebra S K) (ρ : ℝ≥0) : Subalgebra S K :=
  { (strictDenominatorLocalization (v := v) θ (toPrimeSubalgebra p A.toSubring) ρ).toSubring with
    algebraMap_mem' := fun c => mem_strictDenominatorLocalization_of_mem (v := v) (θ := θ) (ρ := ρ)
      (show algebraMap S K c ∈ toPrimeSubalgebra p A.toSubring from A.algebraMap_mem c) }

theorem mem_strictDenominatorLocalizationOver {θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K} {A : Subalgebra S K} {ρ : ℝ≥0} {x : K} :
    x ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ ↔ x ∈ strictDenominatorLocalization (v := v) θ (toPrimeSubalgebra p A.toSubring) ρ := Iff.rfl

theorem essFiniteType_strictDenominatorLocalizationOver (θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (A : Subalgebra S K) (ρ : ℝ≥0) (hFG : A.FG) : Algebra.EssFiniteType S (strictDenominatorLocalizationOver (v := v) p θ A ρ) := by
  have hle : A ≤ strictDenominatorLocalizationOver (v := v) p θ A ρ := fun a ha => mem_strictDenominatorLocalization_of_mem (v := v) (θ := θ) (ρ := ρ)
    (show a ∈ toPrimeSubalgebra p A.toSubring from ha)
  letI : Algebra A (strictDenominatorLocalizationOver (v := v) p θ A ρ) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower S A (strictDenominatorLocalizationOver (v := v) p θ A ρ) :=
    IsScalarTower.of_algebraMap_eq (fun c => Subtype.ext rfl)
  let U : Submonoid A :=
    { carrier := {h | ConstantCoeffStrictlyDominates v ρ (θ (h : K))}
      mul_mem' := fun {a b} ha hb => by
        show ConstantCoeffStrictlyDominates v ρ (θ ((a : K) * b)); rw [map_mul]; exact constantCoeffStrictlyDominates_mul ha hb
      one_mem' := by
        show ConstantCoeffStrictlyDominates v ρ (θ ((1 : A) : K)); rw [OneMemClass.coe_one, map_one]
        exact constantCoeffStrictlyDominates_one ρ }
  haveI : IsLocalization U (strictDenominatorLocalizationOver (v := v) p θ A ρ) := by
    refine (isLocalization_iff_isLocalizationMap _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · refine isUnit_iff_exists_inv.2 ⟨⟨((y : A) : K)⁻¹, inv_mem_strictDenominatorLocalization (v := v) (θ := θ)
        (show ((y : A) : K) ∈ toPrimeSubalgebra p A.toSubring from (y : A).2) y.2⟩, ?_⟩
      apply Subtype.ext
      show ((y : A) : K) * ((y : A) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (ne_zero_of_constantCoeffStrictlyDominates hc y.2)
    · obtain ⟨a, ha, h, hh, hs, hz⟩ := (mem_strictDenominatorLocalizationOver p).1 z.2
      refine ⟨(⟨a, ha⟩, ⟨⟨h, hh⟩, hs⟩), Subtype.ext ?_⟩
      show (z : K) * h = a
      rw [hz, div_mul_cancel₀ _ (ne_zero_of_constantCoeffStrictlyDominates hc hs)]
    · refine ⟨1, ?_⟩
      have h' : ((x : A) : K) = ((y : A) : K) :=
        congrArg (fun z : strictDenominatorLocalizationOver (v := v) p θ A ρ => (z : K)) h
      have : x = y := Subtype.ext h'
      rw [this]
  haveI : Algebra.EssFiniteType A (strictDenominatorLocalizationOver (v := v) p θ A ρ) :=
    Algebra.EssFiniteType.of_isLocalization (S := strictDenominatorLocalizationOver (v := v) p θ A ρ) U
  haveI : Algebra.FiniteType S A := (Subalgebra.fg_iff_finiteType A).1 hFG
  exact Algebra.EssFiniteType.comp S A (strictDenominatorLocalizationOver (v := v) p θ A ρ)

theorem taylorDerivative_mem_strictDenominatorLocalizationOver {k : Type u} [Field k] [Algebra k K] {n : ℕ} {T : K →ₐ[k] MvPowerSeries (Fin n) K}
    (θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g) (A : Subalgebra S K) (ρ : ℝ≥0)
    (G : Finset K) (hG : Algebra.adjoin S (G : Set K) = A) (hGd : HasPowerDecomposition p A G)
    (hgen : ∀ s ∈ G, ∀ j, taylorDerivative T j s ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ) :
    ∀ g ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ, ∀ j, taylorDerivative T j g ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := by
  have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
  have hmem : ∀ a ∈ A, a ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := fun a ha => mem_strictDenominatorLocalization_of_mem (v := v) (θ := θ) (ρ := ρ)
    (show a ∈ toPrimeSubalgebra p A.toSubring from ha)
  have hA : ∀ a ∈ A, ∀ j, taylorDerivative T j a ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := by
    intro a ha j
    rw [← hG] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hgen x hx j
    | algebraMap c =>
      obtain ⟨m, σ', b, hσ, hb, hcd⟩ := hGd c
      rw [hcd, map_sum]
      refine Subalgebra.sum_mem _ (fun i _ => ?_)
      rw [taylorDerivative_mul hTc, leibniz_pow_eq_zero_of_natCast_eq_zero p hpK (taylorDerivative T j) (taylorDerivative_mul hTc j), mul_zero, zero_add]
      exact Subalgebra.mul_mem _ (hgen _ (hσ i) j) (Subalgebra.pow_mem _ (hmem _ (hb i)) _)
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      rw [taylorDerivative_mul hTc]
      rw [hG] at hx' hy'
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hmem _ hx') hy)
        (Subalgebra.mul_mem _ hx (hmem _ hy'))
  intro g hg j
  obtain ⟨a, ha, h, hh, hs, rfl⟩ := (mem_strictDenominatorLocalizationOver p).1 hg
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hs
  rw [div_eq_mul_inv, taylorDerivative_mul hTc, taylorDerivative_inv hTc j hh0]
  have hi : h⁻¹ ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := inv_mem_strictDenominatorLocalization (v := v) (θ := θ) hh hs
  exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (hmem a ha)
    (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hi hi) (hA h hh j))))
    (Subalgebra.mul_mem _ (hA a ha j) hi)

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal
open PowerSeries Filter Topology

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {S : Type u} [Field S] [Algebra S K]
  {v : Valuation K ℝ≥0} {n : ℕ}

theorem mem_strictDenominatorLocalizationOver_of_mem {θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K} {A : Subalgebra S K} {ρ : ℝ≥0} {a : K}
    (ha : a ∈ A) : a ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ :=
  mem_strictDenominatorLocalization_of_mem (v := v) (θ := θ) (ρ := ρ) (show a ∈ toPrimeSubalgebra p A.toSubring from ha)

theorem hasBoundedDualDerivations_strictDenominatorLocalizationOver (θ0 : K →+* PowerSeries K) (hc : ∀ g, coeff 0 (θ0 g) = g)
    (T0 : K →+* MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T0 g) = g)
    {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : ∀ i, T0 (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hdec : ∀ g, ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p) {c : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (MvPowerSeries.coeff I (T0 g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g)
    (A : Subalgebra S K) (hFG : A.FG) (G : Finset K) (hG : Algebra.adjoin S (G : Set K) = A)
    (hGd : HasPowerDecomposition p A G)
    (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) (hstab : ∀ g ∈ A, ∀ m, coeff m (θ0 g) ∈ A)
    {Λ' : ℝ≥0}
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ0 (coeff l (θ0 g)))) * Λ' ^ (m + l) ≤ C)
    {ρ c0' : ℝ≥0} (hρΛ' : ρ < Λ') (hρ0 : 0 < ρ)
    (hirr : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j)
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ0 g))
    (hτA : ∀ i, τ i ∈ strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ) (hτs : ∀ i, ConstantCoeffStrictlyDominates v ρ (θ0 (τ i)))
    (hdet : ConstantCoeffStrictlyDominates v ρ (normalizedJacobian (toPrimeAlgHomMvPowerSeries p T0) (toPrimeAlgHomPowerSeries p θ0) τ).det)
    (hcx : c ^ 2 * (max (c ^ 2) 1 ^ n * c0') < 1)
    (hx2 : max (c ^ 2) 1 ^ n * (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ^ 2 ≤ max (c ^ 2) 1 ^ n * c0')
    (hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom (toPrimeAlgHomPowerSeries p θ0) (τ i) -
      shiftedTaylorSubst (toPrimeAlgHomPowerSeries p θ0) (toPrimeAlgHomMvPowerSeries p T0) (fun _ => 0) (τ i)) (c0' * v (τ i)) d)
    (hdgen : ∀ s ∈ G, ∀ j, taylorDerivative (toPrimeAlgHomMvPowerSeries p T0) j s ∈ strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ)
    (hkah : ∀ s (hs : s ∈ G), differentialDefectSubalgebra (toPrimeAlgHomMvPowerSeries p T0) (strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ) hτA
      ⟨s, mem_strictDenominatorLocalizationOver_of_mem p (hG ▸ Algebra.subset_adjoin hs)⟩ (fun j => hdgen s hs j) = 0)
    (Sf : Finset K) (hS : ∀ s ∈ Sf, s ∈ strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ ∧ ConstantCoeffStrictlyDominates v ρ (θ0 s)) :
    IsAlmostIterativeAtRadius v θ0 ρ (strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ).toSubring (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ∧
      HasBoundedDualDerivations v θ0 ρ (strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ) ∧
      ∀ s ∈ Sf, s ∈ strictDenominatorLocalizationOver (v := v) p (toPrimeAlgHomPowerSeries p θ0) A ρ ∧ IsConstantTermDominant v θ0 ρ s := by
  set θ := toPrimeAlgHomPowerSeries p θ0 with hθdef
  set T := toPrimeAlgHomMvPowerSeries p T0 with hTdef
  have hc' : ∀ g, coeff 0 (θ g) = g := hc
  have hTc' : ∀ g, MvPowerSeries.constantCoeff (T g) = g := hTc
  have hτ' : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i := hτ
  set Ap := toPrimeSubalgebra p A.toSubring with hApdef
  set κc := max (c ^ 2) 1 ^ n
  set x := κc * c0'
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  have hT1 : ∀ j y, v (taylorDerivative T j y) * v (τ j) ≤ c ^ 2 * v y := by
    intro j y
    have := hTay y (Finsupp.single j 1)
    simp only [Finsupp.degree_single, mul_one] at this
    have hp : ∏ i, v (τ i) ^ (Finsupp.single j 1 : Fin n →₀ ℕ) i = v (τ j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    rw [hp] at this; exact this
  have hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorDerivative T i g) * coeffwiseDerivative T j (θ (τ i)) := fun j g =>
    coeffwiseDerivative_map_eq_sum_of_pBasis p hTc' hτ' hdec θ (fun g => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hc g) j g
  have hτb : ∀ i m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i) := fun i m => by
    have := weightedValue_le_of_constantCoeffStrictlyDominates (hτs i) m; rw [hc] at this; exact this
  have hJb : ∀ i j, WeightedCoeffBounded v ρ (normalizedJacobian T θ τ i j) (max (c ^ 2) 1) := by
    intro i j
    refine weightedCoeffBounded_mono (weightedCoeffBounded_normalizedJacobian hτ0 hT1 θ (fun i => v (τ i)) hτb i j) ?_
    rw [mul_div_assoc, div_self (hvτ i).ne', mul_one]; exact le_max_left _ _
  have h0det := coeff_zero_det_normalizedJacobian θ hc' hτ0 hτ'
  obtain ⟨Jinv, hJ, hJinv⟩ := exists_inv_normalizedJacobian_weightedValue_le θ (le_max_right _ _) hdet h0det hJb
  have hr0 : ∀ j, MvPowerSeries.constantCoeff (iteratedTaylorRingHom θ (τ j) - shiftedTaylorSubst θ T (fun _ => 0) (τ j)) = 0 :=
    fun j => by rw [map_sub, constantCoeff_iteratedTaylorRingHom θ hc', constantCoeff_shiftedTaylorSubst θ T hc' hTc' (by simp), sub_self]
  obtain ⟨ε, hε0, hεb, hεeq⟩ := exists_shiftedTaylorSubst_eq_iteratedTaylorRingHom θ T Jinv hτ0 hJ hTay hcx.le hτb hJinv hr0 hrb le_rfl hx2
  have hall := iteratedTaylorRingHom_eq_shiftedTaylorSubst_of_pBasis p θ T hc' hTc' hdec hε0 hεeq
  have hnull := weightedCoeffTendsToZero_of_mem_strictDenominatorLocalization θ hc' Ap hρΛ' hover
  have hquot : ∀ c ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ, ∃ a ∈ A, ∃ h ∈ A, h ≠ 0 ∧ h⁻¹ ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ ∧
      c = a * h⁻¹ := by
    intro c hcm
    obtain ⟨a, ha, h, hh, hs, rfl⟩ := (mem_strictDenominatorLocalizationOver p).1 hcm
    exact ⟨a, ha, h, hh, ne_zero_of_constantCoeffStrictlyDominates hc' hs, inv_mem_strictDenominatorLocalization (v := v) (θ := θ) hh hs, div_eq_mul_inv a h⟩
  have hdA := taylorDerivative_mem_strictDenominatorLocalizationOver p θ hc' hTc' A ρ G hG hGd hdgen
  refine ⟨⟨hρ0, hcx, fun g => hc g, hirr, fun g hg => tendsto_of_weightedCoeffTendsToZero (hnull g hg),
    coeff_mem_strictDenominatorLocalization θ hc' Ap hstab, inv_mem_strictDenominatorLocalization_of_isIndexZero θ hc' Ap, fun g hg l m => ?_, exists_ne_zero_not_isIndexZero θ hc' Ap hfrac hex⟩,
    ⟨essFiniteType_strictDenominatorLocalizationOver p θ hc' A ρ hFG, fun g => ?_, n, fun i => ⟨τ i, hτA i⟩,
      fun j g => ⟨taylorDerivative T j g, hdA g g.2 j⟩,
      c ^ 2 * κc * ∑ l, (v (τ l))⁻¹, fun g => ?_, fun j g => ?_⟩,
    fun s hs => ⟨(hS s hs).1, (isIndexZero_iff_constantCoeffStrictlyDominates θ hc' s).2 (hS s hs).2⟩⟩
  · exact valuation_coeff_sub_le_of_iteratedTaylorRingHom_eq θ T hTc' hTay hcx.le hε0 hεb g (hall g) (weightedValue_le_gaussNorm θ (hnull g hg)) l m
  · obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
    exact ⟨a, mem_strictDenominatorLocalizationOver_of_mem p ha, h, mem_strictDenominatorLocalizationOver_of_mem p hh, rfl⟩
  · have hz := differentialDefectSubalgebra_eq_zero_of_generators p hTc' (strictDenominatorLocalizationOver (v := v) p θ A ρ) hτA hdA A (fun a ha => mem_strictDenominatorLocalizationOver_of_mem p ha)
      G hG hGd hquot hkah g
    exact sub_eq_zero.1 hz
  · have hb := weightedCoeffBounded_taylorDerivative θ hτ0 hT1 hch hdet hJb (g : K) (gaussNorm v θ ρ g) (weightedValue_le_gaussNorm θ (hnull g g.2)) j
    rw [h0det, map_one, inv_one, one_mul] at hb
    show gaussNorm v θ ρ (taylorDerivative T j g) ≤ _
    refine ciSup_le (fun m => (hb m).trans ?_)
    rw [div_eq_mul_inv]
    calc c ^ 2 * gaussNorm v θ ρ g * κc * (v (τ j))⁻¹ = c ^ 2 * κc * (v (τ j))⁻¹ * gaussNorm v θ ρ g := by ring
      _ ≤ (c ^ 2 * κc * ∑ l, (v (τ l))⁻¹) * gaussNorm v θ ρ g := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
        exact Finset.single_le_sum (f := fun l => (v (τ l))⁻¹) (fun _ _ => by positivity)
          (Finset.mem_univ j)

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal
open PowerSeries Filter Topology

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

def ExistsTaylorMapOfOrthoPBasis (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (n : ℕ) (τ : Fin n → K) (c : ℝ≥0), 1 ≤ c →
    IsOrthoPBasis v p τ c → ∃ T : K →+* MvPowerSeries (Fin n) K, (∀ g, MvPowerSeries.constantCoeff (T g) = g) ∧
      (∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) ∧
      ∀ g (I : Fin n →₀ ℕ), v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g

theorem ne_zero_of_isOrthoPBasis (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] {v : Valuation K ℝ≥0} {n : ℕ}
    {τ : Fin n → K} {c : ℝ≥0} (h : IsOrthoPBasis v p τ c) (i : Fin n) : τ i ≠ 0 := by
  intro h0
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let I0 : Fin n → Fin p := fun j => if j = i then ⟨1, hp1⟩ else ⟨0, by omega⟩
  classical
  let a : (Fin n → Fin p) → K := fun I => if I = I0 then 1 else 0
  have hsum : ∑ I, evalMonomial τ I * a I ^ p = 0 := by
    rw [Finset.sum_eq_single I0]
    · simp only [a, if_true, one_pow, mul_one]
      unfold evalMonomial
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [I0, h0])
    · intro b _ hb; simp [a, hb, zero_pow (Fact.out : p.Prime).ne_zero]
    · simp
  have := congrFun (h.1 a hsum) I0
  simp [a] at this

variable (p : ℕ) [Fact p.Prime]

theorem exists_hasBoundedDualDerivations_of_isStableConvergentModel {K S : Type u} [Field K] [CharP K p] [Field S] [Algebra S K] (v : Valuation K ℝ≥0)
    (hk : ∀ c : S, c ≠ 0 → v (algebraMap S K c) = 1) (hEss : Algebra.EssFiniteType S K)
    (hdecS : ∃ (m : ℕ) (σ : Fin m → S), ∀ c : S, ∃ a : Fin m → S, c = ∑ i, σ i * a i ^ p)
    (N : ℕ) (hON : ∀ c : ℝ≥0, 1 < c → ∃ τ : Fin N → K, IsOrthoPBasis v p τ c) (hT : ExistsTaylorMapOfOrthoPBasis.{u} p)
    (θ0 : K →+* PowerSeries K) (Λ Λ' : ℝ≥0) (A : Subalgebra S K) (hOv : IsStableConvergentModel v θ0 Λ Λ' A)
    (Sf : Finset K) (hS0 : 0 ∉ Sf) :
    ∃ (θ' : K →+* PowerSeries K) (ρ c : ℝ≥0) (A' : Subalgebra S K),
      IsAlmostIterativeAtRadius v θ' ρ A'.toSubring c ∧ HasBoundedDualDerivations v θ' ρ A' ∧
      (∀ s ∈ Sf, s ∈ A' ∧ IsConstantTermDominant v θ' ρ s) ∧
      ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : S, a ≠ 0 → ∀ m, 0 < m → v (powerSeriesCoeff θ' m (algebraMap S K a)) * ρ ^ m ≤ c' := by
  obtain ⟨hFam, hΛΛ', hFG, hfrac, hstab, hover, hmarg⟩ := hOv
  let θ : K →ₐ[(⊥ : Subfield K)] PowerSeries K := toPrimeAlgHomPowerSeries p θ0
  have hc : ∀ g, coeff 0 (θ g) = g := hFam.const
  have hc0 : ∀ g, coeff 0 (θ0 g) = g := hFam.const
  have hΛ0 : 0 < Λ := hFam.pos
  have hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g := hFam.coeff_mul_pow_degree_lt
  obtain ⟨c0, hc0c, hgrp⟩ := hFam.grp
  have hgrp' : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g := hgrp
  have hover' : ∀ g ∈ toPrimeSubalgebra p A.toSubring, ∃ C : ℝ≥0, ∀ l m,
      v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C := hover
  have hstab' : ∀ g ∈ A, ∀ m, coeff m (θ0 g) ∈ A := hstab
  set Ap := toPrimeSubalgebra p A.toSubring with hApdef
  have hfracp : ∀ g : K, ∃ a ∈ Ap, ∃ h ∈ Ap, g = a / h := hfrac
  set c0' : ℝ≥0 := (c0 + 1) / 2 with hc0'def
  have hc0c0' : c0 < c0' := by rw [hc0'def]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hc0'1 : c0' < 1 := by rw [hc0'def, div_lt_one (by norm_num)]; linarith
  obtain ⟨c, hc1, hcN⟩ := exists_one_lt_pow_mul_le_one hc0'1 (4 * N + 4)
  obtain ⟨τ, hOPB⟩ := hON c hc1
  obtain ⟨hcc0, hcx, hx2⟩ := mul_lt_one_of_pow_mul_le_one hc1 (le_refl N) hc0c0' hcN
  obtain ⟨T0, hTc, hTτ, hTay⟩ := hT K v N τ c hc1.le hOPB
  let T : K →ₐ[(⊥ : Subfield K)] MvPowerSeries (Fin N) K := toPrimeAlgHomMvPowerSeries p T0
  have hTc' : ∀ g, MvPowerSeries.constantCoeff (T g) = g := hTc
  have hTτ' : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i := hTτ
  have hτ0 : ∀ i, τ i ≠ 0 := ne_zero_of_isOrthoPBasis p hOPB
  have hdec : ∀ g, ∃ a : (Fin N → Fin p) → K, g = ∑ I, evalMonomial τ I * a I ^ p := fun g =>
    (hOPB.2 g).elim fun a ha => ⟨a, ha.1⟩
  have hT1 : ∀ j y, v (taylorDerivative T j y) * v (τ j) ≤ c ^ 2 * v y := by
    intro j y
    have := hTay y (Finsupp.single j 1)
    simp only [Finsupp.degree_single, mul_one] at this
    have hp : ∏ i, v (τ i) ^ (Finsupp.single j 1 : Fin N →₀ ℕ) i = v (τ j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    rw [hp] at this; exact this
  have hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorDerivative T i g) * coeffwiseDerivative T j (θ (τ i)) := fun j g =>
    coeffwiseDerivative_map_eq_sum_of_pBasis p hTc' hTτ' hdec θ (fun g => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hc g) j g
  choose τa hτa τh hτh hτh0 hτeq using fun i => exists_eq_div_ne_zero Ap hfracp (τ i)
  have hτa0 : ∀ i, τa i ≠ 0 := fun i h0 => hτ0 i (by rw [hτeq i, h0, zero_div])
  choose sa hsa sh hsh hsh0 hseq using fun s : Sf => exists_eq_div_ne_zero Ap hfracp (s : K)
  have hsa0 : ∀ s : Sf, sa s ≠ 0 := fun s h0 => hS0 (by
    have := hseq s; rw [h0, zero_div] at this; rw [← this]; exact s.2)
  obtain ⟨G0, hG0⟩ := id hFG
  obtain ⟨mσ, σ, hσ⟩ := hdecS
  classical
  let G : Finset K := G0 ∪ Finset.univ.image (fun i => algebraMap S K (σ i))
  have hG : Algebra.adjoin S (G : Set K) = A := by
    refine le_antisymm (Algebra.adjoin_le ?_) ?_
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · rw [← hG0]; exact Algebra.subset_adjoin hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact A.algebraMap_mem _
    · rw [← hG0]; exact Algebra.adjoin_mono (by intro x hx; exact Finset.mem_union_left _ hx)
  have hGd : HasPowerDecomposition p A G := by
    intro c'
    obtain ⟨a, ha⟩ := hσ c'
    refine ⟨mσ, fun i => algebraMap S K (σ i), fun i => algebraMap S K (a i), fun i => ?_,
      fun i => A.algebraMap_mem _, ?_⟩
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    · rw [ha, map_sum]; simp [map_mul, map_pow]
  have hsG : ∀ s : G, (s : K) ∈ A := fun s => hG ▸ Algebra.subset_adjoin s.2
  choose da hda dh hdh hdh0 hdeq using fun (s : G) (j : Fin N) => exists_eq_div_ne_zero Ap hfracp (taylorDerivative T j s)
  have sev := fun {a : K} (ha : a ∈ Ap) (ha0 : a ≠ 0) =>
    eventually_constantCoeffStrictlyDominates_of_mem (v := v) θ hc Ap hΛΛ' hinZ hover' ha ha0
  have ev0 : ∀ᶠ r in 𝓝 Λ, r < Λ' ∧ (∀ i, ConstantCoeffStrictlyDominates v r (θ (τh i))) ∧
      ∀ s j, ConstantCoeffStrictlyDominates v r (θ (dh s j)) :=
    (eventually_lt_nhds hΛΛ').and ((Filter.eventually_all.2 fun i => sev (hτh i) (hτh0 i)).and
      (Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun j => sev (hdh s j) (hdh0 s j)))
  obtain ⟨b0, hb0, hP0⟩ := exists_forall_mem_Ioo_of_eventually_nhds ev0
  obtain ⟨ρ₀, hρ₀1, hρ₀2⟩ := exists_between hb0
  obtain ⟨hρ₀Λ', hτhs0, hdhs0⟩ := hP0 ρ₀ hρ₀1 hρ₀2
  have hτB : ∀ i, τ i ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ₀ := fun i => ⟨τa i, hτa i, τh i, hτh i, hτhs0 i, hτeq i⟩
  have hdB : ∀ (s : G) j, taylorDerivative T j s ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ₀ :=
    fun s j => ⟨da s j, hda s j, dh s j, hdh s j, hdhs0 s j, hdeq s j⟩
  have hfracB : ∀ g : K, ∃ a ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ₀, ∃ h ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ₀, g = a / h := by
    intro g
    obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
    exact ⟨a, mem_strictDenominatorLocalizationOver_of_mem p ha, h, mem_strictDenominatorLocalizationOver_of_mem p hh, rfl⟩
  choose m hm0 hmk using fun s : G => exists_smul_differentialDefectSubalgebra_eq_zero p hTc' hTτ' hdec (strictDenominatorLocalizationOver (v := v) p θ A ρ₀) hfracB hτB
    ⟨s, mem_strictDenominatorLocalizationOver_of_mem p (hsG s)⟩ (fun j => hdB s j)
  choose ma hma mh hmh hmhs hmeq using fun s : G => (mem_strictDenominatorLocalizationOver p).1 (m s).2
  have hma0 : ∀ s, ma s ≠ 0 := fun s h0 => hm0 s (Subtype.ext (by
    show ((m s : _) : K) = 0; rw [hmeq s, h0, zero_div]))
  have hinZ' : ∀ g m, weightedValue v Λ (θ g) m ≤ v g := by
    intro g m
    by_cases hg : g = 0
    · simp [hg, weightedValue]
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, weightedValue_zero_eq, hc]
    · exact (hinZ g hg m h).le
  have hnall := weightedCoeffTendsToZero_of_forall_eq_div (v := v) θ hc Ap hfracp hΛΛ' hinZ hover'
  have hdetΛ : ConstantCoeffStrictlyDominates v Λ (normalizedJacobian T θ τ).det :=
    constantCoeffStrictlyDominates_det_normalizedJacobian θ hc hτ0 hTτ' hinZ' hgrp' hT1 hch (fun _ _ _ => hnall _) (fun _ => hnall _) hcc0
  have hτnull0 : ∀ i, WeightedCoeffTendsToZero v ρ₀ (θ (τ i)) := fun i => by
    rw [hτeq i]
    exact weightedCoeffTendsToZero_div θ hc (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ₀Λ' (hover' _ (hτa i))) (hτhs0 i)
      (weightedCoeffTendsToZero_of_iterate_bounded θ hc hρ₀Λ' (hover' _ (hτh i)))
  choose Bτ _ hBτ using fun i => exists_weightedValue_le_of_weightedCoeffTendsToZero (hτnull0 i)
  have hdetbd := weightedCoeffBounded_det (normalizedJacobian T θ τ) _ (weightedCoeffBounded_normalizedJacobian hτ0 hT1 θ Bτ hBτ)
  have evdet := eventually_constantCoeffStrictlyDominates hρ₀1 hdetΛ hdetbd
  have ev : ∀ᶠ r in 𝓝 Λ, r < ρ₀ ∧ ConstantCoeffStrictlyDominates v r (normalizedJacobian T θ τ).det ∧ (∀ i, ConstantCoeffStrictlyDominates v r (θ (τa i))) ∧
      (∀ s : Sf, ConstantCoeffStrictlyDominates v r (θ (sa s)) ∧ ConstantCoeffStrictlyDominates v r (θ (sh s))) ∧ (∀ s : G, ConstantCoeffStrictlyDominates v r (θ (ma s))) ∧
      (∀ i l m, v (coeff m (θ (coeff l (θ (τa i)))) - ((m + l).choose l : K) *
        coeff (m + l) (θ (τa i))) * r ^ (m + l) ≤ c0' * v (τa i)) ∧
      (∀ i l m, v (coeff m (θ (coeff l (θ (τh i)))) - ((m + l).choose l : K) *
        coeff (m + l) (θ (τh i))) * r ^ (m + l) ≤ c0' * v (τh i)) :=
    (eventually_lt_nhds hρ₀1).and (evdet.and ((Filter.eventually_all.2 fun i => sev (hτa i) (hτa0 i)).and
      ((Filter.eventually_all.2 fun s => (sev (hsa s) (hsa0 s)).and (sev (hsh s) (hsh0 s))).and
      ((Filter.eventually_all.2 fun s => sev (hma s) (hma0 s)).and
      ((Filter.eventually_all.2 fun i => eventually_coeff_iterate_sub_choose_mul_le θ hc hΛΛ' hΛ0 hc0c0' hgrp' (τa i) (hτa0 i)
          _ (hover' _ (hτa i)).choose_spec).and
        (Filter.eventually_all.2 fun i => eventually_coeff_iterate_sub_choose_mul_le θ hc hΛΛ' hΛ0 hc0c0' hgrp' (τh i) (hτh0 i)
          _ (hover' _ (hτh i)).choose_spec))))))
  obtain ⟨b, hb, hP⟩ := exists_forall_mem_Ioo_of_eventually_nhds ev
  obtain ⟨ρ, hρ1, hρ2, hirr⟩ := exists_mem_Ioo_val_mul_pow_injective v hk hEss hb
  obtain ⟨hρρ₀, hdet, hτas, hss, hmas, hga, hgh⟩ := hP ρ hρ1 hρ2
  have hρ0 : 0 < ρ := lt_trans hΛ0 hρ1
  have hle : strictDenominatorLocalizationOver (v := v) p θ A ρ₀ ≤ strictDenominatorLocalizationOver (v := v) p θ A ρ := by
    rintro _ ⟨a, ha, h, hh, hs, rfl⟩; exact ⟨a, ha, h, hh, constantCoeffStrictlyDominates_of_le hρρ₀.le hs, rfl⟩
  have hτA : ∀ i, τ i ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := fun i => hle (hτB i)
  have hτs : ∀ i, ConstantCoeffStrictlyDominates v ρ (θ (τ i)) := fun i => by
    rw [hτeq i]; exact constantCoeffStrictlyDominates_div θ hc (hτas i) (constantCoeffStrictlyDominates_of_le hρρ₀.le (hτhs0 i))
  have hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ g) := by
    obtain ⟨g, hg0, mm, hmm, hgm⟩ := hFam.exits ρ hρ1
    refine ⟨g, hg0, fun hs => ?_⟩
    have := hs.2 mm hmm
    rw [weightedValue_zero_eq, hc] at this
    exact absurd hgm (not_le.2 this)
  have hrb : ∀ i d, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (iteratedTaylorRingHom θ (τ i) - shiftedTaylorSubst θ T (fun _ => 0) (τ i))
      (c0' * v (τ i)) d := fun i d => by
    rw [hτeq i]
    exact weightedCoeffBoundedUpToDegree_sub_div θ hc T hTc' hc0'1.le (hτas i) (constantCoeffStrictlyDominates_of_le hρρ₀.le (hτhs0 i)) (hga i) (hgh i) d
  have hdgen : ∀ s ∈ G, ∀ j, taylorDerivative T j s ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ := fun s hs j => hle (hdB ⟨s, hs⟩ j)
  have hkah : ∀ s (hs : s ∈ G), differentialDefectSubalgebra T (strictDenominatorLocalizationOver (v := v) p θ A ρ) hτA
      ⟨s, mem_strictDenominatorLocalizationOver_of_mem p (hG ▸ Algebra.subset_adjoin hs)⟩ (fun j => hdgen s hs j) = 0 := by
    intro s hs
    have hmC : ((m ⟨s, hs⟩ : strictDenominatorLocalizationOver (v := v) p θ A ρ₀) : K)⁻¹ ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ :=
      ⟨mh ⟨s, hs⟩, hmh _, ma ⟨s, hs⟩, hma _, hmas _, by rw [hmeq, inv_div]⟩
    have hm0' : ((m ⟨s, hs⟩ : strictDenominatorLocalizationOver (v := v) p θ A ρ₀) : K) ≠ 0 := fun h0 =>
      hm0 ⟨s, hs⟩ (Subtype.ext h0)
    exact differentialDefectSubalgebra_eq_zero_of_smul_eq_zero _ _ hle hτB ⟨s, mem_strictDenominatorLocalizationOver_of_mem p (hsG ⟨s, hs⟩)⟩ (fun j => hdB ⟨s, hs⟩ j)
      (m ⟨s, hs⟩) (hmk ⟨s, hs⟩) hmC hm0'
  have hSA : ∀ s ∈ Sf, s ∈ strictDenominatorLocalizationOver (v := v) p θ A ρ ∧ ConstantCoeffStrictlyDominates v ρ (θ0 s) := by
    intro s hs
    have e : s = sa ⟨s, hs⟩ / sh ⟨s, hs⟩ := hseq ⟨s, hs⟩
    refine ⟨⟨sa ⟨s, hs⟩, hsa _, sh ⟨s, hs⟩, hsh _, (hss ⟨s, hs⟩).2, e⟩, ?_⟩
    rw [e]; exact constantCoeffStrictlyDominates_div θ hc (hss ⟨s, hs⟩).1 (hss ⟨s, hs⟩).2
  obtain ⟨h1, h2, h3⟩ := hasBoundedDualDerivations_strictDenominatorLocalizationOver p θ0 hc0 T0 hTc hτ0 hTτ hdec hTay A hFG G hG hGd hfrac hstab' hover
    (lt_trans hρρ₀ hρ₀Λ') hρ0 hirr hex hτA hτs hdet hcx hx2 hrb hdgen hkah Sf hSA
  refine ⟨θ0, ρ, _, strictDenominatorLocalizationOver (v := v) p θ A ρ, h1, h2, h3, ?_⟩
  obtain ⟨cm, hcm1, hcm⟩ := hmarg
  refine ⟨cm, hcm1, fun a ha mm hmm => le_trans ?_ (hcm a ha mm hmm)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (lt_trans hρρ₀ hρ₀Λ').le mm) zero_le

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsOrthoPBasisOfThick : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L) → ∃ N : ℕ, ∀ c : ℝ≥0, 1 < c → ∃ τ : Fin N → L, IsOrthoPBasis (Desingularization.restrict w L) p τ c

variable {p Ω w}

theorem existsBoundedDualDerivations_of_existsOrthoPBasisOfThick (hO : ExistsOrthoPBasisOfThick p Ω w) (hT : ExistsTaylorMapOfOrthoPBasis.{u} p) : ExistsAlmostIterativeModelWithGroundMargin p Ω w := by
  intro κ L hκ hV hTh θ0 Λ Λ' A hOv S hS0
  haveI : CharP L p := (RingHom.charP_iff_charP (algebraMap L Ω) p).2 inferInstance
  obtain ⟨N, hON⟩ := hO κ L hκ hV hTh
  obtain ⟨hEss, hk, -⟩ := hV
  have hdecS : ∃ (m : ℕ) (σ : Fin m → κ), ∀ c : κ, ∃ a : Fin m → κ, c = ∑ i, σ i * a i ^ p :=
    exists_pBasis_decomposition_of_frobenius_finite p hκ
  exact exists_hasBoundedDualDerivations_of_isStableConvergentModel p (Desingularization.restrict w L) hk hEss hdecS N hON hT θ0 Λ Λ' A hOv S hS0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DifferentialDefect

section
variable (p : ℕ) [Fact p.Prime]

theorem isPBasis_of_isOrthoPBasis {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {n : ℕ} {τ : Fin n → K}
    {c : ℝ≥0} (hO : IsOrthoPBasis v p τ c) : PBasisAndFrobeniusFiniteness.IsPBasis p τ := by
  intro f
  obtain ⟨a, ha, -⟩ := hO.2 f
  refine ⟨a, ha, fun b hb => ?_⟩
  have hs : ∑ I, evalMonomial τ I * (fun I => b I - a I) I ^ p = 0 := by
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    have hb' : f = ∑ I, evalMonomial τ I * b I ^ p := hb
    rw [← hb', ← ha, sub_self]
  have := hO.1 _ hs
  funext I
  exact sub_eq_zero.1 (congrFun this I)

theorem existsTaylorMapOfOrthoPBasis : ExistsTaylorMapOfOrthoPBasis.{u} p := by
  intro K _ _ v n τ c hc hO
  obtain ⟨T0, ⟨hT1, hT0⟩, -⟩ := PBasisAndFrobeniusFiniteness.PBasisProperties.existsUniqueTaylorMap p K τ (isPBasis_of_isOrthoPBasis p hO)
  have hT1' : ∀ i, T0 (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i := fun i => by
    rw [hT1 i]; rfl
  refine ⟨T0, hT0, hT1', fun g I => ?_⟩
  exact OrthogonalPBasisTaylor.valuation_coeff_taylorMap_mul_prod_le v τ (toPrimeAlgHomMvPowerSeries p T0) hT0 hT1' c hc hO g I

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem existsOrthoPBasisOfThick_of_existsOrthogonalPBasis (hO : ExistsOrthogonalPBasis.{u} p) : ExistsOrthoPBasisOfThick p Ω w := by
  intro κ L hκ hV hTh
  haveI : CharP L p := (RingHom.charP_iff_charP (algebraMap L Ω) p).2 inferInstance
  obtain ⟨hEss, -, -⟩ := hV
  haveI := hEss
  obtain ⟨⟨e, he⟩, -⟩ := PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hκ
  have htr : Algebra.trdeg κ L < Cardinal.aleph0 := trdeg_lt_aleph0 κ L
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 htr
  have hL : PBasisAndFrobeniusFiniteness.HasPDegree p L (e + d) := PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ L e d he hd
  have hLf : PBasisAndFrobeniusFiniteness.IsFrobeniusFinite p L := PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p L (e + d) hL
  refine ⟨e + d, fun c hc => ?_⟩
  obtain ⟨n, τ, hτ, horth⟩ := hO L (Desingularization.restrict w L) hTh ⟨e + d, hL⟩ c hc
  have hn : n = e + d := (PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p L hLf).2 n (e + d) ⟨τ, hτ⟩ hL
  subst hn
  refine ⟨τ, fun a ha => ?_, horth⟩
  have hu := (hτ 0).unique (y₁ := a) (y₂ := fun _ => 0) (by rw [← ha]; rfl)
    (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
  exact hu

theorem existsBoundedDualDerivations_of_existsOrthogonalPBasis (hO : ExistsOrthogonalPBasis.{u} p) : ExistsAlmostIterativeModelWithGroundMargin p Ω w :=
  existsBoundedDualDerivations_of_existsOrthoPBasisOfThick (existsOrthoPBasisOfThick_of_existsOrthogonalPBasis hO) (existsTaylorMapOfOrthoPBasis p)

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
