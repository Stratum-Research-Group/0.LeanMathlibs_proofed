import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusPolydiscBounds
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

lemma toFun_zero (η : SeminormPoint vk K) : η.v 0 = 0 :=
  (η.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

lemma isBoundedOnPolydisc_zero (η : SeminormPoint vk K) {ρ : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc η ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by simp, fun d => by simp [toFun_zero, ht]⟩

lemma isBoundedOnPolydisc_C (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (c : K) (hc : c ∈ η.R) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (C c) (η.v c) :=
  (hWeightedBoundProperties.const (fun _ => zero_le_one)).1 c hc

lemma isBoundedOnPolydisc_one (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) : IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (1 : MvPowerSeries σ K) 1 := by
  have := isBoundedOnPolydisc_C (σ := σ) hWeightedBoundProperties η 1 (Subalgebra.one_mem _)
  rwa [map_one, η.one] at this

lemma isBoundedOnPolydisc_X (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (i : σ) : IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (X i : MvPowerSeries σ K) 1 :=
  (hWeightedBoundProperties.const (fun _ => zero_le_one)).2 i

lemma isBoundedOnPolydisc_sum (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i ∈ s, IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F i) t) : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (∑ i ∈ s, F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_zero η ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hWeightedBoundProperties.add (fun _ => zero_le_one) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

lemma isBoundedOnPolydisc_prod (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F i) 1) : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (∏ i ∈ s, F i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_one (σ := σ) hWeightedBoundProperties η
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have := hWeightedBoundProperties.mul (fun _ => zero_le_one) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [one_mul] at this

lemma isBoundedOnPolydisc_pow (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (F : MvPowerSeries σ K) (hF : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) F 1) (n : ℕ) :
    IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F ^ n) 1 := by
  have := isBoundedOnPolydisc_prod hWeightedBoundProperties η (Finset.range n) (fun _ => F) (fun _ _ => hF)
  simpa using this

lemma isBoundedOnPolydisc_one_add_X (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (i : σ) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (1 + X i : MvPowerSeries σ K) 1 :=
  (hWeightedBoundProperties.add (fun _ => zero_le_one) (isBoundedOnPolydisc_one hWeightedBoundProperties η) (isBoundedOnPolydisc_X hWeightedBoundProperties η i)).1

lemma isBoundedOnPolydisc_X_sub_one (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (i : σ) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (X i - 1 : MvPowerSeries σ K) 1 :=
  (hWeightedBoundProperties.add (fun _ => zero_le_one) (isBoundedOnPolydisc_X hWeightedBoundProperties η i) (isBoundedOnPolydisc_one hWeightedBoundProperties η)).2

lemma toFun_coeff_le_of_isBoundedOnPolydisc (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) F t)
    (d : σ →₀ ℕ) : η.v (coeff d F) ≤ t := by
  have := h.2 d
  rwa [hWeightedBoundProperties.rp_const, one_pow, mul_one] at this

end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

lemma aeval_X_sub_one_aeval_one_add_X {σ : Type} (m : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial σ K))
      (MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial σ K)) m) = m := by
  have : (MvPolynomial.aeval (R := K) (fun i : σ => (MvPolynomial.X i - 1 : MvPolynomial σ K))).comp
      (MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial σ K))) = AlgHom.id K _ := by
    ext i; simp
  exact AlgHom.congr_fun this m

lemma coeff_aeval_X_sub_one_le (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hη : η.R = ⊤) {σ : Type} [Fintype σ] (p : MvPolynomial σ K) {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ d, η.v (p.coeff d) ≤ t) (e : σ →₀ ℕ) :
    η.v ((MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial σ K)) p).coeff e) ≤ t := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← MvPolynomial.coeff_coe]
  apply toFun_coeff_le_of_isBoundedOnPolydisc hWeightedBoundProperties η _ e
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, map_one, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  apply isBoundedOnPolydisc_sum hWeightedBoundProperties η _ _ ht
  intro d _
  have h1 := isBoundedOnPolydisc_C (σ := σ) hWeightedBoundProperties η (p.coeff d) (by rw [hη]; trivial)
  have h1' := hWeightedBoundProperties.mono h1 (fun _ => ⟨zero_le_one, le_rfl⟩) (hp d)
  have h2 := isBoundedOnPolydisc_prod hWeightedBoundProperties η Finset.univ (fun i => (X i - 1 : MvPowerSeries σ K) ^ d i)
    (fun i _ => isBoundedOnPolydisc_pow hWeightedBoundProperties η _ (isBoundedOnPolydisc_X_sub_one hWeightedBoundProperties η i) _)
  have := hWeightedBoundProperties.mul (fun _ => zero_le_one) h1' h2
  rwa [mul_one] at this

lemma mul_prod_one_add_X_pow_eq_of_mul_prod_eq {n : ℕ} (τg : MvPowerSeries (Fin n) K) (c : K) (a b : Fin n → ℕ) (M : ℕ) (hle : ∀ i, a i ≤ M)
    (H : τg * ∏ i, (1 + X i) ^ (a i) = C c * ∏ i, (1 + X i) ^ (b i)) :
    τg * ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ M = C c * ∏ i, (1 + X i) ^ (b i + M - a i) := by
  have e1 : ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ M =
      (∏ i, (1 + X i) ^ (a i)) * ∏ i, (1 + X i) ^ (M - a i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_cancel' (hle i)]
  have e2 : ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ (b i + M - a i) =
      (∏ i, (1 + X i) ^ (b i)) * ∏ i, (1 + X i) ^ (M - a i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_assoc (hle i)]
  rw [e1, e2, ← mul_assoc, H, mul_assoc]

end

open MvPowerSeries in
theorem toFun_le_toFun_sum_of_mem_component {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hWeightedBoundProperties : WeightedBoundProperties vk) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading vk K j) (tor : LocalPresentation vk K) (hT : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor) (η : SeminormPoint vk K) (hη : η.R = ⊤)
    (hfix : IsInvariantUnderUnitPolydisc η tor.τ) (s : Finset (Fin j → ℤ)) (g : (Fin j → ℤ) → K) (hg : ∀ l ∈ s, g l ∈ G.pc l) :
    ∀ l ∈ s, η.v (g l) ≤ η.v (∑ l ∈ s, g l) := by
  classical
  intro l0 hl0
  obtain ⟨-, -, h, hT⟩ := hT
  set f := ∑ l ∈ s, g l with hf
  set M : ℕ := ∑ l ∈ s, ∑ i, (-l i).toNat with hMdef
  have hM : ∀ l ∈ s, ∀ i, (-l i).toNat ≤ M := fun l hl i =>
    le_trans (Finset.single_le_sum (f := fun i => (-l i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun l : Fin j → ℤ => ∑ i, (-l i).toNat) (fun _ _ => Nat.zero_le _) hl)
  let e : (Fin j → ℤ) → Fin tor.N → ℕ := fun l i => (l (Fin.cast h i) + M).toNat
  let E : (Fin j → ℤ) → (Fin tor.N →₀ ℕ) := fun l => Finsupp.equivFunOnFinite.symm (e l)
  let m : MvPolynomial (Fin tor.N) K := ∑ l ∈ s, MvPolynomial.monomial (E l) (g l)
  let P : MvPolynomial (Fin tor.N) K := MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial (Fin tor.N) K)) m
  have key1 : (P : MvPowerSeries (Fin tor.N) K) = tor.τ f * ∏ i, (1 + X i) ^ M := by
    rw [hf, map_sum, Finset.sum_mul]
    simp only [P, m, map_sum, MvPolynomial.aeval_monomial]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
    rw [mul_prod_one_add_X_pow_eq_of_mul_prod_eq (tor.τ (g l)) (g l) (fun i => (-l (Fin.cast h i)).toNat) (fun i => (l (Fin.cast h i)).toNat) M
      (fun i => hM l hl _) (hT l (g l) (hg l hl))]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    have := hM l hl (Fin.cast h i)
    simp only [E, e, Finsupp.coe_equivFunOnFinite_symm]
    omega
  have key2 : ∀ d, η.v (P.coeff d) ≤ η.v f := by
    intro d
    have h1 : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (tor.τ f) (η.v f) := hfix f (by rw [hη]; trivial)
    have h2 := isBoundedOnPolydisc_prod hWeightedBoundProperties η Finset.univ (fun i => (1 + X i : MvPowerSeries (Fin tor.N) K) ^ M)
      (fun i _ => isBoundedOnPolydisc_pow hWeightedBoundProperties η _ (isBoundedOnPolydisc_one_add_X hWeightedBoundProperties η i) _)
    have h3 := hWeightedBoundProperties.mul (fun _ => zero_le_one) h1 h2
    rw [mul_one, ← key1] at h3
    have := toFun_coeff_le_of_isBoundedOnPolydisc hWeightedBoundProperties η h3 d
    rwa [MvPolynomial.coeff_coe] at this
  have key4 : m.coeff (E l0) = g l0 := by
    simp only [m, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single l0]
    · simp
    · intro l hl hne
      rw [if_neg]
      intro hE
      apply hne
      funext x
      have := congrArg (fun F => F (Fin.cast h.symm x)) hE
      simp only [E, e, Finsupp.coe_equivFunOnFinite_symm] at this
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      have a1 := hM l hl x
      have a2 := hM l0 hl0 x
      omega
    · intro h'
      exact absurd hl0 h'
  have := coeff_aeval_X_sub_one_le hWeightedBoundProperties η hη P (η.nonneg f) key2 (E l0)
  rwa [aeval_X_sub_one_aeval_one_add_X, key4] at this

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TorusPolydiscBounds
