import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.LocalInvariant.AdmissibleLead

noncomputable section

namespace LargeCharacteristic

open IsLocalRing Polynomial

namespace LocalInvariant

section Arc

variable {n : ℕ} {κ K : Type*} [Field κ] [Field K]

theorem admissibleTangent_hasSubst (c : Fin n → K) :
    MvPowerSeries.HasSubst
      (fun j => MvPowerSeries.C (c j) * MvPowerSeries.X () : Fin n → MvPowerSeries Unit K) :=
  ⟨fun j => by simp, fun _ => Set.toFinite _⟩

def admissibleTangentArc (ι : κ →+* K) (c : Fin n → K) :
    MvPowerSeries (Fin n) κ →+* MvPowerSeries Unit K :=
  (MvPowerSeries.substAlgHom (R := K) (admissibleTangent_hasSubst c)).toRingHom.comp
    (MvPowerSeries.map ι)

theorem admissibleTangentArc_C (ι : κ →+* K) (c : Fin n → K) (k : κ) :
    admissibleTangentArc ι c (MvPowerSeries.C k) = MvPowerSeries.C (ι k) := by
  simp [admissibleTangentArc]

theorem admissibleTangentArc_X (ι : κ →+* K) (c : Fin n → K) (j : Fin n) :
    admissibleTangentArc ι c (MvPowerSeries.X j) =
      MvPowerSeries.C (c j) * MvPowerSeries.X () := by
  simp [admissibleTangentArc, MvPowerSeries.subst_X (admissibleTangent_hasSubst c)]

theorem admissibleTangentArc_monomial (ι : κ →+* K) (c : Fin n → K) (d : Fin n →₀ ℕ) (r : κ) :
    admissibleTangentArc ι c (MvPowerSeries.monomial d r) =
      MvPowerSeries.C (ι r * d.prod fun j e => c j ^ e) * MvPowerSeries.X () ^ (∑ j, d j) := by
  classical
  have hm : (MvPowerSeries.monomial d r : MvPowerSeries (Fin n) κ) =
      MvPowerSeries.C r * ∏ j, MvPowerSeries.X j ^ d j := by
    rw [centreIdeal_prod_X_pow, ← MvPowerSeries.monomial_zero_eq_C_apply,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  rw [hm, map_mul, admissibleTangentArc_C, map_prod]
  simp_rw [map_pow, admissibleTangentArc_X, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.prod_fintype _ _ (fun j => pow_zero _), map_mul, map_prod]
  simp_rw [map_pow]
  ring

def admissibleTangentOrder (K : Type*) [Field K] : Centre Unit K :=
  Centre.standard (fun _ => (1 : ℝ)) fun _ => zero_le_one

theorem admissibleTangentOrder_mem_iff (a : ℝ) (h : MvPowerSeries Unit K) :
    h ∈ (admissibleTangentOrder K).ideal a ↔
      ∀ d : Unit →₀ ℕ, MvPowerSeries.coeff d h ≠ 0 → a ≤ (d () : ℝ) := by
  rw [(admissibleTangentOrder K).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)]
  simp [exponentWeight, admissibleTangentOrder, Centre.standard]

theorem admissibleTangentOrder_X_pow_mul (k : ℕ) (h : MvPowerSeries Unit K) :
    MvPowerSeries.X () ^ k * h ∈ (admissibleTangentOrder K).ideal k := by
  refine Ideal.mul_mem_right _ _ ?_
  have h1 := (admissibleTangentOrder K).familyMonomial_mem_ideal (a := k)
    (b := Finsupp.single () k) (by simp [exponentWeight, admissibleTangentOrder, Centre.standard])
  simpa [familyMonomial, admissibleTangentOrder, Centre.standard] using h1

theorem admissibleTangentOrder_C_mul_X_notMem {k : K} (hk : k ≠ 0) {a : ℝ} (ha : 1 < a) :
    MvPowerSeries.C k * MvPowerSeries.X () ∉ (admissibleTangentOrder K).ideal a := by
  rw [admissibleTangentOrder_mem_iff]
  intro h
  have h1 := h (Finsupp.single () 1) (by
    rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
      zero_add, mul_one, MvPowerSeries.coeff_monomial_same]
    exact hk)
  simp at h1
  linarith

theorem admissibleTangentArc_mem_of_mem_span (ι : κ →+* K) (c : Fin n → K) {U : Set (Fin n →₀ ℕ)}
    {k : ℕ} (hU : ∀ d ∈ U, k ≤ ∑ j, d j) {h : MvPowerSeries (Fin n) κ}
    (hh : h ∈ Ideal.span ((fun d => (MvPowerSeries.monomial d (1 : κ) : MvPowerSeries (Fin n) κ)) '' U)) :
    admissibleTangentArc ι c h ∈ (admissibleTangentOrder K).ideal k := by
  have hle : Ideal.span ((fun d => (MvPowerSeries.monomial d (1 : κ) : MvPowerSeries (Fin n) κ)) '' U) ≤
      ((admissibleTangentOrder K).ideal k).comap (admissibleTangentArc ι c) := by
    rw [Ideal.span_le]
    rintro _ ⟨d, hd, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rw [admissibleTangentArc_monomial, mul_comm]
    have h1 := admissibleTangentOrder_X_pow_mul (K := K) (∑ j, d j)
      (MvPowerSeries.C (ι 1 * d.prod fun j e => c j ^ e))
    exact (admissibleTangentOrder K).ideal_antitone (by exact_mod_cast hU d hd) h1
  exact hle hh

end Arc

section Lead

variable {n : ℕ} {κ K : Type*} [Field κ] [Field K]

theorem admissibleTangentArc_sub_lead (ι : κ →+* K) (c : Fin n → K) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (l : ℕ) {h : MvPowerSeries (Fin n) κ}
    (hh : h ∈ (Centre.standard (k := κ) w hw0).ideal l) :
    admissibleTangentArc ι c h -
        MvPowerSeries.C (admissibleLeadEval ι c w l h) * MvPowerSeries.X () ^ l ∈
      (admissibleTangentOrder K).ideal ((l + 1 : ℕ) : ℝ) := by
  classical
  have hlead : admissibleTangentArc ι c (admissibleLeadSum w l h) =
      MvPowerSeries.C (admissibleLeadEval ι c w l h) * MvPowerSeries.X () ^ l := by
    rw [admissibleLeadSum, map_sum, admissibleLeadEval, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [admissibleTangentArc_monomial, ((admissibleLead_mem_exponents_iff w l d).1 hd).2]
  have hrest := admissibleTangentArc_mem_of_mem_span ι c (k := l + 1)
    (fun d hd => admissibleLead_rest_degree w hw1 l d hd)
    (admissibleLead_sub_mem_span w hw0 l hh)
  rw [map_sub, hlead] at hrest
  exact hrest

theorem admissibleTangentArc_mem (ι : κ →+* K) (c : Fin n → K) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) (l : ℕ) {h : MvPowerSeries (Fin n) κ}
    (hh : h ∈ (Centre.standard (k := κ) w hw0).ideal l) :
    admissibleTangentArc ι c h ∈ (admissibleTangentOrder K).ideal l := by
  have h1 := admissibleTangentArc_sub_lead ι c w hw0 hw1 l hh
  have h2 : MvPowerSeries.C (admissibleLeadEval ι c w l h) * MvPowerSeries.X () ^ l ∈
      (admissibleTangentOrder K).ideal l := by
    rw [mul_comm]; exact admissibleTangentOrder_X_pow_mul l _
  have h3 := (admissibleTangentOrder K).ideal_antitone (by push_cast; linarith) h1
  have := Ideal.add_mem _ h3 h2
  rwa [sub_add_cancel] at this

theorem admissibleTangentArc_eval_mem (ι : κ →+* K) (c : Fin n → K) (w : Fin n → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) {P : (MvPowerSeries (Fin n) κ)[X]} (hPm : P.Monic)
    (hP : ∀ l ≤ P.natDegree, P.coeff (P.natDegree - l) ∈ (Centre.standard (k := κ) w hw0).ideal l)
    (β : K)
    (hβ : ∑ l ∈ Finset.range (P.natDegree + 1),
      admissibleLeadEval ι c w l (P.coeff (P.natDegree - l)) * β ^ (P.natDegree - l) = 0) :
    (P.map (admissibleTangentArc ι c)).eval (MvPowerSeries.C β * MvPowerSeries.X ()) ∈
      (admissibleTangentOrder K).ideal ((P.natDegree + 1 : ℕ) : ℝ) := by
  classical
  set ρ := P.natDegree with hρ
  rw [eval_eq_sum_range, hPm.natDegree_map, ← hρ]
  simp only [coeff_map]
  rw [← Finset.sum_range_reflect]
  have hzero : (∑ l ∈ Finset.range (ρ + 1),
      MvPowerSeries.C (admissibleLeadEval ι c w l (P.coeff (ρ - l)) * β ^ (ρ - l)) *
        MvPowerSeries.X () ^ ρ : MvPowerSeries Unit K) = 0 := by
    rw [← Finset.sum_mul, ← map_sum, hβ, map_zero, zero_mul]
  rw [← sub_zero (∑ j ∈ Finset.range (ρ + 1), _), ← hzero, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun l hl => ?_
  have hlρ : l ≤ ρ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  have hsub : ρ + 1 - 1 - l = ρ - l := by omega
  rw [hsub]
  have e : admissibleTangentArc ι c (P.coeff (ρ - l)) *
        (MvPowerSeries.C β * MvPowerSeries.X ()) ^ (ρ - l) -
      MvPowerSeries.C (admissibleLeadEval ι c w l (P.coeff (ρ - l)) * β ^ (ρ - l)) *
        MvPowerSeries.X () ^ ρ =
      (admissibleTangentArc ι c (P.coeff (ρ - l)) -
        MvPowerSeries.C (admissibleLeadEval ι c w l (P.coeff (ρ - l))) * MvPowerSeries.X () ^ l) *
      (MvPowerSeries.X () ^ (ρ - l) * MvPowerSeries.C (β ^ (ρ - l))) := by
    have hpow : (MvPowerSeries.X () : MvPowerSeries Unit K) ^ ρ =
        MvPowerSeries.X () ^ l * MvPowerSeries.X () ^ (ρ - l) := by
      rw [← pow_add, Nat.add_sub_cancel' hlρ]
    rw [hpow, mul_pow, map_mul, map_pow]
    ring
  rw [e]
  have h1 := admissibleTangentArc_sub_lead ι c w hw0 hw1 l (hP l hlρ)
  have h2 := admissibleTangentOrder_X_pow_mul (K := K) (ρ - l) (MvPowerSeries.C (β ^ (ρ - l)))
  have h3 := (admissibleTangentOrder K).ideal_mul_le _ _ (Ideal.mul_mem_mul h1 h2)
  refine (admissibleTangentOrder K).ideal_antitone (le_of_eq ?_) h3
  push_cast [Nat.cast_sub hlρ]
  ring

end Lead

section Main

private theorem admissibleTangent_lt_add {a b : ℝ} {x y : WithTop ℝ} (hx : ((a : ℝ) : WithTop ℝ) < x)
    (hy : ((b : ℝ) : WithTop ℝ) ≤ y) : ((a + b : ℝ) : WithTop ℝ) < x + y := by
  induction x using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    induction y using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      rw [WithTop.coe_lt_coe] at hx
      rw [WithTop.coe_le_coe] at hy
      linarith

private theorem admissibleTangent_le_add {a b : ℝ} {x y : WithTop ℝ} (hx : ((a : ℝ) : WithTop ℝ) ≤ x)
    (hy : ((b : ℝ) : WithTop ℝ) ≤ y) : ((a + b : ℝ) : WithTop ℝ) ≤ x + y := by
  rw [WithTop.coe_add]; exact add_le_add hx hy

private theorem admissibleTangent_valuation_prod {Ω : Type*} [Field Ω] (v : RealValuation Ω)
    {ι : Type*} (S : Finset ι) (y : ι → Ω) (m : ι → ℕ)
    (hy : ∀ s ∈ S, v (y s) = ((1 : ℝ) : WithTop ℝ)) :
    v (∏ s ∈ S, y s ^ m s) = (((∑ s ∈ S, m s : ℕ) : ℝ) : WithTop ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, v.map_mul, v.map_pow, hy a (Finset.mem_insert_self a S),
      ih fun s hs => hy s (Finset.mem_insert_of_mem hs), Finset.sum_insert ha]
    rw [← WithTop.coe_nsmul, ← WithTop.coe_add]
    congr 1
    push_cast
    simp [nsmul_eq_mul]

variable {D : Type*} [CommRing D] [IsLocalRing D]

private def admissibleTangentGe {Ω : Type*} [Field Ω] (v : RealValuation Ω) (τ : D →+* Ω)
    (hnn : ∀ d, 0 ≤ v (τ d)) (a : ℝ) : Ideal D where
  carrier := {z | ((a : ℝ) : WithTop ℝ) ≤ v (τ z)}
  add_mem' := fun hx hy => by
    rw [Set.mem_ofPred_eq, map_add]
    exact le_trans (le_min hx hy) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun r z hz => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, v.map_mul]
    calc ((a : ℝ) : WithTop ℝ) = 0 + ((a : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (hnn r) hz

private def admissibleTangentGt {Ω : Type*} [Field Ω] (v : RealValuation Ω) (τ : D →+* Ω)
    (hnn : ∀ d, 0 ≤ v (τ d)) (a : ℝ) : Ideal D where
  carrier := {z | ((a : ℝ) : WithTop ℝ) < v (τ z)}
  add_mem' := fun hx hy => by
    rw [Set.mem_ofPred_eq, map_add]
    exact lt_of_lt_of_le (lt_min hx hy) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun r z hz => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, v.map_mul]
    calc ((a : ℝ) : WithTop ℝ) = ((0 + a : ℝ) : WithTop ℝ) := by rw [zero_add]
      _ < _ := by
        rw [add_comm (v (τ r))]
        have := admissibleTangent_lt_add (b := 0) hz (by simpa using hnn r)
        simpa [add_comm] using this

private theorem admissibleTangentGe_mem {Ω : Type*} [Field Ω] (v : RealValuation Ω) (τ : D →+* Ω)
    (hnn : ∀ d, 0 ≤ v (τ d)) (a : ℝ) (z : D) :
    z ∈ admissibleTangentGe v τ hnn a ↔ ((a : ℝ) : WithTop ℝ) ≤ v (τ z) :=
  Iff.rfl

private theorem admissibleTangentGt_mem {Ω : Type*} [Field Ω] (v : RealValuation Ω) (τ : D →+* Ω)
    (hnn : ∀ d, 0 ≤ v (τ d)) (a : ℝ) (z : D) :
    z ∈ admissibleTangentGt v τ hnn a ↔ ((a : ℝ) : WithTop ℝ) < v (τ z) :=
  Iff.rfl

private theorem admissibleTangentGe_mul_le {Ω : Type*} [Field Ω] (v : RealValuation Ω)
    (τ : D →+* Ω) (hnn : ∀ d, 0 ≤ v (τ d)) (a b : ℝ) :
    admissibleTangentGe v τ hnn a * admissibleTangentGe v τ hnn b ≤
      admissibleTangentGe v τ hnn (a + b) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [admissibleTangentGe_mem, map_mul, v.map_mul]
  exact admissibleTangent_le_add hx hy

private theorem admissibleTangentGt_mul_le {Ω : Type*} [Field Ω] (v : RealValuation Ω)
    (τ : D →+* Ω) (hnn : ∀ d, 0 ≤ v (τ d)) (a b : ℝ) :
    admissibleTangentGt v τ hnn a * admissibleTangentGe v τ hnn b ≤
      admissibleTangentGt v τ hnn (a + b) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [admissibleTangentGt_mem, map_mul, v.map_mul]
  exact admissibleTangent_lt_add hx hy

private theorem admissibleTangentGe_pow {Ω : Type*} [Field Ω] (v : RealValuation Ω)
    (τ : D →+* Ω) (hnn : ∀ d, 0 ≤ v (τ d)) (I : Ideal D) (hI : I ≤ admissibleTangentGe v τ hnn 1)
    (k : ℕ) : I ^ k ≤ admissibleTangentGe v τ hnn k := by
  induction k with
  | zero =>
    intro z _
    rw [admissibleTangentGe_mem]
    simpa using hnn z
  | succ k ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono ih hI) ?_
    have := admissibleTangentGe_mul_le v τ hnn k 1
    simpa using this

end Main

section Tangent

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleTangent_w_le_one (F : WeightedProjection D) (j : Fin F.n) : F.w j ≤ 1 :=
  F.admissible.1 j

theorem admissibleTangent_x_mem (F : WeightedProjection D) (i : Fin F.m) :
    F.x i ∈ rootIdeal F.isProjection F.centre 1 := by
  have h := ((rootIdeal_admissible_iff F.isProjection F.isCharacteristicSystem 0 F.centre).1
    F.admissible).2 i
  simpa using h

theorem admissibleTangent_sum_mem (F : WeightedProjection D) (g : Fin F.m → ResidueField D) :
    ∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i ∈ rootIdeal F.isProjection F.centre 1 :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (admissibleTangent_x_mem F i)

theorem admissibleTangent_sum_single (F : WeightedProjection D) (i : Fin F.m) :
    ∑ j, F.φ (MvPowerSeries.C ((Pi.single i (1 : ResidueField D) : Fin F.m → ResidueField D) j)) * F.x j = F.x i := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem admissibleTangent_eq_zero (hD : IsClassDD D) (F : WeightedProjection D)
    {K : Type*} [Field K] (ι : ResidueField D →+* K) (b : Fin F.m → K) (c : Fin F.n → K)
    (hlead : ∀ (g : Fin F.m → ResidueField D) (P : (MvPowerSeries (Fin F.n) (ResidueField D))[X]),
      P.Monic → P.map (algebraMap _ (FractionRing _)) =
        projectionCharpoly D F.φ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) →
      ∑ l ∈ Finset.range (P.natDegree + 1),
        admissibleLeadEval ι c F.w l (P.coeff (P.natDegree - l)) *
          (∑ i, ι (g i) * b i) ^ (P.natDegree - l) = 0)
    {τ : Type*} [Fintype τ] (h : τ → D) {N : ℕ}
    (hred : maximalIdeal D ^ (N + 1) ≤ Ideal.span (Set.range h) * maximalIdeal D ^ N)
    (α : τ → Fin F.m → ResidueField D) (β : τ → Fin F.n → ResidueField D)
    (hlin : ∀ k, h k - (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
      ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j)) ∈ maximalIdeal D ^ 2)
    (hval : ∀ k, ∑ i, ι (α k i) * b i + ∑ j, ι (β k j) * c j = 0) :
    b = 0 ∧ c = 0 := by
  classical
  haveI := hD.infinite_residueField
  letI := F.φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin F.n) (ResidueField D)) D := F.isProjection.finite
  haveI : IsIntegrallyClosed (MvPowerSeries (Fin F.n) (ResidueField D)) :=
    mvPowerSeries_isIntegrallyClosed _
  have hw0 := F.w_nonneg
  have hw1 := admissibleTangent_w_le_one F
  obtain ⟨w', hw'⟩ : ∃ w', w' = rootIdealValuation (admissibleTangentOrder K) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = admissibleTangentArc ι c := ⟨_, rfl⟩
  obtain ⟨ι', hι'⟩ : ∃ ι', ι' = algebraMap (MvPowerSeries Unit K) (rootIdealField Unit K) :=
    ⟨_, rfl⟩
  obtain ⟨sK, hsK⟩ : ∃ sK, sK = ι' (MvPowerSeries.X ()) := ⟨_, rfl⟩
  obtain ⟨κK, hκK⟩ : ∃ κK : K →+* rootIdealField Unit K, κK = ι'.comp MvPowerSeries.C := ⟨_, rfl⟩

  have hv : ∀ (z : MvPowerSeries Unit K) (a : ℝ),
      (((a : ℝ) : WithTop ℝ) ≤ w' (ι' z) ↔ z ∈ (admissibleTangentOrder K).ideal a) := by
    intro z a; rw [hw', hι']; exact rootIdealValuation_algebraMap _ z a
  have hvnn : ∀ z : MvPowerSeries Unit K, 0 ≤ w' (ι' z) := by
    intro z; rw [hw', hι']; exact rootIdealValuation_algebraMap_nonneg _ z
  have h01 : (0 : WithTop ℝ) ≤ ((1 : ℝ) : WithTop ℝ) := by exact_mod_cast zero_le_one
  have hκs : ∀ k : K, κK k * sK = ι' (MvPowerSeries.C k * MvPowerSeries.X ()) := by
    intro k; rw [hκK, hsK, map_mul]; rfl
  have hκs1 : ∀ k : K, ((1 : ℝ) : WithTop ℝ) ≤ w' (κK k * sK) := by
    intro k
    rw [hκs, hv]
    have := admissibleTangentOrder_X_pow_mul (K := K) 1 (MvPowerSeries.C k)
    rw [pow_one, mul_comm] at this
    exact_mod_cast this
  have hκsle : ∀ k : K, k ≠ 0 → w' (κK k * sK) ≤ ((1 : ℝ) : WithTop ℝ) := by
    intro k hk
    by_contra hlt
    rw [not_le] at hlt
    have key : ∃ a : ℝ, 1 < a ∧ ((a : ℝ) : WithTop ℝ) ≤ w' (κK k * sK) := by
      induction hx : w' (κK k * sK) using WithTop.recTopCoe with
      | top => exact ⟨2, by norm_num, le_top⟩
      | coe x =>
        rw [hx, WithTop.coe_lt_coe] at hlt
        exact ⟨x, hlt, le_rfl⟩
    obtain ⟨a, ha, hle⟩ := key
    rw [hκs, hv] at hle
    exact admissibleTangentOrder_C_mul_X_notMem hk ha hle
  obtain ⟨S, m, τ', hS, hm, hsum, hτ, hspec⟩ :=
    genericCharpoly_specialize (R := MvPowerSeries (Fin F.n) (ResidueField D)) (E := D) (ι'.comp γ)
  have hτv : ∀ σ v, τ' σ (F.φ v) = ι' (γ v) := fun σ v => DFunLike.congr_fun (hτ σ) v
  have hτC : ∀ σ (k : ResidueField D), τ' σ (F.φ (MvPowerSeries.C k)) = κK (ι k) := by
    intro σ k; rw [hτv, hγ, admissibleTangentArc_C, hκK]; rfl
  have hτX : ∀ σ j, τ' σ (F.φ (MvPowerSeries.X j)) = κK (c j) * sK := by
    intro σ j; rw [hτv, hγ, admissibleTangentArc_X, hκs]
  have hfin : Module.Finite (MvPowerSeries (Fin F.n) (ResidueField D)) D := F.isProjection.finite

  have hchar : ∀ g : Fin F.m → ResidueField D, ∃ P : (MvPowerSeries (Fin F.n) (ResidueField D))[X],
      P.Monic ∧ P.map (algebraMap _ (FractionRing _)) =
        projectionCharpoly D F.φ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) ∧
      P.map (algebraMap _ (FractionRing _)) = genericCharpoly (MvPowerSeries (Fin F.n) (ResidueField D))
        D (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) ∧
      P.natDegree = genericRank (MvPowerSeries (Fin F.n) (ResidueField D)) D ∧
      ∀ l ≤ P.natDegree, P.coeff (P.natDegree - l) ∈ F.centre.ideal l := by
    intro g
    obtain ⟨P, hPm, hP⟩ :=
      rootIdeal_exists_charpoly F.isProjection (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i)
    have hP' : P.map (algebraMap (MvPowerSeries (Fin F.n) (ResidueField D))
        (FractionRing (MvPowerSeries (Fin F.n) (ResidueField D)))) =
        genericCharpoly (MvPowerSeries (Fin F.n) (ResidueField D)) D
        (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) := by
      rw [hP]; unfold projectionCharpoly; rw [dif_pos hfin]
    refine ⟨P, hPm, hP, hP', ?_, ?_⟩
    · rw [← natDegree_map_eq_of_injective (IsFractionRing.injective
        (MvPowerSeries (Fin F.n) (ResidueField D))
        (FractionRing (MvPowerSeries (Fin F.n) (ResidueField D)))) P, hP',
        genericCharpoly_natDegree]
    · have h1 := (rootIdeal_mem_iff_coeff F.isProjection F.centre hPm hP 1).1
        (admissibleTangent_sum_mem F g)
      intro l hl; simpa using h1 l hl

  have hroot : ∀ (g : Fin F.m → ResidueField D) σ, ((1 : ℝ) : WithTop ℝ) ≤
      w' (τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i)) := by
    intro g σ
    obtain ⟨P, hPm, -, hP', -, hcoef⟩ := hchar g
    have hfac := (hspec _ P hP').2
    have hN := weakNewton_roots_ge_iff (L := rootIdealField Unit K) (E := rootIdealField Unit K)
      w' w' (fun x => by rw [Algebra.algebraMap_self]; rfl) (hPm.map (ι'.comp γ))
      (IsAlgClosed.splits _) 1
    rw [Algebra.algebraMap_self, Polynomial.map_id] at hN
    have hrhs : ∀ l ≤ (P.map (ι'.comp γ)).natDegree, (((l : ℝ) * 1 : ℝ) : WithTop ℝ) ≤
        w' ((P.map (ι'.comp γ)).coeff ((P.map (ι'.comp γ)).natDegree - l)) := by
      intro l hl
      rw [hPm.natDegree_map] at hl ⊢
      rw [coeff_map, RingHom.comp_apply, mul_one, hv, hγ]
      exact admissibleTangentArc_mem ι c F.w hw0 hw1 l (hcoef l hl)
    refine hN.2 hrhs _ ?_
    rw [mem_roots (hPm.map _).ne_zero, IsRoot, hfac, eval_prod]
    refine Finset.prod_eq_zero (hS σ) ?_
    rw [eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow]
    have := hm σ (hS σ); omega

  have hprod : ∀ g : Fin F.m → ResidueField D, ∃ σ, ((1 : ℝ) : WithTop ℝ) <
      w' (τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) - κK (∑ i, ι (g i) * b i) * sK) := by
    intro g
    obtain ⟨P, hPm, hP, hP', hPdeg, hcoef⟩ := hchar g
    by_contra hall
    have hall' : ∀ σ, w' (τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) -
        κK (∑ i, ι (g i) * b i) * sK) ≤ ((1 : ℝ) : WithTop ℝ) := fun σ =>
      not_lt.1 fun h => hall ⟨σ, h⟩
    have heq : ∀ σ ∈ S, w' (κK (∑ i, ι (g i) * b i) * sK -
        τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i)) = ((1 : ℝ) : WithTop ℝ) := by
      intro σ _
      rw [← neg_sub, w'.map_neg]
      exact le_antisymm (hall' σ) (le_trans (le_min (hroot g σ) (hκs1 _)) (w'.map_sub _ _))
    have hfac := (hspec _ P hP').2
    have hevalprod : (P.map (ι'.comp γ)).eval (κK (∑ i, ι (g i) * b i) * sK) =
        ∏ σ ∈ S, (κK (∑ i, ι (g i) * b i) * sK -
          τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i)) ^ m σ := by
      rw [hfac, eval_prod]
      simp only [eval_pow, eval_sub, eval_X, eval_C]
    have hval1 := admissibleTangent_valuation_prod w' S _ m heq
    rw [← hevalprod, hsum] at hval1
    have hmem := admissibleTangentArc_eval_mem ι c F.w hw0 hw1 hPm hcoef (∑ i, ι (g i) * b i)
      (hlead g P hPm hP)
    have hE : (P.map (ι'.comp γ)).eval (κK (∑ i, ι (g i) * b i) * sK) =
        ι' ((P.map γ).eval (MvPowerSeries.C (∑ i, ι (g i) * b i) * MvPowerSeries.X ())) := by
      rw [hκs, eval_map, ← hom_eval₂, ← eval_map]
    rw [hE] at hval1
    rw [← hγ] at hmem
    have h2 := (hv _ _).2 hmem
    rw [hval1, WithTop.coe_le_coe, hPdeg] at h2
    push_cast at h2
    linarith

  have hlin_sum : ∀ (g : Fin F.m → ResidueField D) σ,
      τ' σ (∑ i, F.φ (MvPowerSeries.C (g i)) * F.x i) - κK (∑ i, ι (g i) * b i) * sK =
        ∑ i, κK (ι (g i)) * (τ' σ (F.x i) - κK (b i) * sK) := by
    intro g σ
    simp only [map_sum, map_mul, hτC, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have hκnn : ∀ k : K, 0 ≤ w' (κK k) := fun k => by rw [hκK]; exact hvnn _
  let Wsp : S → Submodule (ResidueField D) (Fin F.m → ResidueField D) := fun σ =>
    { carrier := {g | ((1 : ℝ) : WithTop ℝ) <
        w' (∑ i, κK (ι (g i)) * (τ' σ.1 (F.x i) - κK (b i) * sK))}
      add_mem' := by
        intro g g' hg hg'
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul,
          Finset.sum_add_distrib] at hg hg' ⊢
        exact lt_of_lt_of_le (lt_min hg hg') (w'.map_add _ _)
      zero_mem' := by simp
      smul_mem' := by
        intro k g hg
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
          ← Finset.mul_sum] at hg ⊢
        rw [w'.map_mul]
        exact lt_of_lt_of_le hg (le_add_of_nonneg_left (hκnn _)) }
  have hcov : ⋃ σ, (Wsp σ : Set (Fin F.m → ResidueField D)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨σ, hσ⟩ := hprod g
    refine Set.mem_iUnion.2 ⟨⟨σ, hS σ⟩, ?_⟩
    show ((1 : ℝ) : WithTop ℝ) < w' (∑ i, κK (ι (g i)) * (τ' σ (F.x i) - κK (b i) * sK))
    rw [← hlin_sum]
    exact hσ
  obtain ⟨σ0, hσ0⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  have hρi : ∀ i, ((1 : ℝ) : WithTop ℝ) < w' (τ' σ0.1 (F.x i) - κK (b i) * sK) := by
    intro i
    have hmemi : (Pi.single i 1 : Fin F.m → ResidueField D) ∈ Wsp σ0 := by
      rw [hσ0]; exact Submodule.mem_top
    have h1 : ((1 : ℝ) : WithTop ℝ) < w' (∑ j, κK (ι ((Pi.single i 1 : Fin F.m → ResidueField D) j)) *
        (τ' σ0.1 (F.x j) - κK (b j) * sK)) := hmemi
    rwa [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, map_one, map_one, one_mul] at h1

  obtain ⟨τ0, hτ0⟩ : ∃ τ0, τ0 = τ' σ0.1 := ⟨_, rfl⟩
  rw [← hτ0] at hρi
  have hxi : ∀ i, ((1 : ℝ) : WithTop ℝ) ≤ w' (τ0 (F.x i)) := fun i => by
    have h1 := hroot (Pi.single i 1) σ0.1
    rwa [admissibleTangent_sum_single, ← hτ0] at h1
  have hnn : ∀ d, 0 ≤ w' (τ0 d) := by
    intro d
    obtain ⟨P, rfl⟩ := F.surjective_eval d
    induction P using MvPolynomial.induction_on with
    | C v => rw [MvPolynomial.eval₂Hom_C, hτ0, hτv]; exact hvnn _
    | add p q hp hq => rw [map_add, map_add]; exact le_trans (le_min hp hq) (w'.map_add _ _)
    | mul_X p i hp =>
      rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', w'.map_mul]
      exact add_nonneg hp (le_trans h01 (hxi i))
  have hxm : ∀ i, F.x i ∈ maximalIdeal D := by
    intro i
    by_contra hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
    obtain ⟨u, hu⟩ := hx
    have h1 : w' (τ0 (u : D)) + w' (τ0 (↑u⁻¹ : D)) = 0 := by
      rw [← w'.map_mul, ← map_mul, Units.mul_inv, map_one, w'.map_one]
    rw [hu] at h1
    have h2 : w' (τ0 (F.x i)) ≤ 0 := by
      calc w' (τ0 (F.x i)) = w' (τ0 (F.x i)) + 0 := (add_zero _).symm
        _ ≤ w' (τ0 (F.x i)) + w' (τ0 (↑u⁻¹ : D)) := add_le_add le_rfl (hnn _)
        _ = 0 := h1
    have h3 := le_trans (hxi i) h2
    rw [← WithTop.coe_zero, WithTop.coe_le_coe] at h3
    linarith
  have hm1 : maximalIdeal D ≤ admissibleTangentGe w' τ0 hnn 1 := by
    intro d hd
    obtain ⟨v, hv'⟩ := rootIdeal_exists_sub_mem F.surjective_eval 0 d
    have hspan : Ideal.span (Set.range fun i => F.x i - F.φ ((0 : Fin F.m → MvPowerSeries (Fin F.n)
        (ResidueField D)) i)) ≤ admissibleTangentGe w' τ0 hnn 1 := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      simpa [admissibleTangentGe_mem] using hxi i
    have hspanm : Ideal.span (Set.range fun i => F.x i - F.φ ((0 : Fin F.m → MvPowerSeries (Fin F.n)
        (ResidueField D)) i)) ≤ maximalIdeal D := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      simpa using hxm i
    have hφv : F.φ v ∈ maximalIdeal D := by
      have e : F.φ v = d - (d - F.φ v) := by ring
      rw [e]; exact Ideal.sub_mem _ hd (hspanm hv')
    have hv0 : MvPowerSeries.constantCoeff v = 0 := by
      by_contra h0
      have hu : IsUnit v := MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0)
      exact (IsLocalRing.mem_maximalIdeal _).1 hφv (hu.map F.φ)
    have hvspan : v ∈ Ideal.span ((fun e => (MvPowerSeries.monomial e (1 : ResidueField D) :
        MvPowerSeries (Fin F.n) (ResidueField D))) '' {e | 1 ≤ ∑ j, e j}) := by
      rw [centreIdeal_mem_span_monomial_iff]
      · intro e he
        by_contra hlt
        have hlt' : ∑ j, e j = 0 := by
          simp only [Set.mem_ofPred_eq, not_le, Nat.lt_one_iff] at hlt; exact hlt
        have he0 : e = 0 := Finsupp.ext fun j =>
          (Finset.sum_eq_zero_iff.1 hlt') j (Finset.mem_univ j)
        subst he0
        exact he (by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hv0)
      · intro e e' he hee'
        exact le_trans he (Finset.sum_le_sum fun j _ => hee' j)
    have hγv := admissibleTangentArc_mem_of_mem_span ι c (k := 1) (fun e he => he) hvspan
    have h1 : F.φ v ∈ admissibleTangentGe w' τ0 hnn 1 := by
      rw [admissibleTangentGe_mem, hτ0, hτv, hγ]
      exact (hv _ 1).2 (by exact_mod_cast hγv)
    have e : d = (d - F.φ v) + F.φ v := by ring
    rw [e]
    exact Ideal.add_mem _ (hspan hv') h1

  have hk : ∀ k, h k ∈ admissibleTangentGt w' τ0 hnn 1 := by
    intro k
    have hL : τ0 (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j)) =
        ∑ i, κK (ι (α k i)) * (τ0 (F.x i) - κK (b i) * sK) := by
      have e1 : κK (∑ i, ι (α k i) * b i + ∑ j, ι (β k j) * c j) * sK =
          ∑ i, κK (ι (α k i)) * (κK (b i) * sK) + ∑ j, κK (ι (β k j)) * (κK (c j) * sK) := by
        simp only [map_add, map_sum, map_mul, add_mul, Finset.sum_mul, mul_assoc]
      rw [hval k, map_zero, zero_mul] at e1
      simp only [map_add, map_sum, map_mul, hτ0, hτC, hτX, mul_sub, Finset.sum_sub_distrib]
      rw [← hτ0]
      linear_combination -e1
    have hL1 : ((1 : ℝ) : WithTop ℝ) < w' (τ0 (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j))) := by
      rw [hL]
      refine Finset.sum_induction _ (fun z => ((1 : ℝ) : WithTop ℝ) < w' z)
        (fun a b ha hb => lt_of_lt_of_le (lt_min ha hb) (w'.map_add a b)) (by simp) ?_
      intro i _
      rw [w'.map_mul]
      exact lt_of_lt_of_le (hρi i) (le_add_of_nonneg_left (hκnn _))
    have hm2 := admissibleTangentGe_pow w' τ0 hnn _ hm1 2 (hlin k)
    rw [admissibleTangentGe_mem] at hm2
    have e : h k = (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j)) +
        (h k - (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
          ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j))) := by ring
    rw [admissibleTangentGt_mem, e, map_add]
    refine lt_of_lt_of_le (lt_min hL1 (lt_of_lt_of_le ?_ hm2)) (w'.map_add _ _)
    exact_mod_cast (one_lt_two : (1 : ℝ) < 2)
  have hspanh : Ideal.span (Set.range h) ≤ admissibleTangentGt w' τ0 hnn 1 := by
    rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩; exact hk k
  have hkey : ∀ z ∈ maximalIdeal D, ∀ k0 : K, k0 ≠ 0 →
      ((1 : ℝ) : WithTop ℝ) < w' (τ0 z - κK k0 * sK) → False := by
    intro z hz k0 hk0 hzk
    have hle1 : w' (τ0 z) ≤ ((1 : ℝ) : WithTop ℝ) := by
      by_contra hgt
      rw [not_le] at hgt
      have e : κK k0 * sK = τ0 z - (τ0 z - κK k0 * sK) := by ring
      have h2 : ((1 : ℝ) : WithTop ℝ) < w' (κK k0 * sK) := by
        rw [e]; exact lt_of_lt_of_le (lt_min hgt hzk) (w'.map_sub _ _)
      exact absurd (hκsle k0 hk0) (not_le.2 h2)
    have hpow : z ^ (N + 1) ∈ admissibleTangentGt w' τ0 hnn ((1 : ℝ) + N) :=
      le_trans (Ideal.mul_mono hspanh (admissibleTangentGe_pow w' τ0 hnn _ hm1 N))
        (admissibleTangentGt_mul_le w' τ0 hnn 1 N) (hred (Ideal.pow_mem_pow hz _))
    rw [admissibleTangentGt_mem, map_pow, w'.map_pow] at hpow
    have h3 : (N + 1) • w' (τ0 z) ≤ (N + 1) • ((1 : ℝ) : WithTop ℝ) := nsmul_le_nsmul_right hle1 _
    rw [← WithTop.coe_nsmul] at h3
    have h4 := lt_of_lt_of_le hpow h3
    rw [WithTop.coe_lt_coe, nsmul_eq_mul] at h4
    push_cast at h4
    linarith
  by_contra hne
  rcases not_and_or.1 hne with hb | hc
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    exact hkey (F.x i) (hxm i) (b i) hi (hρi i)
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    haveI := F.isProjection.isLocalHom
    refine hkey (F.φ (MvPowerSeries.X j)) ?_ (c j) hj ?_
    · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hu' := isUnit_of_map_unit F.φ _ hu
      rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at hu'
      exact not_isUnit_zero hu'
    · rw [hτ0, hτX, sub_self, w'.map_zero]
      exact WithTop.coe_lt_top _

end Tangent

end LocalInvariant

end LargeCharacteristic

end
