import LargeCharacteristic.LocalInvariant.AdmissibleParameters
import LargeCharacteristic.Foundations.ValuationInitialForm

noncomputable section

namespace LargeCharacteristic

open IsLocalRing Polynomial

namespace LocalInvariant

section Residue

variable {E : Type*} [Field E] (w : RealValuation E)

def admissibleThetaRes (z : E) : w.residueField :=
  if h : 0 ≤ w z then IsLocalRing.residue w.integers ⟨z, (w.mem_integers_iff z).2 h⟩ else 0

variable {w}

theorem admissibleThetaRes_of_nonneg {z : E} (h : 0 ≤ w z) :
    admissibleThetaRes w z = IsLocalRing.residue w.integers ⟨z, (w.mem_integers_iff z).2 h⟩ := by
  rw [admissibleThetaRes, dif_pos h]

theorem admissibleThetaRes_add {z z' : E} (h : 0 ≤ w z) (h' : 0 ≤ w z') :
    admissibleThetaRes w (z + z') = admissibleThetaRes w z + admissibleThetaRes w z' := by
  have hs : 0 ≤ w (z + z') := le_trans (le_min h h') (w.map_add _ _)
  rw [admissibleThetaRes_of_nonneg h, admissibleThetaRes_of_nonneg h',
    admissibleThetaRes_of_nonneg hs, ← map_add]
  rfl

theorem admissibleThetaRes_mul {z z' : E} (h : 0 ≤ w z) (h' : 0 ≤ w z') :
    admissibleThetaRes w (z * z') = admissibleThetaRes w z * admissibleThetaRes w z' := by
  have hs : 0 ≤ w (z * z') := by rw [w.map_mul]; exact add_nonneg h h'
  rw [admissibleThetaRes_of_nonneg h, admissibleThetaRes_of_nonneg h',
    admissibleThetaRes_of_nonneg hs, ← map_mul]
  rfl

theorem admissibleThetaRes_one : admissibleThetaRes w (1 : E) = 1 := by
  rw [admissibleThetaRes_of_nonneg (by simp), ← map_one (IsLocalRing.residue w.integers)]
  rfl

theorem admissibleThetaRes_eq_zero {z : E} (h : 0 < w z) : admissibleThetaRes w z = 0 := by
  rw [admissibleThetaRes_of_nonneg h.le, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have h1 : w z + w ((↑u⁻¹ : w.integers) : E) = 0 := by
    rw [← w.map_mul]
    have : (z * ((↑u⁻¹ : w.integers) : E)) = 1 := by
      have e := congrArg (fun a : w.integers => (a : E)) u.mul_inv
      simp only [hu, Subring.coe_one] at e
      simpa using e
    rw [this, w.map_one]
  have h2 : 0 ≤ w ((↑u⁻¹ : w.integers) : E) := (w.mem_integers_iff _).1 (u⁻¹ : (w.integers)ˣ).1.2
  have h3 : w z ≤ 0 := by
    calc w z = w z + 0 := (add_zero _).symm
      _ ≤ w z + w ((↑u⁻¹ : w.integers) : E) := add_le_add le_rfl h2
      _ = 0 := h1
  exact absurd h3 (not_le.2 h)

theorem admissibleThetaRes_neg {z : E} (h : 0 ≤ w z) :
    admissibleThetaRes w (-z) = -admissibleThetaRes w z := by
  have hn : 0 ≤ w (-z) := by rwa [w.map_neg]
  have e := admissibleThetaRes_add h hn
  rw [add_neg_cancel, admissibleThetaRes_eq_zero (by simp)] at e
  linear_combination -e

theorem admissibleThetaRes_congr {z z' : E} (h : 0 ≤ w z) (h' : 0 ≤ w z') (hd : 0 < w (z - z')) :
    admissibleThetaRes w z = admissibleThetaRes w z' := by
  have hn : 0 ≤ w (-z') := by rwa [w.map_neg]
  have e := admissibleThetaRes_add h hn
  rw [← sub_eq_add_neg, admissibleThetaRes_eq_zero hd, admissibleThetaRes_neg h'] at e
  linear_combination -e

theorem admissibleThetaRes_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, 0 ≤ w (f i)) :
    admissibleThetaRes w (∑ i ∈ s, f i) = ∑ i ∈ s, admissibleThetaRes w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [admissibleThetaRes_eq_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ w (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ w (∑ i ∈ s, f i) :=
      Finset.sum_induction _ (fun z => 0 ≤ w z) (fun a b ha hb => le_trans (le_min ha hb)
        (w.map_add _ _)) (by simp) hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      admissibleThetaRes_add (h a (Finset.mem_insert_self a s)) hsum, ih hs]

theorem admissibleThetaRes_pow {z : E} (h : 0 ≤ w z) (k : ℕ) :
    admissibleThetaRes w (z ^ k) = admissibleThetaRes w z ^ k := by
  induction k with
  | zero => simp [admissibleThetaRes_one]
  | succ k ih =>
    have hk : 0 ≤ w (z ^ k) := by rw [w.map_pow]; exact nsmul_nonneg h k
    rw [pow_succ, admissibleThetaRes_mul hk h, ih, pow_succ]

theorem admissibleThetaRes_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, 0 ≤ w (f i)) :
    admissibleThetaRes w (∏ i ∈ s, f i) = ∏ i ∈ s, admissibleThetaRes w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [admissibleThetaRes_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ w (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hprod : 0 ≤ w (∏ i ∈ s, f i) := by
      exact Finset.prod_induction _ (fun z => 0 ≤ w z) (fun a b ha hb => by
        rw [w.map_mul]; exact add_nonneg ha hb) (by simp) hs
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      admissibleThetaRes_mul (h a (Finset.mem_insert_self a s)) hprod, ih hs]

end Residue

section Series

variable {σ κ : Type*} [Fintype σ] [Field κ]

theorem admissibleTheta_mem_span_X {g : MvPowerSeries σ κ} (hg : MvPowerSeries.constantCoeff g = 0) :
    g ∈ Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ κ)) := by
  classical
  have h1 : g ∈ Ideal.span ((fun d => (MvPowerSeries.monomial d (1 : κ) : MvPowerSeries σ κ)) ''
      {d | d ≠ 0}) := by
    rw [centreIdeal_mem_span_monomial_iff]
    · intro d hd hd0
      subst hd0
      exact hd (by rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hg)
    · intro b c hb hbc hc
      subst hc
      exact hb (nonpos_iff_eq_zero.1 hbc)
  refine (Ideal.span_le.2 ?_) h1
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext h)
  have hle : Finsupp.single j 1 ≤ d := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with hij
    · subst hij; exact Nat.one_le_iff_ne_zero.2 hj
    · exact Nat.zero_le _
  have e : (MvPowerSeries.monomial d (1 : κ) : MvPowerSeries σ κ) =
      MvPowerSeries.X j * MvPowerSeries.monomial (d - Finsupp.single j 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  show (MvPowerSeries.monomial d (1 : κ) : MvPowerSeries σ κ) ∈ _
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem admissibleTheta_X_mem_span {Y : σ → MvPowerSeries σ κ} (hY : IsParameters Y) (k : σ) :
    MvPowerSeries.X k ∈ Ideal.span (Set.range Y) := by
  obtain ⟨φ', hφ'⟩ := (isParameters_iff_isStraightenable Y).1 hY
  have hc : MvPowerSeries.constantCoeff (φ' (MvPowerSeries.X k)) = 0 := by
    by_contra h0
    have hu : IsUnit (φ' (MvPowerSeries.X k)) :=
      MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 h0)
    have hu' : IsUnit (MvPowerSeries.X k : MvPowerSeries σ κ) := by
      have := hu.map φ'.symm
      rwa [AlgEquiv.symm_apply_apply] at this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at hu'
    exact not_isUnit_zero hu'
  have h1 := Ideal.mem_map_of_mem (φ'.symm : MvPowerSeries σ κ →+* MvPowerSeries σ κ)
    (admissibleTheta_mem_span_X hc)
  rw [Ideal.map_span] at h1
  have e : (φ'.symm : MvPowerSeries σ κ →+* MvPowerSeries σ κ) '' Set.range MvPowerSeries.X =
      Set.range Y := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, by rw [← hφ' s]; simp⟩
    · rintro ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, by rw [← hφ' s]; simp⟩
  rw [e] at h1
  simpa using h1

end Series

section Helpers

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleTheta_x_mem (F : WeightedProjection D) (i : Fin F.m) : F.x i ∈ maximalIdeal D := by
  have hρ : 0 < projectionRank D F.φ := F.isCharacteristicSystem.deg_eq ▸ F.system.deg_pos
  obtain ⟨g, hg⟩ := rootIdeal_exists_point F.isProjection hρ
  have h1 := admissibleTangent_x_mem F i g hg
  by_contra hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
  obtain ⟨u, hu⟩ := hx
  have h2 : rootIdealValuation F.centre (g (u : D)) + rootIdealValuation F.centre (g (↑u⁻¹ : D)) = 0 := by
    rw [← (rootIdealValuation F.centre).map_mul, ← map_mul, Units.mul_inv, map_one,
      (rootIdealValuation F.centre).map_one]
  rw [hu] at h2
  have h3 : rootIdealValuation F.centre (g (F.x i)) ≤ 0 := by
    calc rootIdealValuation F.centre (g (F.x i)) = rootIdealValuation F.centre (g (F.x i)) + 0 :=
          (add_zero _).symm
      _ ≤ _ := add_le_add le_rfl (rootIdeal_nonneg F.isProjection F.centre g hg _)
      _ = 0 := h2
  have h4 := le_trans h1 h3
  rw [← WithTop.coe_zero, WithTop.coe_le_coe] at h4
  linarith

theorem admissibleTheta_phi_X_mem (F : WeightedProjection D) (j : Fin F.n) :
    F.φ (MvPowerSeries.X j) ∈ maximalIdeal D := by
  haveI := F.isProjection.isLocalHom
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' := isUnit_of_map_unit F.φ _ hu
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at hu'
  exact not_isUnit_zero hu'

def admissibleThetaLinear (F : WeightedProjection D) (α : Fin F.m → ResidueField D)
    (β : Fin F.n → ResidueField D) : D :=
  ∑ i, F.φ (MvPowerSeries.C (α i)) * F.x i + ∑ j, F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j)

def admissibleThetaRest (F : WeightedProjection D) : Ideal D :=
  maximalIdeal D * Ideal.span (Set.range F.x) ⊔
    maximalIdeal D * Ideal.span ((fun j => F.φ (MvPowerSeries.X j)) '' {j | F.w j = 1}) ⊔
    (Ideal.span ((fun d => (MvPowerSeries.monomial d (1 : ResidueField D) :
      MvPowerSeries (Fin F.n) (ResidueField D))) ''
        {d | 1 ≤ exponentWeight F.w d ∧ 2 ≤ ∑ j, d j})).map F.φ

theorem admissibleThetaRest_le (F : WeightedProjection D) :
    admissibleThetaRest F ≤ maximalIdeal D ^ 2 := by
  haveI := F.isProjection.isLocalHom
  rw [pow_two]
  refine sup_le (sup_le (Ideal.mul_mono_right ?_) (Ideal.mul_mono_right ?_)) ?_
  · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact admissibleTheta_x_mem F i
  · rw [Ideal.span_le]; rintro _ ⟨j, -, rfl⟩; exact admissibleTheta_phi_X_mem F j
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨d, ⟨-, hd⟩, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    show F.φ (MvPowerSeries.monomial d (1 : ResidueField D)) ∈ _
    rw [← centreIdeal_prod_X_pow, map_prod]
    have h1 : ∏ j, F.φ (MvPowerSeries.X j ^ d j) ∈ maximalIdeal D ^ (∑ j, d j) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => by
        rw [map_pow]; exact Ideal.pow_mem_pow (admissibleTheta_phi_X_mem F j) _
    rw [← pow_two]
    exact Ideal.pow_le_pow_right hd h1

theorem admissibleThetaLinear_add (F : WeightedProjection D) (α α' : Fin F.m → ResidueField D)
    (β β' : Fin F.n → ResidueField D) :
    admissibleThetaLinear F (α + α') (β + β') =
      admissibleThetaLinear F α β + admissibleThetaLinear F α' β' := by
  simp only [admissibleThetaLinear, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem admissibleTheta_decomp (F : WeightedProjection D) {z : D} (hz : z ∈ F.ideal 1) :
    ∃ (α : Fin F.m → ResidueField D) (β : Fin F.n → ResidueField D), (∀ j, F.w j ≠ 1 → β j = 0) ∧
      z - admissibleThetaLinear F α β ∈ admissibleThetaRest F := by
  classical
  haveI := F.isProjection.isLocalHom
  let J : Ideal D :=
    { carrier := {z | ∃ (α : Fin F.m → ResidueField D) (β : Fin F.n → ResidueField D),
        (∀ j, F.w j ≠ 1 → β j = 0) ∧ z - admissibleThetaLinear F α β ∈ admissibleThetaRest F}
      add_mem' := by
        rintro z z' ⟨α, β, hβ, h⟩ ⟨α', β', hβ', h'⟩
        refine ⟨α + α', β + β', fun j hj => by simp [hβ j hj, hβ' j hj], ?_⟩
        rw [admissibleThetaLinear_add]
        have e : z + z' - (admissibleThetaLinear F α β + admissibleThetaLinear F α' β') =
            (z - admissibleThetaLinear F α β) + (z' - admissibleThetaLinear F α' β') := by ring
        rw [e]; exact Ideal.add_mem _ h h'
      zero_mem' := ⟨0, 0, fun _ _ => rfl, by simp [admissibleThetaLinear]⟩
      smul_mem' := by
        rintro d z ⟨α, β, hβ, h⟩
        refine ⟨fun i => residue D d * α i, fun j => residue D d * β j,
          fun j hj => by simp [hβ j hj], ?_⟩
        have hd : d - F.φ (MvPowerSeries.C (residue D d)) ∈ maximalIdeal D := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, F.isProjection.residue_apply_C, sub_self]
        have e : d • z - admissibleThetaLinear F (fun i => residue D d * α i)
            (fun j => residue D d * β j) =
            d * (z - admissibleThetaLinear F α β) +
              ((∑ i, (d - F.φ (MvPowerSeries.C (residue D d))) *
                (F.φ (MvPowerSeries.C (α i)) * F.x i)) +
              ∑ j, (d - F.φ (MvPowerSeries.C (residue D d))) *
                (F.φ (MvPowerSeries.C (β j)) * F.φ (MvPowerSeries.X j))) := by
          simp only [admissibleThetaLinear, smul_eq_mul, map_mul, mul_sub, sub_mul, mul_add,
            Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
          ring
        rw [e]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.add_mem _ ?_ ?_)
        · refine Ideal.sum_mem _ fun i _ => ?_
          refine Ideal.mem_sup_left (Ideal.mem_sup_left ?_)
          rw [← mul_assoc]
          exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hd) (Ideal.subset_span ⟨i, rfl⟩)
        · refine Ideal.sum_mem _ fun j _ => ?_
          by_cases hj : F.w j = 1
          · refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
            rw [← mul_assoc]
            exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hd) (Ideal.subset_span ⟨j, hj, rfl⟩)
          · simp [hβ j hj] }
  have hx : Ideal.span (Set.range F.x) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, 0, fun _ _ => rfl, ?_⟩
    have : admissibleThetaLinear F (Pi.single i 1) 0 = F.x i := by
      simp only [admissibleThetaLinear, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact admissibleTangent_sum_single F i
    rw [this, sub_self]; exact Ideal.zero_mem _
  have hmap : (F.centre.ideal 1).map F.φ ≤ J := by
    rw [Ideal.map_le_iff_le_comap, WeightedProjection.centre, Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    simp only [Centre.standard] at hb ⊢
    rw [familyMonomial, centreIdeal_prod_X_pow]
    by_cases h2 : 2 ≤ ∑ j, b j
    · refine ⟨0, 0, fun _ _ => rfl, ?_⟩
      have : admissibleThetaLinear F 0 0 = 0 := by simp [admissibleThetaLinear]
      rw [this, sub_zero]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨b, ⟨hb, h2⟩, rfl⟩))
    ·
      have hw1 := admissibleTangent_w_le_one F
      have hwb : exponentWeight F.w b ≤ ∑ j, (b j : ℝ) := by
        unfold exponentWeight
        exact Finset.sum_le_sum fun j _ => by
          have := hw1 j; have h0 : (0 : ℝ) ≤ b j := Nat.cast_nonneg _; nlinarith
      have hsum1 : ∑ j, b j = 1 := by
        have : (1 : ℝ) ≤ ∑ j, (b j : ℝ) := le_trans hb hwb
        have : 1 ≤ ∑ j, b j := by exact_mod_cast this
        omega
      obtain ⟨j, hj⟩ : ∃ j, b = Finsupp.single j 1 := by
        obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
          by_contra h; push Not at h; simp [h] at hsum1
        refine ⟨j, Finsupp.ext fun i => ?_⟩
        have hbj : b j = 1 := by
          have := Finset.single_le_sum (f := fun i => b i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        rw [Finsupp.single_apply]
        split_ifs with hij
        · subst hij; exact hbj
        · have hij' : i ≠ j := fun h => hij (h ▸ rfl)
          have h3 : ∑ k ∈ ({i, j} : Finset (Fin F.n)), b k ≤ ∑ k, b k :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          rw [Finset.sum_pair hij'] at h3
          omega
      subst hj
      have hwj : F.w j = 1 := by
        have h1 : exponentWeight F.w (Finsupp.single j 1) = F.w j := exponentWeight_single F.w j
        rw [h1] at hb
        exact le_antisymm (hw1 j) hb
      refine ⟨0, Pi.single j 1, fun i hi => ?_, ?_⟩
      · rw [Pi.single_apply, if_neg]; rintro rfl; exact hi hwj
      · have : admissibleThetaLinear F 0 (Pi.single j 1) = F.φ (MvPowerSeries.X j) := by
          simp only [admissibleThetaLinear, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
            zero_add]
          rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
            (fun h => absurd (Finset.mem_univ j) h)]
          simp
        rw [← MvPowerSeries.X, this, sub_self]; exact Ideal.zero_mem _
  exact sup_le hx hmap hz

end Helpers

section ThetaDefs

variable {D : Type*} [CommRing D] [IsLocalRing D]

def admissibleThetaWeight (F : WeightedProjection D) (ε : ℝ) (s : Fin F.n) : ℝ :=
  if F.w s = 0 then ε else F.w s

theorem admissibleThetaWeight_pos (F : WeightedProjection D) {ε : ℝ} (hε : 0 < ε) (s : Fin F.n) :
    0 < admissibleThetaWeight F ε s := by
  unfold admissibleThetaWeight
  split_ifs with h
  · exact hε
  · exact lt_of_le_of_ne (F.w_nonneg s) (Ne.symm h)

theorem admissibleThetaWeight_ge (F : WeightedProjection D) {ε : ℝ} (hε : 0 ≤ ε) (s : Fin F.n) :
    F.w s ≤ admissibleThetaWeight F ε s := by
  unfold admissibleThetaWeight
  split_ifs with h
  · rw [h]; exact hε
  · exact le_rfl

theorem admissibleThetaWeight_lt_one (F : WeightedProjection D) {ε : ℝ} (hε1 : ε < 1) (s : Fin F.n)
    (hs : F.w s ≠ 1) : admissibleThetaWeight F ε s < 1 := by
  unfold admissibleThetaWeight
  split_ifs with h
  · exact hε1
  · exact lt_of_le_of_ne (admissibleTangent_w_le_one F s) hs

theorem admissibleThetaWeight_eq_one (F : WeightedProjection D) (ε : ℝ) (s : Fin F.n)
    (hs : F.w s = 1) : admissibleThetaWeight F ε s = 1 := by
  unfold admissibleThetaWeight
  rw [if_neg (by rw [hs]; exact one_ne_zero), hs]

def admissibleThetaCentre (F : WeightedProjection D) {σ : Type*} [Fintype σ] (e : Fin F.n ≃ σ)
    (Y : σ → MvPowerSeries σ (ResidueField D)) (hY : IsParameters Y) {ε : ℝ} (hε : 0 < ε) :
    Centre σ (ResidueField D) :=
  ⟨Y, fun k => admissibleThetaWeight F ε (e.symm k), hY,
    fun k => (admissibleThetaWeight_pos F hε _).le⟩

end ThetaDefs

section ValueSums

theorem admissibleTheta_val_prod {E : Type*} [Field E] (v : RealValuation E) {ι : Type*}
    (s : Finset ι) (y : ι → E) (n : ι → ℕ) :
    v (∏ i ∈ s, y i ^ n i) = ∑ i ∈ s, n i • v (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, v.map_mul, v.map_pow, ih, Finset.sum_insert ha]

theorem admissibleTheta_nsmul_sum_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) (x : ι → WithTop ℝ)
    (c : ι → ℝ) (hle : ∀ i ∈ s, ((c i : ℝ) : WithTop ℝ) ≤ x i) :
    (((∑ i ∈ s, (n i : ℝ) * c i : ℝ)) : WithTop ℝ) ≤ ∑ i ∈ s, n i • x i := by
  rw [WithTop.coe_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← nsmul_eq_mul, WithTop.coe_nsmul]
  exact nsmul_le_nsmul_right (hle i hi) _

theorem admissibleTheta_nsmul_sum_lt {ι : Type*} (s : Finset ι) (n : ι → ℕ) (x : ι → WithTop ℝ)
    (c : ι → ℝ) (hle : ∀ i ∈ s, ((c i : ℝ) : WithTop ℝ) ≤ x i) {A : ℝ}
    (hA : A ≤ ∑ i ∈ s, (n i : ℝ) * c i)
    (hstrict : A < ∑ i ∈ s, (n i : ℝ) * c i ∨ ∃ i ∈ s, n i ≠ 0 ∧ ((c i : ℝ) : WithTop ℝ) < x i) :
    ((A : ℝ) : WithTop ℝ) < ∑ i ∈ s, n i • x i := by
  classical
  by_cases htop : ∃ i ∈ s, n i ≠ 0 ∧ x i = ⊤
  · obtain ⟨i, hi, hn, hx⟩ := htop
    have hsum : ∑ i ∈ s, n i • x i = ⊤ := by
      rw [WithTop.sum_eq_top]
      refine ⟨i, hi, ?_⟩
      rw [hx]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk, succ_nsmul, WithTop.add_top]
    rw [hsum]; exact WithTop.coe_lt_top _
  · push Not at htop
    set r : ι → ℝ := fun i => (x i).untopD 0 with hr
    have hxr : ∀ i ∈ s, n i ≠ 0 → x i = ((r i : ℝ) : WithTop ℝ) := by
      intro i hi hn
      have := htop i hi hn
      rw [hr]
      simp only
      induction hxi : x i using WithTop.recTopCoe with
      | top => exact absurd hxi this
      | coe a => rfl
    have hsum : ∑ i ∈ s, n i • x i = (((∑ i ∈ s, (n i : ℝ) * r i : ℝ)) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hn : n i = 0
      · simp [hn]
      · rw [hxr i hi hn, ← WithTop.coe_nsmul, nsmul_eq_mul]
    have hcr : ∀ i ∈ s, (n i : ℝ) * c i ≤ (n i : ℝ) * r i := by
      intro i hi
      by_cases hn : n i = 0
      · simp [hn]
      · have := hle i hi
        rw [hxr i hi hn, WithTop.coe_le_coe] at this
        exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    rw [hsum, WithTop.coe_lt_coe]
    rcases hstrict with h | ⟨i, hi, hn, hlt⟩
    · exact lt_of_lt_of_le h (Finset.sum_le_sum hcr)
    · refine lt_of_le_of_lt hA (Finset.sum_lt_sum hcr ⟨i, hi, ?_⟩)
      rw [hxr i hi hn, WithTop.coe_lt_coe] at hlt
      exact mul_lt_mul_of_pos_left hlt (by exact_mod_cast Nat.pos_of_ne_zero hn)

end ValueSums

section ThetaIdeals

variable {D : Type*} [CommRing D] [IsLocalRing D]

def admissibleThetaGe {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (hnn : ∀ d, 0 ≤ v (g d)) (a : ℝ) : Ideal D where
  carrier := {z | ((a : ℝ) : WithTop ℝ) ≤ v (g z)}
  add_mem' := fun hx hy => by
    rw [Set.mem_ofPred_eq, map_add]
    exact le_trans (le_min hx hy) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun r z hz => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, v.map_mul]
    calc ((a : ℝ) : WithTop ℝ) = 0 + ((a : ℝ) : WithTop ℝ) := (zero_add _).symm
      _ ≤ _ := add_le_add (hnn r) hz

def admissibleThetaGt {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (hnn : ∀ d, 0 ≤ v (g d)) (a : ℝ) : Ideal D where
  carrier := {z | ((a : ℝ) : WithTop ℝ) < v (g z)}
  add_mem' := fun hx hy => by
    rw [Set.mem_ofPred_eq, map_add]
    exact lt_of_lt_of_le (lt_min hx hy) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' := fun r z hz => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, v.map_mul]
    exact lt_of_lt_of_le hz (le_add_of_nonneg_left (hnn r))

theorem admissibleThetaGe_mem {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (hnn : ∀ d, 0 ≤ v (g d)) (a : ℝ) (z : D) :
    z ∈ admissibleThetaGe v g hnn a ↔ ((a : ℝ) : WithTop ℝ) ≤ v (g z) :=
  Iff.rfl

theorem admissibleThetaGt_mem {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (hnn : ∀ d, 0 ≤ v (g d)) (a : ℝ) (z : D) :
    z ∈ admissibleThetaGt v g hnn a ↔ ((a : ℝ) : WithTop ℝ) < v (g z) :=
  Iff.rfl

theorem admissibleThetaGt_mul_le {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (hnn : ∀ d, 0 ≤ v (g d)) (a b : ℝ) :
    admissibleThetaGt v g hnn a * admissibleThetaGe v g hnn b ≤
      admissibleThetaGt v g hnn (a + b) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [admissibleThetaGt_mem, map_mul, v.map_mul]
  rw [admissibleThetaGt_mem] at hx
  rw [admissibleThetaGe_mem] at hy
  induction hvx : v (g x) using WithTop.recTopCoe with
  | top => simp
  | coe p =>
    induction hvy : v (g y) using WithTop.recTopCoe with
    | top => simp
    | coe q =>
      rw [hvx, WithTop.coe_lt_coe] at hx
      rw [hvy, WithTop.coe_le_coe] at hy
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith

end ThetaIdeals

section Theta

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem admissibleTheta_val_monomial {E : Type*} [Field E] (v : RealValuation E) (g : D →+* E)
    (F : WeightedProjection D) (b : Fin F.n →₀ ℕ) :
    v (g (F.φ (MvPowerSeries.monomial b (1 : ResidueField D)))) =
      ∑ s, b s • v (g (F.φ (MvPowerSeries.X s))) := by
  rw [← centreIdeal_prod_X_pow, map_prod, map_prod]
  simp only [map_pow]
  exact admissibleTheta_val_prod v _ _ _

theorem admissibleTheta_le (hD : IsClassDD D) (F : WeightedProjection D) {σ : Type*} [Fintype σ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ) (e : Fin F.n ≃ σ)
    {Y : σ → MvPowerSeries σ (ResidueField D)} (hY : IsParameters Y)
    (hY1 : ∀ s, F.w s = 1 → φ (Y (e s)) ∈ F.ideal 1)
    (hY2 : ∀ s, F.w s ≠ 1 → φ (Y (e s)) - F.φ (MvPowerSeries.X s) ∈ F.ideal 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    F.ideal 1 ≤ rootIdeal hφ.isProjection (admissibleThetaCentre F e Y hY hε) 1 := by
  classical
  intro z hz g hg
  obtain ⟨v, hv⟩ : ∃ v, v = rootIdealValuation (admissibleThetaCentre F e Y hY hε) := ⟨_, rfl⟩
  rw [← hv]
  have hnn : ∀ d, 0 ≤ v (g d) := fun d => hv ▸ rootIdeal_nonneg hφ.isProjection _ g hg d
  have hφv : ∀ h (a : ℝ), (((a : ℝ) : WithTop ℝ) ≤ v (g (φ h)) ↔
      h ∈ (admissibleThetaCentre F e Y hY hε).ideal a) := by
    intro h a
    rw [hv, show g (φ h) = algebraMap _ _ h from DFunLike.congr_fun hg h]
    exact rootIdealValuation_algebraMap _ h a
  have hYv : ∀ s, ((admissibleThetaWeight F ε s : ℝ) : WithTop ℝ) ≤ v (g (φ (Y (e s)))) := by
    intro s
    rw [hφv]
    have h1 := (admissibleThetaCentre F e Y hY hε).Y_mem_ideal (e s)
    simpa [admissibleThetaCentre] using h1

  have hmpos : ∀ d ∈ maximalIdeal D, 0 < v (g d) := by
    intro d hd
    obtain ⟨N, hN⟩ := hφ.exists_reduction
    have hY0 : Ideal.span (Set.range Y) ≤ (admissibleThetaGt v g hnn 0).comap φ := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, admissibleThetaGt_mem]
      have h1 := hYv (e.symm k)
      rw [Equiv.apply_symm_apply] at h1
      exact lt_of_lt_of_le (by exact_mod_cast admissibleThetaWeight_pos F hε _) h1
    have hproj : projectionIdeal D φ ≤ admissibleThetaGt v g hnn 0 := by
      rw [projectionIdeal, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hY0 (admissibleTheta_X_mem_span hY k)
    have hGe : maximalIdeal D ^ N ≤ admissibleThetaGe v g hnn 0 := fun d _ => by
      rw [admissibleThetaGe_mem]; simpa using hnn d
    have h1 : d ^ (N + 1) ∈ admissibleThetaGt v g hnn 0 := by
      have := Ideal.pow_mem_pow hd (N + 1)
      rw [hN] at this
      have h2 := admissibleThetaGt_mul_le v g hnn 0 0 (Ideal.mul_mono hproj hGe this)
      simpa using h2
    rw [admissibleThetaGt_mem, map_pow, v.map_pow] at h1
    by_contra hle
    rw [not_lt] at hle
    have h0 : v (g d) = 0 := le_antisymm (by simpa using hle) (hnn d)
    rw [h0, nsmul_zero] at h1
    simp at h1
  have hgen : (∀ i, ((1 : ℝ) : WithTop ℝ) ≤ v (g (F.x i))) ∧
      ∀ s, ((F.w s : ℝ) : WithTop ℝ) ≤ v (g (F.φ (MvPowerSeries.X s))) := by
    by_contra hbad
    have hwtpos : ∀ s, 0 < admissibleThetaWeight F ε s := admissibleThetaWeight_pos F hε
    obtain ⟨gen, hgen_def⟩ : ∃ gen : Fin F.m ⊕ Fin F.n → D,
        gen = Sum.elim F.x fun s => F.φ (MvPowerSeries.X s) := ⟨_, rfl⟩
    obtain ⟨gw, hgw_def⟩ : ∃ gw : Fin F.m ⊕ Fin F.n → ℝ,
        gw = Sum.elim (fun _ => 1) (admissibleThetaWeight F ε) := ⟨_, rfl⟩
    have hgwpos : ∀ j, 0 < gw j := by
      rintro (i | s) <;> simp [hgw_def, hwtpos]
    have hgenm : ∀ j, gen j ∈ maximalIdeal D := by
      rintro (i | s)
      · simpa [hgen_def] using admissibleTheta_x_mem F i
      · simpa [hgen_def] using admissibleTheta_phi_X_mem F s
    obtain ⟨rat, hrat⟩ : ∃ rat : Fin F.m ⊕ Fin F.n → ℝ,
        ∀ j, rat j = (v (g (gen j))).untopD (2 * gw j) / gw j := ⟨_, fun _ => rfl⟩
    have hcases : ∀ j, (v (g (gen j)) = ⊤ ∧ rat j = 2) ∨
        v (g (gen j)) = ((rat j * gw j : ℝ) : WithTop ℝ) := by
      intro j
      have hg0 := (hgwpos j).ne'
      induction hx : v (g (gen j)) using WithTop.recTopCoe with
      | top =>
        left; refine ⟨rfl, ?_⟩
        rw [hrat, hx, WithTop.untopD_top, mul_div_assoc, div_self hg0, mul_one]
      | coe p =>
        right
        rw [hrat, hx, WithTop.untopD_coe, div_mul_cancel₀ _ hg0]
    have hex : ∃ j, rat j < 1 := by
      rcases not_and_or.1 hbad with h | h
      · push Not at h
        obtain ⟨i, hi⟩ := h
        refine ⟨Sum.inl i, ?_⟩
        rcases hcases (Sum.inl i) with ⟨htop, -⟩ | hfin
        · simp only [hgen_def, Sum.elim_inl] at htop; rw [htop] at hi; exact absurd hi (not_lt.2 le_top)
        · simp only [hgen_def, Sum.elim_inl] at hfin
          rw [hfin, WithTop.coe_lt_coe] at hi
          simpa [hgw_def] using hi
      · push Not at h
        obtain ⟨s, hs⟩ := h
        refine ⟨Sum.inr s, ?_⟩
        rcases hcases (Sum.inr s) with ⟨htop, -⟩ | hfin
        · simp only [hgen_def, Sum.elim_inr] at htop; rw [htop] at hs; exact absurd hs (not_lt.2 le_top)
        · simp only [hgen_def, Sum.elim_inr] at hfin
          rw [hfin, WithTop.coe_lt_coe] at hs
          simp only [hgw_def, Sum.elim_inr] at hs
          have hge := admissibleThetaWeight_ge F hε.le s
          have hp := hwtpos s
          by_contra hr
          rw [not_lt] at hr
          have := mul_le_mul_of_nonneg_right hr hp.le
          linarith
    obtain ⟨j1, hj1⟩ := hex
    obtain ⟨j0, -, hmin⟩ := Finset.exists_min_image Finset.univ rat ⟨j1, Finset.mem_univ _⟩
    obtain ⟨θ, hθdef⟩ : ∃ θ, θ = rat j0 := ⟨_, rfl⟩
    have hθ1 : θ < 1 := hθdef ▸ lt_of_le_of_lt (hmin j1 (Finset.mem_univ _)) hj1
    have hθval : v (g (gen j0)) = ((θ * gw j0 : ℝ) : WithTop ℝ) := by
      rcases hcases j0 with ⟨-, h2⟩ | h
      · rw [← hθdef] at h2; linarith
      · rw [h, hθdef]
    have hθpos : 0 < θ := by
      have h1 := hmpos _ (hgenm j0)
      rw [hθval, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h1
      exact pos_of_mul_pos_left h1 (hgwpos j0).le
    have hθle : ∀ j, ((θ * gw j : ℝ) : WithTop ℝ) ≤ v (g (gen j)) := by
      intro j
      rcases hcases j with ⟨h1, -⟩ | h
      · rw [h1]; exact le_top
      · rw [h, WithTop.coe_le_coe]
        exact mul_le_mul_of_nonneg_right (hθdef ▸ hmin j (Finset.mem_univ _)) (hgwpos j).le
    have hθx : ∀ i, ((θ : ℝ) : WithTop ℝ) ≤ v (g (F.x i)) := by
      intro i; have := hθle (Sum.inl i); simpa [hgen_def, hgw_def] using this
    have hθt : ∀ s, ((θ * admissibleThetaWeight F ε s : ℝ) : WithTop ℝ) ≤
        v (g (F.φ (MvPowerSeries.X s))) := by
      intro s; have := hθle (Sum.inr s); simpa [hgen_def, hgw_def] using this

    have hwb : ∀ b : Fin F.n →₀ ℕ, θ * exponentWeight F.w b ≤
        ∑ s, (b s : ℝ) * (θ * admissibleThetaWeight F ε s) := by
      intro b
      unfold exponentWeight
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := admissibleThetaWeight_ge F hε.le s
      have h0 : (0 : ℝ) ≤ b s := Nat.cast_nonneg _
      calc θ * ((b s : ℝ) * F.w s) = (θ * b s) * F.w s := by ring
        _ ≤ (θ * b s) * admissibleThetaWeight F ε s :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hθpos.le h0)
        _ = _ := by ring
    have hmonle : ∀ (b : Fin F.n →₀ ℕ) (A : ℝ), A ≤ θ * exponentWeight F.w b →
        ((A : ℝ) : WithTop ℝ) ≤ v (g (F.φ (MvPowerSeries.monomial b (1 : ResidueField D)))) := by
      intro b A hA
      rw [admissibleTheta_val_monomial]
      exact le_trans (by exact_mod_cast le_trans hA (hwb b))
        (admissibleTheta_nsmul_sum_le Finset.univ b _ _ fun s _ => hθt s)
    have hd1 : F.ideal 1 ≤ admissibleThetaGe v g hnn θ := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hθx i
      · rw [Ideal.map_le_iff_le_comap, WeightedProjection.centre, Centre.ideal, Ideal.span_le]
        rintro _ ⟨b, hb, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap, admissibleThetaGe_mem]
        simp only [Centre.standard] at hb ⊢
        rw [familyMonomial, centreIdeal_prod_X_pow]
        exact hmonle b θ (by nlinarith)
    have hstrict : ∀ s, F.w s ≠ 1 → ((θ * admissibleThetaWeight F ε s : ℝ) : WithTop ℝ) <
        v (g (F.φ (MvPowerSeries.X s))) := by
      intro s hs
      have hsplit : F.φ (MvPowerSeries.X s) =
          φ (Y (e s)) - (φ (Y (e s)) - F.φ (MvPowerSeries.X s)) := by ring
      rw [hsplit, map_sub]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (v.map_sub _ _)
      · refine lt_of_lt_of_le ?_ (hYv s)
        rw [WithTop.coe_lt_coe]
        have := hwtpos s
        nlinarith
      · refine lt_of_lt_of_le ?_ (hd1 (hY2 s hs))
        rw [WithTop.coe_lt_coe]
        have := admissibleThetaWeight_lt_one F hε1 s hs
        nlinarith
    have hmonlt : ∀ (b : Fin F.n →₀ ℕ) (A : ℝ), A ≤ θ * exponentWeight F.w b →
        ((∀ s, b s ≠ 0 → F.w s = 1) → A < θ * ∑ s, (b s : ℝ)) →
        ((A : ℝ) : WithTop ℝ) < v (g (F.φ (MvPowerSeries.monomial b (1 : ResidueField D)))) := by
      intro b A hA h2
      rw [admissibleTheta_val_monomial]
      refine admissibleTheta_nsmul_sum_lt Finset.univ b _ _ (fun s _ => hθt s)
        (le_trans hA (hwb b)) ?_
      by_cases hex : ∃ s, b s ≠ 0 ∧ F.w s ≠ 1
      · obtain ⟨s, hb, hw⟩ := hex
        exact Or.inr ⟨s, Finset.mem_univ _, hb, hstrict s hw⟩
      · push Not at hex
        left
        have e : ∑ s, (b s : ℝ) * (θ * admissibleThetaWeight F ε s) = θ * ∑ s, (b s : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hb : b s = 0
          · simp [hb]
          · rw [admissibleThetaWeight_eq_one F ε s (hex s hb)]; ring
        rw [e]
        exact h2 hex

    have hj0 : gw j0 = 1 := by
      rcases j0 with i | s
      · simp [hgw_def]
      · by_cases hs : F.w s = 1
        · simp [hgw_def, admissibleThetaWeight_eq_one F ε s hs]
        · exfalso
          have h1 := hstrict s hs
          have h2 := hθval
          simp only [hgen_def, hgw_def, Sum.elim_inr] at h2
          rw [h2] at h1
          exact lt_irrefl _ h1
    obtain ⟨π, hπdef⟩ : ∃ π, π = g (gen j0) := ⟨_, rfl⟩
    have hπ : v π = ((θ : ℝ) : WithTop ℝ) := by rw [hπdef, hθval, hj0, mul_one]
    have hπ0 : π ≠ 0 := by
      intro h; rw [h, v.map_zero] at hπ; exact WithTop.top_ne_coe hπ
    obtain ⟨πi, hπidef⟩ : ∃ πi, πi = π⁻¹ := ⟨_, rfl⟩
    have hπi : v πi = ((-θ : ℝ) : WithTop ℝ) := by
      have h1 : v π + v πi = 0 := by rw [← v.map_mul, hπidef, mul_inv_cancel₀ hπ0, v.map_one]
      rw [hπ] at h1
      induction h2 : v πi using WithTop.recTopCoe with
      | top => rw [h2, WithTop.add_top] at h1; exact absurd h1 WithTop.top_ne_zero
      | coe q =>
        rw [h2, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at h1
        rw [WithTop.coe_inj]; linarith
    have hsc : ∀ (z : rootIdealField σ (ResidueField D)) (k : ℕ),
        ((((θ * k : ℝ)) : WithTop ℝ) ≤ v z → 0 ≤ v (z * πi ^ k)) ∧
        ((((θ * k : ℝ)) : WithTop ℝ) < v z → 0 < v (z * πi ^ k)) := by
      intro z k
      rw [v.map_mul, v.map_pow, hπi, ← WithTop.coe_nsmul, nsmul_eq_mul]
      induction hz : v z using WithTop.recTopCoe with
      | top => simp
      | coe p =>
        rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_lt_coe,
          WithTop.coe_le_coe, WithTop.coe_lt_coe]
        constructor <;> intro h <;> linarith
    have hxnn : ∀ i, 0 ≤ v (g (F.x i) * πi) := fun i => by
      have := (hsc (g (F.x i)) 1).1 (by simpa using hθx i); simpa using this
    have hynn : ∀ s, F.w s = 1 → 0 ≤ v (g (F.φ (MvPowerSeries.X s)) * πi) := fun s hs => by
      have h1 := hθt s
      rw [admissibleThetaWeight_eq_one F ε s hs] at h1
      have := (hsc (g (F.φ (MvPowerSeries.X s))) 1).1 (by simpa using h1); simpa using this

    have hmemI : ∀ k : ResidueField D, (g.comp (F.φ.comp MvPowerSeries.C)) k ∈ v.integers :=
      fun k => (v.mem_integers_iff _).2 (hnn _)
    obtain ⟨ι, hιdef⟩ : ∃ ι : ResidueField D →+* v.residueField,
        ι = (IsLocalRing.residue v.integers).comp
          ((g.comp (F.φ.comp MvPowerSeries.C)).codRestrict v.integers hmemI) := ⟨_, rfl⟩
    have hι : ∀ k, ι k = admissibleThetaRes v (g (F.φ (MvPowerSeries.C k))) := fun k => by
      rw [admissibleThetaRes_of_nonneg (hnn _), hιdef]; rfl
    obtain ⟨b, hb⟩ : ∃ b : Fin F.m → v.residueField,
        ∀ i, b i = admissibleThetaRes v (g (F.x i) * πi) := ⟨_, fun _ => rfl⟩
    obtain ⟨cS, hcSdef⟩ : ∃ cS : Fin F.n → v.residueField,
        ∀ s, cS s = admissibleThetaRes v (g (F.φ (MvPowerSeries.X s)) * πi) := ⟨_, fun _ => rfl⟩

    have hR : admissibleThetaRest F ≤ admissibleThetaGt v g hnn θ := by
      have hm0 : maximalIdeal D ≤ admissibleThetaGt v g hnn 0 := fun d hd => by
        rw [admissibleThetaGt_mem]; simpa using hmpos d hd
      have hmul : admissibleThetaGt v g hnn 0 * admissibleThetaGe v g hnn θ ≤
          admissibleThetaGt v g hnn θ := by
        simpa using admissibleThetaGt_mul_le v g hnn 0 θ
      refine sup_le (sup_le ?_ ?_) ?_
      · refine le_trans (Ideal.mul_mono hm0 ?_) hmul
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hθx i
      · refine le_trans (Ideal.mul_mono hm0 ?_) hmul
        rw [Ideal.span_le]; rintro _ ⟨s, hs, rfl⟩
        rw [SetLike.mem_coe, admissibleThetaGe_mem]
        have h1 := hθt s
        rwa [admissibleThetaWeight_eq_one F ε s hs, mul_one] at h1
      · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨d, ⟨hd1, hd2⟩, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        show ((θ : ℝ) : WithTop ℝ) < v (g (F.φ (MvPowerSeries.monomial d (1 : ResidueField D))))
        refine hmonlt d θ (by nlinarith) fun _ => ?_
        have : (2 : ℝ) ≤ ∑ s, (d s : ℝ) := by exact_mod_cast hd2
        nlinarith
    have hsumnn : ∀ (f : Fin F.n → rootIdealField σ (ResidueField D)), (∀ j, 0 ≤ v (f j)) →
        0 ≤ v (∑ j, f j) := fun f hf =>
      Finset.sum_induction _ (fun z => 0 ≤ v z)
        (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b)) (by simp) fun j _ => hf j
    have hsumnn' : ∀ (f : Fin F.m → rootIdealField σ (ResidueField D)), (∀ j, 0 ≤ v (f j)) →
        0 ≤ v (∑ j, f j) := fun f hf =>
      Finset.sum_induction _ (fun z => 0 ≤ v z)
        (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b)) (by simp) fun j _ => hf j

    have hlinres : ∀ (α : Fin F.m → ResidueField D) (β : Fin F.n → ResidueField D),
        (∀ j, F.w j ≠ 1 → β j = 0) → ∀ z, z - admissibleThetaLinear F α β ∈ admissibleThetaRest F →
        admissibleThetaRes v (g z * πi) = ∑ i, ι (α i) * b i + ∑ j, ι (β j) * cS j := by
      intro α β hβ z hz
      have hL : g (admissibleThetaLinear F α β) * πi =
          ∑ i, g (F.φ (MvPowerSeries.C (α i))) * (g (F.x i) * πi) +
          ∑ j, g (F.φ (MvPowerSeries.C (β j))) * (g (F.φ (MvPowerSeries.X j)) * πi) := by
        simp only [admissibleThetaLinear, map_add, map_sum, map_mul, add_mul, Finset.sum_mul,
          mul_assoc]
      have hterm1 : ∀ i, 0 ≤ v (g (F.φ (MvPowerSeries.C (α i))) * (g (F.x i) * πi)) := fun i => by
        rw [v.map_mul]; exact add_nonneg (hnn _) (hxnn i)
      have hterm2 : ∀ j, 0 ≤ v (g (F.φ (MvPowerSeries.C (β j))) *
          (g (F.φ (MvPowerSeries.X j)) * πi)) := fun j => by
        by_cases hj : F.w j = 1
        · rw [v.map_mul]; exact add_nonneg (hnn _) (hynn j hj)
        · rw [hβ j hj]; simp
      have hLnn : 0 ≤ v (g (admissibleThetaLinear F α β) * πi) := by
        rw [hL]
        exact le_trans (le_min (hsumnn' _ hterm1) (hsumnn _ hterm2)) (v.map_add _ _)
      have hrest : 0 < v (g (z - admissibleThetaLinear F α β) * πi) := by
        have h1 := hR hz
        rw [admissibleThetaGt_mem] at h1
        have := (hsc _ 1).2 (by simpa using h1); simpa using this
      have e1 : g z * πi = g (admissibleThetaLinear F α β) * πi +
          g (z - admissibleThetaLinear F α β) * πi := by rw [map_sub]; ring
      rw [e1, admissibleThetaRes_add hLnn hrest.le, admissibleThetaRes_eq_zero hrest, add_zero, hL,
        admissibleThetaRes_add (hsumnn' _ hterm1) (hsumnn _ hterm2),
        admissibleThetaRes_sum _ _ (fun i _ => hterm1 i), admissibleThetaRes_sum _ _ (fun j _ => hterm2 j)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [admissibleThetaRes_mul (hnn _) (hxnn i), ← hι, hb]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : F.w j = 1
        · rw [admissibleThetaRes_mul (hnn _) (hynn j hj), ← hι, hcSdef]
        · rw [hβ j hj, map_zero, map_zero, map_zero, zero_mul, map_zero, zero_mul]
          exact admissibleThetaRes_eq_zero (by simp)

    have hdec : ∀ s, ∃ (α : Fin F.m → ResidueField D) (β : Fin F.n → ResidueField D),
        (∀ j, F.w j ≠ 1 → β j = 0) ∧
        (if F.w s = 1 then φ (Y (e s)) else φ (Y (e s)) - F.φ (MvPowerSeries.X s)) -
          admissibleThetaLinear F α β ∈ admissibleThetaRest F := by
      intro s
      split_ifs with h
      · exact admissibleTheta_decomp F (hY1 s h)
      · exact admissibleTheta_decomp F (hY2 s h)
    choose αd βd hβd hrd using hdec
    obtain ⟨c, hc⟩ : ∃ c : Fin F.n → v.residueField, ∀ s, c s = if F.w s = 1 then cS s else
        -(∑ i, ι (αd s i) * b i + ∑ j, ι (βd s j) * cS j) := ⟨_, fun _ => rfl⟩
    have hcS : ∀ β : Fin F.n → ResidueField D, (∀ j, F.w j ≠ 1 → β j = 0) →
        ∑ j, ι (β j) * c j = ∑ j, ι (β j) * cS j := by
      intro β hβ
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : F.w j = 1
      · rw [hc, if_pos hj]
      · rw [hβ j hj, map_zero, zero_mul, zero_mul]

    have hlead : ∀ (g0 : Fin F.m → ResidueField D)
        (P : (MvPowerSeries (Fin F.n) (ResidueField D))[X]), P.Monic →
        P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin F.n) (ResidueField D)))) =
          projectionCharpoly D F.φ (∑ i, F.φ (MvPowerSeries.C (g0 i)) * F.x i) →
        ∑ l ∈ Finset.range (P.natDegree + 1),
          admissibleLeadEval ι c F.w l (P.coeff (P.natDegree - l)) *
            (∑ i, ι (g0 i) * b i) ^ (P.natDegree - l) = 0 := by
      intro g0 P hPm hP
      obtain ⟨xg, hxg⟩ : ∃ xg, xg = ∑ i, F.φ (MvPowerSeries.C (g0 i)) * F.x i := ⟨_, rfl⟩
      rw [← hxg] at hP
      have hCH := admissibleParameters_eval₂_charpoly hD F.isProjection xg hP
      have hcoef : ∀ l ≤ P.natDegree, P.coeff (P.natDegree - l) ∈ F.centre.ideal l := by
        have h1 := (rootIdeal_mem_iff_coeff F.isProjection F.centre hPm hP 1).1
          (hxg ▸ admissibleTangent_sum_mem F g0)
        intro l hl; simpa using h1 l hl
      have hxgspan : xg ∈ Ideal.span (Set.range F.x) := by
        rw [hxg]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hxgnn : 0 ≤ v (g xg * πi) := by
        have h1 := hd1 (Ideal.mem_sup_left hxgspan)
        rw [admissibleThetaGe_mem] at h1
        have := (hsc (g xg) 1).1 (by simpa using h1); simpa using this
      have hxgres : admissibleThetaRes v (g xg * πi) = ∑ i, ι (g0 i) * b i := by
        have h1 := hlinres g0 0 (fun _ _ => rfl) xg (by
          have e1 : xg - admissibleThetaLinear F g0 0 = 0 := by
            rw [hxg]; simp [admissibleThetaLinear]
          rw [e1]; exact Ideal.zero_mem _)
        rw [h1]; simp
      have hcoefres : ∀ l ≤ P.natDegree, 0 ≤ v (g (F.φ (P.coeff (P.natDegree - l))) * πi ^ l) ∧
          admissibleThetaRes v (g (F.φ (P.coeff (P.natDegree - l))) * πi ^ l) =
            admissibleLeadEval ι c F.w l (P.coeff (P.natDegree - l)) := by
        intro l hl
        obtain ⟨a, ha⟩ : ∃ a, a = P.coeff (P.natDegree - l) := ⟨_, rfl⟩
        rw [← ha]
        have hal := hcoef l hl
        rw [← ha] at hal
        have hrest := admissibleLead_sub_mem_span F.w F.w_nonneg l hal
        have hrestv : ((θ * l : ℝ) : WithTop ℝ) < v (g (F.φ (a - admissibleLeadSum F.w l a))) := by
          have hle : Ideal.span ((fun d => (MvPowerSeries.monomial d (1 : ResidueField D) :
              MvPowerSeries (Fin F.n) (ResidueField D))) '' admissibleLeadRest F.w l) ≤
              (admissibleThetaGt v g hnn (θ * l)).comap F.φ := by
            rw [Ideal.span_le]
            rintro _ ⟨d, hd, rfl⟩
            simp only [SetLike.mem_coe, Ideal.mem_comap]
            show ((θ * l : ℝ) : WithTop ℝ) <
              v (g (F.φ (MvPowerSeries.monomial d (1 : ResidueField D))))
            refine hmonlt d (θ * l) (mul_le_mul_of_nonneg_left hd.1 hθpos.le) fun hsupp => ?_
            have h1 := admissibleLead_rest_ones F.w l d hd hsupp
            have h2 : (l : ℝ) < ∑ s, (d s : ℝ) := by exact_mod_cast h1
            nlinarith
          exact hle hrest
        have hmon : ∀ (d : Fin F.n →₀ ℕ) (r : ResidueField D),
            (MvPowerSeries.monomial d r : MvPowerSeries (Fin F.n) (ResidueField D)) =
              MvPowerSeries.C r * ∏ s, MvPowerSeries.X s ^ d s := by
          intro d r
          rw [centreIdeal_prod_X_pow, ← MvPowerSeries.monomial_zero_eq_C_apply,
            MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
        have hleadv : g (F.φ (admissibleLeadSum F.w l a)) * πi ^ l =
            ∑ d ∈ admissibleLeadExponents F.w l, g (F.φ (MvPowerSeries.C (MvPowerSeries.coeff d a))) *
              ∏ s, (g (F.φ (MvPowerSeries.X s)) * πi) ^ d s := by
          rw [admissibleLeadSum, map_sum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdl := ((admissibleLead_mem_exponents_iff F.w l d).1 hd).2
          rw [hmon, map_mul, map_mul, map_prod, map_prod, mul_assoc]
          congr 1
          simp only [map_pow]
          rw [← hdl, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ => (mul_pow _ _ _).symm
        have hfacnn : ∀ d ∈ admissibleLeadExponents F.w l, ∀ s,
            0 ≤ v ((g (F.φ (MvPowerSeries.X s)) * πi) ^ d s) := by
          intro d hd s
          by_cases hds : d s = 0
          · rw [hds, pow_zero, v.map_one]
          · rw [v.map_pow]
            exact nsmul_nonneg (hynn s (((admissibleLead_mem_exponents_iff F.w l d).1 hd).1 s hds)) _
        have htermnn : ∀ d ∈ admissibleLeadExponents F.w l,
            0 ≤ v (g (F.φ (MvPowerSeries.C (MvPowerSeries.coeff d a))) *
              ∏ s, (g (F.φ (MvPowerSeries.X s)) * πi) ^ d s) := by
          intro d hd
          rw [v.map_mul]
          exact add_nonneg (hnn _) (Finset.prod_induction _ (fun z => 0 ≤ v z)
            (fun a b ha hb => by rw [v.map_mul]; exact add_nonneg ha hb) (by simp)
            (fun s _ => hfacnn d hd s))
        have hleadnn : 0 ≤ v (g (F.φ (admissibleLeadSum F.w l a)) * πi ^ l) := by
          rw [hleadv]
          exact Finset.sum_induction _ (fun z => 0 ≤ v z)
            (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b)) (by simp) htermnn
        have hrestnn : 0 < v (g (F.φ (a - admissibleLeadSum F.w l a)) * πi ^ l) :=
          (hsc _ l).2 hrestv
        have e1 : g (F.φ a) * πi ^ l = g (F.φ (admissibleLeadSum F.w l a)) * πi ^ l +
            g (F.φ (a - admissibleLeadSum F.w l a)) * πi ^ l := by
          rw [map_sub, map_sub]; ring
        refine ⟨by rw [e1]; exact le_trans (le_min hleadnn hrestnn.le) (v.map_add _ _), ?_⟩
        rw [e1, admissibleThetaRes_add hleadnn hrestnn.le, admissibleThetaRes_eq_zero hrestnn,
          add_zero, hleadv, admissibleThetaRes_sum _ _ htermnn, admissibleLeadEval]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hprodnn : 0 ≤ v (∏ s, (g (F.φ (MvPowerSeries.X s)) * πi) ^ d s) :=
          Finset.prod_induction _ (fun z => 0 ≤ v z)
            (fun a b ha hb => by rw [v.map_mul]; exact add_nonneg ha hb) (by simp)
            (fun s _ => hfacnn d hd s)
        rw [admissibleThetaRes_mul (hnn _) hprodnn, ← hι, admissibleThetaRes_prod _ _
          (fun s _ => hfacnn d hd s), Finsupp.prod_fintype _ _ (fun s => pow_zero _)]
        congr 1
        refine Finset.prod_congr rfl fun s _ => ?_
        by_cases hds : d s = 0
        · rw [hds, pow_zero, pow_zero, admissibleThetaRes_one]
        · have hs1 := ((admissibleLead_mem_exponents_iff F.w l d).1 hd).1 s hds
          rw [admissibleThetaRes_pow (hynn s hs1), ← hcSdef, hc, if_pos hs1]

      have hsum0 : ∑ l ∈ Finset.range (P.natDegree + 1),
          (g (F.φ (P.coeff (P.natDegree - l))) * πi ^ l) * (g xg * πi) ^ (P.natDegree - l) = 0 := by
        have h1 := congrArg (fun t => g t * πi ^ P.natDegree) hCH
        simp only [map_zero, zero_mul] at h1
        rw [← h1, eval₂_eq_sum_range, map_sum, Finset.sum_mul, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hlρ : l ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        have hsub : P.natDegree + 1 - 1 - l = P.natDegree - l := by omega
        have hsub2 : P.natDegree - (P.natDegree - l) = l := by omega
        simp only [hsub, hsub2]
        rw [map_mul, map_pow, mul_pow]
        have hpow : πi ^ P.natDegree = πi ^ (P.natDegree - l) * πi ^ l := by
          rw [← pow_add, Nat.sub_add_cancel hlρ]
        rw [hpow]; ring
      have htnn : ∀ l ∈ Finset.range (P.natDegree + 1),
          0 ≤ v ((g (F.φ (P.coeff (P.natDegree - l))) * πi ^ l) * (g xg * πi) ^ (P.natDegree - l)) := by
        intro l hl
        have hlρ : l ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        rw [v.map_mul, v.map_pow]
        exact add_nonneg (hcoefres l hlρ).1 (nsmul_nonneg hxgnn _)
      have h2 := congrArg (admissibleThetaRes v) hsum0
      rw [admissibleThetaRes_sum _ _ htnn, admissibleThetaRes_eq_zero (by simp)] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlρ : l ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      rw [admissibleThetaRes_mul (hcoefres l hlρ).1 (by rw [v.map_pow]; exact nsmul_nonneg hxgnn _),
        (hcoefres l hlρ).2, admissibleThetaRes_pow hxgnn, hxgres]

    obtain ⟨N, hN⟩ := hφ.exists_reduction
    have hproj : projectionIdeal D φ ≤ Ideal.span (Set.range fun k => φ (Y k)) := by
      rw [projectionIdeal, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have h1 := Ideal.mem_map_of_mem φ (admissibleTheta_X_mem_span hY k)
      rw [Ideal.map_span, ← Set.range_comp] at h1
      exact h1
    have hred : maximalIdeal D ^ (N + 1) ≤
        Ideal.span (Set.range fun k => φ (Y k)) * maximalIdeal D ^ N := by
      rw [hN]; exact Ideal.mul_mono_left hproj
    have hL0 : ∀ s, admissibleThetaLinear F 0 (Pi.single s 1) = F.φ (MvPowerSeries.X s) := by
      intro s
      simp only [admissibleThetaLinear, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero,
        zero_add]
      rw [Finset.sum_eq_single s (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ s) h)]
      simp
    obtain ⟨α, hα⟩ : ∃ α : σ → Fin F.m → ResidueField D, ∀ k, α k = αd (e.symm k) :=
      ⟨_, fun _ => rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : σ → Fin F.n → ResidueField D, ∀ k, β k =
        if F.w (e.symm k) = 1 then βd (e.symm k) else βd (e.symm k) + Pi.single (e.symm k) 1 :=
      ⟨_, fun _ => rfl⟩
    have hlin : ∀ k, φ (Y k) - (∑ i, F.φ (MvPowerSeries.C (α k i)) * F.x i +
        ∑ j, F.φ (MvPowerSeries.C (β k j)) * F.φ (MvPowerSeries.X j)) ∈ maximalIdeal D ^ 2 := by
      intro k
      refine admissibleThetaRest_le F ?_
      show φ (Y k) - admissibleThetaLinear F (α k) (β k) ∈ _
      have hk : Y k = Y (e (e.symm k)) := by rw [Equiv.apply_symm_apply]
      have hr := hrd (e.symm k)
      rw [hα, hβ]
      by_cases hs : F.w (e.symm k) = 1
      · rw [if_pos hs] at hr ⊢; rw [hk]; exact hr
      · rw [if_neg hs] at hr ⊢
        have e1 := admissibleThetaLinear_add F (αd (e.symm k)) 0 (βd (e.symm k))
          (Pi.single (e.symm k) 1)
        rw [add_zero] at e1
        rw [e1, hL0, hk]
        convert hr using 1
        ring
    have hval : ∀ k, ∑ i, ι (α k i) * b i + ∑ j, ι (β k j) * c j = 0 := by
      intro k
      rw [hα, hβ]
      by_cases hs : F.w (e.symm k) = 1
      · rw [if_pos hs, hcS _ (hβd _)]
        have hr := hrd (e.symm k)
        rw [if_pos hs] at hr
        rw [← hlinres _ _ (hβd _) _ hr]
        have h1 := hYv (e.symm k)
        rw [admissibleThetaWeight_eq_one F ε _ hs] at h1
        have h3 : ((θ * ((1 : ℕ) : ℝ) : ℝ) : WithTop ℝ) < v (g (φ (Y (e (e.symm k))))) :=
          lt_of_lt_of_le (by rw [WithTop.coe_lt_coe]; simpa using hθ1) h1
        have h4 := (hsc _ 1).2 h3
        rw [pow_one] at h4
        exact admissibleThetaRes_eq_zero h4
      · rw [if_neg hs]
        have hsum : ∑ j, ι (((βd (e.symm k) + Pi.single (e.symm k) (1 : ResidueField D)) :
            Fin F.n → ResidueField D) j) * c j =
            ∑ j, ι (βd (e.symm k) j) * c j + c (e.symm k) := by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (e.symm k) (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp
        rw [hsum, hcS _ (hβd _), hc, if_neg hs]
        ring
    obtain ⟨hb0, hc0⟩ :=
      admissibleTangent_eq_zero hD F ι b c hlead (fun k => φ (Y k)) hred α β hlin hval
    have hres1 : admissibleThetaRes v (π * πi) = 1 := by
      rw [hπidef, mul_inv_cancel₀ hπ0, admissibleThetaRes_one]
    rcases j0 with i | s
    · have h1 := congr_fun hb0 i
      rw [hb, show g (F.x i) = π by rw [hπdef]; simp [hgen_def], hres1] at h1
      exact one_ne_zero h1
    · have hs : F.w s = 1 := by
        by_contra hs
        have h1 := hstrict s hs
        have h2 := hθval
        simp only [hgen_def, hgw_def, Sum.elim_inr] at h2
        rw [h2] at h1
        exact lt_irrefl _ h1
      have h1 := congr_fun hc0 s
      rw [hc, if_pos hs, hcSdef, show g (F.φ (MvPowerSeries.X s)) = π by rw [hπdef]; simp [hgen_def],
        hres1] at h1
      exact one_ne_zero h1

  have hle : F.ideal 1 ≤ admissibleThetaGe v g hnn 1 := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hgen.1 i
    · rw [Ideal.map_le_iff_le_comap, WeightedProjection.centre, Centre.ideal, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, admissibleThetaGe_mem]
      simp only [Centre.standard] at hb ⊢
      rw [familyMonomial, centreIdeal_prod_X_pow, admissibleTheta_val_monomial]
      refine le_trans ?_ (admissibleTheta_nsmul_sum_le Finset.univ b _ F.w fun s _ => hgen.2 s)
      exact_mod_cast hb
  exact hle hz

end Theta

end LocalInvariant

end LargeCharacteristic

end
