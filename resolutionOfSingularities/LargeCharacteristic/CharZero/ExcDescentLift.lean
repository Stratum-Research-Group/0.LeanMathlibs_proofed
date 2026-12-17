import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.ClassDDLift
import LargeCharacteristic.CharZero.ExcDescentCompletion
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.Descent.LiftApprox
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Excellent.Descent.Denominator
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.LocalInvariant.CharSystem

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

section Helpers

private theorem excDescentLift_map_weightedMonomialIdeal {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) {e : ℕ} (Y : Fin e → A) (w : Fin e → ℝ) (a : ℝ) :
    (weightedMonomialIdeal Y w a).map φ = weightedMonomialIdeal (fun j => φ (Y j)) w a := by
  unfold weightedMonomialIdeal
  rw [Ideal.map_span]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simp [map_prod, map_pow]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, ⟨b, hb, rfl⟩, by simp [map_prod, map_pow]⟩

private theorem excDescentLift_constantCoeff_familyMonomial {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {b : σ →₀ ℕ} (hb : b ≠ 0) :
    MvPowerSeries.constantCoeff (familyMonomial C.Y b) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    exact hb (Finsupp.ext fun s => by simpa using (not_exists.mp h) s)
  unfold familyMonomial
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  rw [map_pow, mem_seriesMaximalIdeal.1 (C.isParameters.mem_maximalIdeal s), zero_pow hs]

private theorem excDescentLift_linearPart_mem_span {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) {a : ℝ} (ha : 0 < a) {g : MvPowerSeries σ k} (hg : g ∈ C.ideal a) :
    MvPowerSeries.constantCoeff g = 0 ∧
      linearPart g ∈ Submodule.span k ((fun s => linearPart (C.Y s)) '' {s | a ≤ C.w s}) := by
  classical
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hab, rfl⟩ := hx
    have hb : b ≠ 0 := by
      rintro rfl
      rw [exponentWeight_zero] at hab
      linarith
    refine ⟨excDescentLift_constantCoeff_familyMonomial C hb, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra h
      exact hb (Finsupp.ext fun s => by simpa using (not_exists.mp h) s)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + Finsupp.single s 1 :=
      ⟨b - Finsupp.single s 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))).symm⟩
    rw [familyMonomial_add, familyMonomial_single]
    by_cases hb' : b' = 0
    · subst hb'
      rw [familyMonomial_zero, one_mul]
      rw [zero_add, exponentWeight_single] at hab
      exact Submodule.subset_span ⟨s, hab, rfl⟩
    · rw [mul_comm, liftProjection_linearPart_mul _ _ (excDescentLift_constantCoeff_familyMonomial C hb'),
        mem_seriesMaximalIdeal.1 (C.isParameters.mem_maximalIdeal s), zero_smul]
      exact Submodule.zero_mem _
  | zero =>
    refine ⟨map_zero _, ?_⟩
    rw [← linearPartMap_apply, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨by rw [map_add, hx.1, hy.1, add_zero], ?_⟩
    rw [← linearPartMap_apply, map_add, linearPartMap_apply, linearPartMap_apply]
    exact Submodule.add_mem _ hx.2 hy.2
  | smul h x _ hx =>
    refine ⟨by rw [smul_eq_mul, map_mul, hx.1, mul_zero], ?_⟩
    rw [smul_eq_mul, liftProjection_linearPart_mul _ _ hx.1]
    exact Submodule.smul_mem _ _ hx.2

private theorem excDescentLift_psi_le {N : ℕ} (g : Gauge N) {σ k : Type*} [Fintype σ] [Field k]
    (C : Centre σ k) (w : σ → ℝ)
    (hX : ∀ s, (MvPowerSeries.X s : MvPowerSeries σ k) ∈ C.ideal (w s)) :
    g.psi w ≤ g.psi C.w := by
  classical
  have hall : ∀ S : Finset σ, S.card ≤
      (S.biUnion fun s => Finset.univ.filter fun j => w s ≤ C.w j).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    have hbU : (S.biUnion fun s => Finset.univ.filter fun j => w s ≤ C.w j) =
        Finset.univ.filter fun j => S.inf' hS w ≤ C.w j := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, hj⟩
        exact (Finset.inf'_le w hs).trans hj
      · intro hj
        obtain ⟨s, hs, hsa⟩ := Finset.exists_mem_eq_inf' hS w
        exact ⟨s, hs, hsa ▸ hj⟩
    rw [hbU]
    by_cases ha : S.inf' hS w ≤ 0
    · rw [Finset.filter_true_of_mem fun j _ => ha.trans (C.nonneg j)]
      exact Finset.card_le_univ S
    · rw [not_le] at ha
      set T : Finset (σ → k) := (Finset.univ.filter fun j => S.inf' hS w ≤ C.w j).image
        fun j => linearPart (C.Y j) with hT
      have hmem : ∀ s ∈ S, (Pi.single s 1 : σ → k) ∈ Submodule.span k (T : Set (σ → k)) := by
        intro s hs
        have hXs : (MvPowerSeries.X s : MvPowerSeries σ k) ∈ C.ideal (S.inf' hS w) :=
          C.ideal_antitone (Finset.inf'_le w hs) (hX s)
        have h2 := (excDescentLift_linearPart_mem_span C ha hXs).2
        rw [linearPart_X] at h2
        refine Submodule.span_mono ?_ h2
        rintro _ ⟨j, hj, rfl⟩
        simp only [hT, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
        exact ⟨j, hj, rfl⟩
      have hli : LinearIndependent k (fun s : S => (Pi.single (s : σ) 1 : σ → k)) :=
        (Pi.linearIndependent_single_one σ k).comp (fun s : S => (s : σ)) Subtype.val_injective
      have hc := linearIndependent_le_span' _ hli (T : Set (σ → k))
        (by rintro _ ⟨s, rfl⟩; exact hmem s s.2)
      rw [Cardinal.mk_coe_finset] at hc
      simp only [Finset.coe_sort_coe, Fintype.card_coe] at hc
      have hc' : S.card ≤ T.card := by exact_mod_cast hc
      exact hc'.trans Finset.card_image_le
  obtain ⟨π, hπinj, hπ⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun s => Finset.univ.filter fun j => w s ≤ C.w j)).1 hall
  let e := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj)
  have he : ∀ s, w s ≤ C.w (e s) := fun s => by
    show w s ≤ C.w (π s)
    simpa using hπ s
  show (⨆ ι : σ ↪ Fin N, ∑ s, g.c (ι s) * w s) ≤ g.psi C.w
  rcases isEmpty_or_nonempty (σ ↪ Fin N) with hE | hE
  · rw [Real.iSup_of_isEmpty]
    exact g.psi_nonneg C.nonneg
  · refine ciSup_le fun ι => ?_
    calc ∑ s, g.c (ι s) * w s ≤ ∑ s, g.c (ι s) * C.w (e s) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (he s) (g.pos _).le
      _ = ∑ t, g.c (ι (e.symm t)) * C.w t := by
          rw [← Equiv.sum_comp e (fun t => g.c (ι (e.symm t)) * C.w t)]
          simp
      _ ≤ g.psi C.w := g.sum_le_psi C.w (e.symm.toEmbedding.trans ι)

private theorem excDescentLift_weightedMonomialIdeal_le_span {O : Type*} [CommRing O] {e : ℕ}
    (Y : Fin e → O) (w : Fin e → ℝ) {a : ℝ} (ha : 0 < a) :
    weightedMonomialIdeal Y w a ≤ Ideal.span (Set.range Y) := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨b, hab, rfl⟩
  have hb : ∃ j, b j ≠ 0 := by
    by_contra h
    have h0 : ∀ j, b j = 0 := fun j => by simpa using (not_exists.mp h) j
    simp [h0] at hab
    linarith
  obtain ⟨j, hj⟩ := hb
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j)) _
    (Nat.pos_of_ne_zero hj))

private theorem excDescentLift_prod_mem_ideal {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {e : ℕ} (T : Fin e → σ) (b : Fin e →₀ ℕ) :
    ∏ j, C.Y (T j) ^ b j ∈ C.ideal (∑ j, (b j : ℝ) * C.w (T j)) := by
  classical
  have hpow : ∀ (s : σ) (r : ℕ), C.Y s ^ r ∈ C.ideal ((r : ℝ) * C.w s) := by
    intro s r
    induction r with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | succ r ih =>
      rw [pow_succ]
      have h := C.ideal_mul_le ((r : ℝ) * C.w s) (C.w s) (Ideal.mul_mem_mul ih (C.Y_mem_ideal s))
      rwa [show (r : ℝ) * C.w s + C.w s = ((r + 1 : ℕ) : ℝ) * C.w s by push_cast; ring] at h
  have key : ∀ S : Finset (Fin e),
      ∏ j ∈ S, C.Y (T j) ^ b j ∈ C.ideal (∑ j ∈ S, (b j : ℝ) * C.w (T j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, C.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact C.ideal_mul_le _ _ (Ideal.mul_mem_mul (hpow (T a) (b a)) ih)
  exact key Finset.univ

end Helpers

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem invariantLift_exists_approx (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x₀ : Fin m → Completion O) (Y₀ : Fin e → Completion O)
    (u₀ : Fin f → Completion O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) x₀ Y₀ u₀ w) :
    ∃ (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O),
      (∀ i, algebraMap O (Completion O) (x i) - x₀ i ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g 1) ∧
      (∀ j, algebraMap O (Completion O) (Y j) - Y₀ j ∈
        maximalIdeal (Completion O) * ClassDD.dIdeal (Completion O) g (w j)) ∧
      (∀ i, algebraMap O (Completion O) (u i) - u₀ i ∈ maximalIdeal (Completion O) ^ 2) := by
  exact LargeCharacteristic.Descent.liftApprox_exists g hdesc x₀ Y₀ u₀ w hL

theorem invariantLift_of_completion (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) (fun i => algebraMap O (Completion O) (u i)) w) :
    IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  classical
  have : IsNoetherianRing (Completion O) := LargeCharacteristic.CharZero.completion_isNoetherianRing O
  have hcm : ∀ I : Ideal O, (I.map (algebraMap O (Completion O))).comap
      (algebraMap O (Completion O)) = I := fun I => flatLocal_comap_map_eq (B := Completion O) I
  obtain ⟨hw, hspan, hrank, hdim, hid, hcen, hrel⟩ := hL
  refine ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u)).map
        (algebraMap O (Completion O)) = maximalIdeal (Completion O) := by
      rw [Ideal.map_span, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp,
        ← Set.range_comp]
      exact hspan
    rw [← hcm (Ideal.span _), h1, IsLocalRing.maximalIdeal_comap]
  · rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
      ← AdicCompletion.spanFinrank_maximalIdeal_eq,
      IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact hrank
  · rw [← LargeCharacteristic.CharZero.completion_ringKrullDim O]
    exact hdim
  · intro a ha ha'
    have h1 : (Ideal.span (Set.range x) ⊔ weightedMonomialIdeal Y (fun j => (w j : ℝ)) a).map
        (algebraMap O (Completion O)) = ClassDD.dIdeal (Completion O) g a := by
      rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, excDescentLift_map_weightedMonomialIdeal,
        hid a ha ha']
      rfl
    show (ClassDD.dIdeal (Completion O) g a).comap (algebraMap O (Completion O)) = _
    rw [← h1, hcm]
  · have h1 : (Ideal.span (Set.range x ∪ Set.range Y)).map (algebraMap O (Completion O)) =
        ClassDD.pStar (Completion O) g := by
      rw [Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp, hcen]
      rfl
    show (ClassDD.pStar (Completion O) g).comap (algebraMap O (Completion O)) = _
    rw [← h1, hcm]
  · intro i
    obtain ⟨c, hc, hrelc⟩ := hrel i
    let II : ℕ → Ideal O := fun l =>
      weightedMonomialIdeal Y (fun j => (w j : ℝ)) l * Ideal.span {x i ^ (mu O - l)}
    let J : Ideal O := ⨆ l ∈ Finset.Icc 1 (mu O), II l
    have hmem : x i ^ mu O ∈ J := by
      rw [← hcm J, Ideal.mem_comap, map_pow]
      have h2 : algebraMap O (Completion O) (x i) ^ mu O =
          -∑ l ∈ Finset.Icc 1 (mu O), c l * algebraMap O (Completion O) (x i) ^ (mu O - l) :=
        eq_neg_of_add_eq_zero_left hrelc
      rw [h2]
      refine (Ideal.neg_mem_iff _).mpr (Ideal.sum_mem _ fun l hl => ?_)
      have hle : (II l).map (algebraMap O (Completion O)) ≤
          J.map (algebraMap O (Completion O)) :=
        Ideal.map_mono (le_iSup₂_of_le (f := fun l _ => II l) l hl le_rfl)
      apply hle
      rw [Ideal.map_mul, excDescentLift_map_weightedMonomialIdeal, Ideal.map_span,
        Set.image_singleton, map_pow]
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
      exact Ideal.mul_mem_mul (hc l hl1 hl2) (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at hmem
    obtain ⟨μf, hμf⟩ := hmem
    choose z hz hzx using fun l => Ideal.mem_mul_span_singleton.mp (μf l).2
    refine ⟨fun l => -z l, fun l _ _ => (Ideal.neg_mem_iff _).mpr (hz l), ?_⟩
    rw [← hμf]
    simp only [neg_mul, Finset.sum_neg_distrib, hzx]
    exact add_neg_cancel _

theorem isInvariantLift_of_map_completion (g : Gauge (d + 2)) (hg : GoodLarge g)
    (hO : Excellent.ExcLocal k d O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ)
    (hL : IsInvariantLift (mu O) (ClassDD.dIdeal (Completion O) g)
      (ClassDD.pStar (Completion O) g) (fun i => algebraMap O (Completion O) (x i))
      (fun j => algebraMap O (Completion O) (Y j)) (fun i => algebraMap O (Completion O) (u i)) w) :
    IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  exact LargeCharacteristic.CharZero.invariantLift_of_completion g hg hO x Y u w hL

theorem exists_optimal_weightedProjection_of_lift (g : Gauge (d + 2)) (hg : GoodLarge g)
    (hO : Excellent.ExcLocal k d O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) :
    ∃ (F : WeightedProjection (Completion O)) (σ : Fin F.n ≃ Fin e ⊕ Fin f),
      (∀ s, F.φ (MvPowerSeries.X s) = algebraMap O (Completion O) (Sum.elim Y u (σ s))) ∧
      (∀ s, F.w s = Sum.elim (fun j => (w j : ℝ)) (fun _ => 0) (σ s)) ∧
      (∃ hm : F.m = m, ∀ i : Fin m, F.x (Fin.cast hm.symm i) = algebraMap O (Completion O) (x i)) ∧
      ENNReal.ofReal (g.psi F.w) = inv g O := by
  classical
  obtain ⟨hw, hspan, -, hdim, hideal, -, heq⟩ := hL
  have hD : IsClassDD (Completion O) := LargeCharacteristic.CharZero.isClassDD_completion hO
  have : IsNoetherianRing (Completion O) := hD.isNoetherianRing
  have : CharZero (ResidueField (Completion O)) :=
    charZero_of_injective_ringHom ((residue (Completion O)).comp
      ((algebraMap O (Completion O)).comp (algebraMap k O))).injective
  obtain ⟨ι, hι⟩ := LargeCharacteristic.CharZero.exists_coefficientField (D := Completion O)
  set ι0 := algebraMap O (Completion O) with hι0
  let σ : Fin (e + f) ≃ Fin e ⊕ Fin f := finSumFinEquiv.symm
  let t : Fin (e + f) → Completion O := fun s => ι0 (Sum.elim Y u (σ s))
  have htY : ∀ j, t (σ.symm (Sum.inl j)) = ι0 (Y j) := fun j => by simp [t]
  have htu : ∀ j, t (σ.symm (Sum.inr j)) = ι0 (u j) := fun j => by simp [t]
  have hrt : Set.range t = ι0 '' (Set.range Y ∪ Set.range u) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      rcases hs : σ s with j | j
      · exact ⟨Y j, Or.inl ⟨j, rfl⟩, by simp [t, hs]⟩
      · exact ⟨u j, Or.inr ⟨j, rfl⟩, by simp [t, hs]⟩
    · rintro ⟨_, (⟨j, rfl⟩ | ⟨j, rfl⟩), rfl⟩
      · exact ⟨_, htY j⟩
      · exact ⟨_, htu j⟩
  have hspanD : Ideal.span (Set.range (fun i => ι0 (x i)) ∪ Set.range t) =
      maximalIdeal (Completion O) := by
    have hmap : (Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u)).map ι0 =
        maximalIdeal (Completion O) := by
      rw [hspan]
      exact liftProjection_map_maximalIdeal_completion O
    rw [← hmap, Ideal.map_span, hrt]
    congr 1
    simp only [Set.image_union, ← Set.range_comp, Set.union_assoc]
    rfl
  have hcoef : ∀ l : ℕ, 1 ≤ l →
      (weightedMonomialIdeal Y (fun j => (w j : ℝ)) l).map ι0 ≤ Ideal.span (Set.range t) := by
    intro l hl
    rw [Ideal.map_le_iff_le_comap]
    refine (excDescentLift_weightedMonomialIdeal_le_span Y _ (by exact_mod_cast hl)).trans ?_
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [← htY j]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hnil : ∀ i, ∃ r : ℕ, ι0 (x i) ^ r ∈ Ideal.span (Set.range t) := by
    intro i
    obtain ⟨c, hc, hxi⟩ := heq i
    refine ⟨mu O, ?_⟩
    have h1 : ι0 (x i) ^ mu O = -∑ l ∈ Finset.Icc 1 (mu O), ι0 (c l) * ι0 (x i) ^ (mu O - l) := by
      have h2 := congrArg ι0 hxi
      rw [map_add, map_pow, map_sum, map_zero] at h2
      simp only [map_mul, map_pow] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [h1]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
    obtain ⟨hl1, hlμ⟩ := Finset.mem_Icc.mp hl
    exact hcoef l hl1 (Ideal.mem_map_of_mem ι0 (hc l hl1 hlμ))
  have hdimD : ringKrullDim (Completion O) = ((e + f : ℕ) : WithBot ℕ∞) :=
    (LargeCharacteristic.CharZero.completion_ringKrullDim O).trans hdim
  obtain ⟨Φ, -, hΦX, hproj, hsurj⟩ :=
    liftProjection_exists_projection ι hι hdimD t (fun i => ι0 (x i)) hspanD hnil
  obtain ⟨fs, hfs⟩ := LocalInvariant.exists_isCharacteristicSystem hproj (fun i => ι0 (x i))
  let w' : Fin (e + f) → ℝ := fun s => Sum.elim (fun j => (w j : ℝ)) (fun _ => 0) (σ s)
  have hw' : ∀ s, 0 ≤ w' s := by
    intro s
    simp only [w']
    rcases σ s with j | j
    · simp only [Sum.elim_inl]
      exact_mod_cast (hw j).1.le
    · simp only [Sum.elim_inr, le_refl]
  have hw'1 : ∀ s, w' s ≤ 1 := by
    intro s
    simp only [w']
    rcases σ s with j | j
    · simp only [Sum.elim_inl]
      exact_mod_cast (hw j).2
    · simp only [Sum.elim_inr, zero_le_one]
  have hadm : fs.Admissible 0 (Centre.standard w' hw') := by
    refine liftProjection_admissible_of_monic hproj _ hfs _ hw'1 (mu O) fun i => ?_
    obtain ⟨c, hc, hxi⟩ := heq i
    refine ⟨fun l => ι0 (c l), fun l hl1 hlμ => ?_, ?_⟩
    · have hmap : (weightedMonomialIdeal Y (fun j => (w j : ℝ)) l).map ι0 ≤
          ((Centre.standard w' hw').ideal l).map Φ := by
        rw [weightedMonomialIdeal, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨b, hab, rfl⟩, rfl⟩
        have hY : ∀ j, ι0 (Y j) = Φ (MvPowerSeries.X (σ.symm (Sum.inl j))) := fun j => by
          rw [hΦX, htY]
        simp only [map_prod, map_pow, hY]
        rw [show (∏ x, Φ (MvPowerSeries.X (σ.symm (Sum.inl x))) ^ b x) =
          Φ (∏ x, MvPowerSeries.X (σ.symm (Sum.inl x)) ^ b x) by simp [map_prod, map_pow]]
        refine Ideal.mem_map_of_mem Φ ((Centre.standard w' hw').ideal_antitone ?_
          (excDescentLift_prod_mem_ideal (Centre.standard w' hw') (fun j => σ.symm (Sum.inl j)) b))
        simpa [Centre.standard, w'] using hab
      exact hmap (Ideal.mem_map_of_mem ι0 (hc l hl1 hlμ))
    · have h2 := congrArg ι0 hxi
      rw [map_add, map_pow, map_sum, map_zero] at h2
      simpa only [map_mul, map_pow] using h2
  let F : WeightedProjection (Completion O) :=
    ⟨e + f, Φ, hproj, w', hw', m, fun i => ι0 (x i), hsurj, fs, hfs, hadm⟩
  refine ⟨F, σ, fun s => hΦX s, fun s => rfl, ⟨rfl, fun i => rfl⟩, ?_⟩
  refine le_antisymm ?_ (show ClassDD.inv (Completion O) g ≤ _ from
    iInf_le (fun F : WeightedProjection (Completion O) => ENNReal.ofReal (g.psi F.w)) F)
  have hred := LocalInvariant.isReductionProjection_of_admissible hD hproj hsurj hfs hadm
  have hef : e + f ≤ d + 1 := by
    have h2 := hO.dim_le
    rw [hdim] at h2
    exact_mod_cast h2
  have hdimN : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [hdimD]
    exact_mod_cast (by omega : e + f < d + 2)
  have hinv := LargeCharacteristic.CharZero.ClassDD.inv_eq_inv hD g hg hdimN hred hsurj hfs
  have hne : fs.inv g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fs.inv_le g hadm)
  obtain ⟨cs, vs, hopt⟩ :=
    LargeCharacteristic.CharZero.MonicSystem.exists_isOptimal fs g hg (by simp; omega) hne
  have hX : ∀ s, (MvPowerSeries.X s : MvPowerSeries (Fin (e + f)) (ResidueField (Completion O))) ∈
      vs.ideal (w' s) := by
    intro s
    obtain ⟨r, rfl⟩ := σ.symm.surjective s
    rcases r with j | j
    · have hw0 : (0 : ℝ) < w j := by exact_mod_cast (hw j).1
      have hw1 : (w j : ℝ) ≤ 1 := by exact_mod_cast (hw j).2
      have hws : w' (σ.symm (Sum.inl j)) = w j := by simp [w']
      rw [hws]
      refine liftProjection_mem_ideal_of_mem hproj _ hfs hopt.1 hw0.le hw1 ?_
      rw [← LargeCharacteristic.CharZero.ClassDD.dIdeal_eq hD g hg hdimN hred hsurj hfs hopt hw0 hw1,
        hΦX, htY]
      have hYmem : Y j ∈ ideal g O (w j) := by
        rw [hideal _ hw0 hw1]
        refine Ideal.mem_sup_right (Ideal.subset_span ⟨Finsupp.single j 1, ?_, ?_⟩)
        · simp [Finsupp.single_apply]
        · simp [Finsupp.single_apply]
      exact hYmem
    · have hws : w' (σ.symm (Sum.inr j)) = 0 := by simp [w']
      rw [hws, vs.ideal_of_nonpos le_rfl]
      exact Submodule.mem_top
  have hpsi := excDescentLift_psi_le g vs w' hX
  show ENNReal.ofReal (g.psi w') ≤ ClassDD.inv (Completion O) g
  rw [hinv, ← hopt.2]
  exact ENNReal.ofReal_le_ofReal hpsi

theorem exists_lift (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdesc : DescentAt g O) :
    ∃ (m e f : ℕ) (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (w : Fin e → ℚ),
      IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w := by
  classical
  have hD : IsClassDD (Completion O) := LargeCharacteristic.CharZero.isClassDD_completion hO
  have : CharZero (ResidueField (Completion O)) :=
    charZero_of_injective_ringHom ((residue (Completion O)).comp
      ((algebraMap O (Completion O)).comp (algebraMap k O))).injective
  have hdimN : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [LargeCharacteristic.CharZero.completion_ringKrullDim O]
    exact lt_of_le_of_lt hO.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
  obtain ⟨m, e, f, x₀, Y₀, u₀, w, hL₀⟩ := classDDLift_exists hD g hg hdimN
  obtain ⟨x, Y, u, hx, hY, hu⟩ :=
    LargeCharacteristic.CharZero.invariantLift_exists_approx g hg hO hdesc x₀ Y₀ u₀ w hL₀
  exact ⟨m, e, f, x, Y, u, w, LargeCharacteristic.CharZero.invariantLift_of_completion g hg hO x Y u w
    (classDDLift_of_sub_mem hD g x₀ _ Y₀ _ u₀ _ w hL₀ hx hY hu)⟩

private theorem excDescentLift_psi_eq (g : Gauge (d + 2)) (hg : GoodLarge g)
    (hO : Excellent.ExcLocal k d O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) :
    ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = inv g O := by
  classical
  obtain ⟨F, σ, -, hFw, -, hpsi⟩ :=
    LargeCharacteristic.CharZero.exists_optimal_weightedProjection_of_lift g hg hO x Y u w hL
  obtain ⟨hw0, -, -, hdim, -⟩ := hL
  have hef : e + f ≤ d + 1 := by
    have h2 := hO.dim_le
    rw [hdim] at h2
    exact_mod_cast h2
  have hw : F.w = Sum.elim (fun j => (w j : ℝ)) (0 : Fin f → ℝ) ∘ σ := funext fun s => by
    rw [hFw s]
    rfl
  rw [← hpsi, hw, Gauge.psi_comp_equiv, Gauge.psi_sum_elim_zero]
  · intro j
    exact_mod_cast (hw0 j).1.le
  · simp only [Fintype.card_fin]
    omega

theorem den_spec (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) (j : Fin e) :
    ∃ z : ℤ, (den g (inv g O) : ℚ) * w j = z := by
  exact LargeCharacteristic.Excellent.Descent.den_spec_of_psi_eq g hO x Y u w hL
    (excDescentLift_psi_eq g hg hO x Y u w hL) j

theorem psi_eq_inv_of_lift (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (hdesc : DescentAt g O) {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
    (w : Fin e → ℚ) (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u w) :
    ENNReal.ofReal (g.psi fun j => (w j : ℝ)) = inv g O := by
  exact excDescentLift_psi_eq g hg hO x Y u w hL

end LargeCharacteristic.CharZero

end
