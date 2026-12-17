import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RationalModuloRestriction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

section
variable {K : Type u} [Field K] {σ : Type}

def VanishesBelowDegree (n : ℕ) (H : MvPowerSeries σ K) : Prop := ∀ d : σ →₀ ℕ, d.degree < n → coeff d H = 0

lemma vanishesBelowDegree_add {n : ℕ} {H H' : MvPowerSeries σ K} (h : VanishesBelowDegree n H) (h' : VanishesBelowDegree n H') : VanishesBelowDegree n (H + H') := by
  intro d hd
  rw [map_add, h d hd, h' d hd, add_zero]

lemma vanishesBelowDegree_neg {n : ℕ} {H : MvPowerSeries σ K} (h : VanishesBelowDegree n H) : VanishesBelowDegree n (-H) := by
  intro d hd
  rw [map_neg, h d hd, neg_zero]

lemma vanishesBelowDegree_zero {n : ℕ} : VanishesBelowDegree n (0 : MvPowerSeries σ K) := fun d _ => by simp

lemma vanishesBelowDegree_mul {a b : ℕ} {H H' : MvPowerSeries σ K} (h : VanishesBelowDegree a H) (h' : VanishesBelowDegree b H') :
    VanishesBelowDegree (a + b) (H * H') := by
  classical
  intro d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  replace hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < a
  · rw [h x.1 h1, zero_mul]
  · rw [h' x.2 (by omega), mul_zero]

lemma vanishesBelowDegree_mul_left {n : ℕ} (G : MvPowerSeries σ K) {H : MvPowerSeries σ K} (h : VanishesBelowDegree n H) : VanishesBelowDegree n (G * H) := by
  have := vanishesBelowDegree_mul (a := 0) (b := n) (H := G) (fun d hd => absurd hd (Nat.not_lt_zero _)) h
  simpa using this

lemma vanishesBelowDegree_mul_right {n : ℕ} {H : MvPowerSeries σ K} (G : MvPowerSeries σ K) (h : VanishesBelowDegree n H) : VanishesBelowDegree n (H * G) := by
  rw [mul_comm]
  exact vanishesBelowDegree_mul_left G h

lemma vanishesBelowDegree_pow {n : ℕ} {H : MvPowerSeries σ K} (h : VanishesBelowDegree n H) : ∀ j : ℕ, VanishesBelowDegree (n * (j + 1)) (H ^ (j + 1))
  | 0 => by simpa using h
  | j + 1 => by
    rw [pow_succ]
    have := vanishesBelowDegree_mul (vanishesBelowDegree_pow h j) h
    rwa [show n * (j + 1) + n = n * (j + 1 + 1) by ring] at this

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}
variable (A : Subalgebra k K) (T : K) (hT : T ∈ A)

noncomputable def rescaleMap : MvPowerSeries σ A →+* MvPowerSeries σ K :=
  (MvPowerSeries.map A.val.toRingHom).comp (rescale (fun _ => (⟨T, hT⟩ : A)))

lemma coeff_rescaleMap (F : MvPowerSeries σ A) (d : σ →₀ ℕ) :
    coeff d (rescaleMap A T hT F) = T ^ d.degree * ((coeff d F : A) : K) := by
  simp only [rescaleMap, RingHom.comp_apply, coeff_map, coeff_rescale, map_mul]
  congr 1
  rw [Finsupp.prod, map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp

lemma rescaleMap_C (a : A) : rescaleMap (σ := σ) A T hT (C a) = C (a : K) := by
  classical
  ext d
  rw [coeff_rescaleMap, coeff_C, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

lemma rescaleMap_X (i : σ) : rescaleMap A T hT (X i) = C T * X i := by
  classical
  ext d
  rw [coeff_rescaleMap, coeff_C_mul, coeff_X, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

def AgreesWithRescaleBelow (n : ℕ) (F : MvPowerSeries σ K) : Prop :=
  ∃ L : MvPowerSeries σ A, ∃ H, VanishesBelowDegree n H ∧ F = rescaleMap A T hT L + H

variable {A T hT}

lemma agreesWithRescaleBelow_of_mem_range {n : ℕ} {F : MvPowerSeries σ K} (h : F ∈ (rescaleMap (σ := σ) A T hT).range) : AgreesWithRescaleBelow A T hT n F := by
  obtain ⟨L, rfl⟩ := h
  exact ⟨L, 0, vanishesBelowDegree_zero, by rw [add_zero]⟩

lemma agreesWithRescaleBelow_add {n : ℕ} {F G : MvPowerSeries σ K} (hF : AgreesWithRescaleBelow A T hT n F) (hG : AgreesWithRescaleBelow A T hT n G) :
    AgreesWithRescaleBelow A T hT n (F + G) := by
  obtain ⟨L, H, hH, rfl⟩ := hF
  obtain ⟨L', H', hH', rfl⟩ := hG
  exact ⟨L + L', H + H', vanishesBelowDegree_add hH hH', by rw [map_add]; ring⟩

lemma agreesWithRescaleBelow_neg {n : ℕ} {F : MvPowerSeries σ K} (hF : AgreesWithRescaleBelow A T hT n F) : AgreesWithRescaleBelow A T hT n (-F) := by
  obtain ⟨L, H, hH, rfl⟩ := hF
  exact ⟨-L, -H, vanishesBelowDegree_neg hH, by rw [map_neg]; ring⟩

lemma agreesWithRescaleBelow_mul {n : ℕ} {F G : MvPowerSeries σ K} (hF : AgreesWithRescaleBelow A T hT n F) (hG : AgreesWithRescaleBelow A T hT n G) :
    AgreesWithRescaleBelow A T hT n (F * G) := by
  obtain ⟨L, H, hH, rfl⟩ := hF
  obtain ⟨L', H', hH', rfl⟩ := hG
  refine ⟨L * L', rescaleMap A T hT L * H' + H * rescaleMap A T hT L' + H * H',
    vanishesBelowDegree_add (vanishesBelowDegree_add (vanishesBelowDegree_mul_left _ hH') (vanishesBelowDegree_mul_right _ hH)) (vanishesBelowDegree_mul_right _ hH), ?_⟩
  rw [map_mul]
  ring

lemma agreesWithRescaleBelow_pow_char (q : ℕ) [Fact q.Prime] [CharP K q] {n : ℕ} {F : MvPowerSeries σ K}
    (hF : AgreesWithRescaleBelow A T hT n F) : AgreesWithRescaleBelow A T hT (n * q) (F ^ q) := by
  haveI : CharP (MvPowerSeries σ K) q :=
    charP_of_injective_ringHom (f := (C : K →+* MvPowerSeries σ K))
      (fun a b h => by simpa using congrArg constantCoeff h) q
  obtain ⟨L, H, hH, rfl⟩ := hF
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel (Fact.out : q.Prime).one_le
  refine ⟨L ^ q, H ^ q, ?_, by rw [add_pow_char, map_pow]⟩
  have := vanishesBelowDegree_pow hH (q - 1)
  rwa [hq] at this

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem agreesWithRescaleBelow_expChar_pow_of_isPGenerating {N : ℕ} (A₀ A : Subalgebra k K) (hA : A₀ ≤ A) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K)
    (hid : ∀ f, constantCoeff (τ f) = f) (T : K) (hT : T ∈ A) (S : Set K) (hS : IsPGenerating A₀ S)
    (hSr : ∀ s ∈ S, τ s ∈ (rescaleMap (σ := Fin N) A T hT).range) :
    ∀ n : ℕ, ∀ f ∈ A₀, AgreesWithRescaleBelow A T hT (ringExpChar K ^ n) (τ f) := by
  obtain ⟨hq1, -, hcl⟩ := hS
  obtain ⟨hqp, hqc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt K hq1
  haveI : Fact (ringExpChar K).Prime := ⟨hqp⟩
  intro n
  induction n with
  | zero =>
    intro f hf
    refine ⟨C ⟨f, hA hf⟩, τ f - C f, ?_, by rw [rescaleMap_C]; ring⟩
    intro d hd
    rw [pow_zero, Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, hid, constantCoeff_C, sub_self]
  | succ n ih =>
    intro f hf
    refine Subring.closure_induction (p := fun x _ => AgreesWithRescaleBelow A T hT (ringExpChar K ^ (n + 1)) (τ x))
      ?_ ?_ ?_ ?_ ?_ ?_ (hcl f hf)
    · rintro x (⟨g, hg, rfl⟩ | hx)
      · rw [map_pow, pow_succ]
        exact agreesWithRescaleBelow_pow_char (ringExpChar K) (ih g hg)
      · exact agreesWithRescaleBelow_of_mem_range (hSr x hx)
    · rw [map_zero]; exact agreesWithRescaleBelow_of_mem_range ⟨0, map_zero _⟩
    · rw [map_one]; exact agreesWithRescaleBelow_of_mem_range ⟨1, map_one _⟩
    · intro x y _ _ hx hy; rw [map_add]; exact agreesWithRescaleBelow_add hx hy
    · intro x _ hx; rw [map_neg]; exact agreesWithRescaleBelow_neg hx
    · intro x y _ _ hx hy; rw [map_mul]; exact agreesWithRescaleBelow_mul hx hy

theorem exists_coeff_eq_pow_degree_mul_of_agreesWithRescaleBelow {N : ℕ} (A : Subalgebra k K) (T : K) (hT : T ∈ A) (q : ℕ) (hq : 1 < q)
    (F : MvPowerSeries (Fin N) K) (hF : ∀ n : ℕ, AgreesWithRescaleBelow A T hT (q ^ n) F) :
    ∀ d, ∃ c ∈ A, coeff d F = T ^ d.degree * c := by
  intro d
  obtain ⟨L, H, hH, e⟩ := hF d.degree
  refine ⟨((coeff d L : A) : K), (coeff d L : A).2, ?_⟩
  rw [e, map_add, coeff_rescaleMap, hH d (Nat.lt_pow_self hq), add_zero]

theorem isRationalModulo_pow_of_coeff_eq_pow_degree_mul {N : ℕ} (A : Subalgebra k K) (T : K) (hT : T ∈ A) (F : MvPowerSeries (Fin N) K)
    (hF : ∀ d, ∃ c ∈ A, coeff d F = T ^ d.degree * c) (m : ℕ) : IsRationalModulo (A : Set K) (T ^ m) F := by
  classical
  choose c hcA hc using hF
  let n0 : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => m)
  have big : ∀ d : Fin N →₀ ℕ, ¬ d ≤ n0 → m ≤ d.degree := by
    intro d hd
    rw [Finsupp.le_def] at hd
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    have : n0 i = m := rfl
    exact le_trans (by omega) (Finsupp.le_degree i d)
  let G : MvPowerSeries (Fin N) K := fun d => if d ≤ n0 then 0 else T ^ (d.degree - m) * c d
  refine ⟨1, trunc' K n0 F, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [MvPolynomial.coeff_one]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  · intro d; rw [coeff_trunc']; split_ifs
    · rw [hc d]; exact A.mul_mem (A.pow_mem hT _) (hcA d)
    · exact A.zero_mem
  · simp
  · intro d
    show (if d ≤ n0 then 0 else T ^ (d.degree - m) * c d) ∈ A
    split_ifs
    · exact A.zero_mem
    · exact A.mul_mem (A.pow_mem hT _) (hcA d)
  · ext d
    rw [MvPolynomial.coe_one, one_mul, map_sub, MvPolynomial.coeff_coe, coeff_trunc', coeff_C_mul]
    show _ = T ^ m * (if d ≤ n0 then 0 else T ^ (d.degree - m) * c d)
    split_ifs with h
    · simp
    · rw [sub_zero, hc d, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (big d h)]

theorem exists_sub_C_eq_C_mul_of_coeff_eq_pow_degree_mul {N : ℕ} (A : Subalgebra k K) (T : K) (hT : T ∈ A) (F : MvPowerSeries (Fin N) K)
    (hF : ∀ d, ∃ c ∈ A, coeff d F = T ^ d.degree * c) (c0 : K) (h0 : constantCoeff F = c0) :
    ∃ G, HasCoeffsIn (A : Set K) G ∧ F - C c0 = C T * G := by
  classical
  choose c hcA hc using hF
  let G : MvPowerSeries (Fin N) K := fun d => if d = 0 then 0 else T ^ (d.degree - 1) * c d
  refine ⟨G, ?_, ?_⟩
  · intro d
    show (if d = 0 then 0 else T ^ (d.degree - 1) * c d) ∈ A
    split_ifs
    · exact A.zero_mem
    · exact A.mul_mem (A.pow_mem hT _) (hcA d)
  · ext d
    rw [map_sub, coeff_C, coeff_C_mul]
    show _ = T * (if d = 0 then 0 else T ^ (d.degree - 1) * c d)
    split_ifs with h
    · subst h; rw [coeff_zero_eq_constantCoeff_apply, h0]; simp
    · have : 1 ≤ d.degree := by
        rcases Nat.eq_zero_or_pos d.degree with h' | h'
        · exact absurd ((Finsupp.degree_eq_zero_iff d).1 h') h
        · exact h'
      rw [sub_zero, hc d, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel this]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {N : ℕ}
variable (A : Subalgebra k K) (T : K) (hT : T ∈ A) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K)

def unitsScaledByRescaledUnit : Subgroup Kˣ where
  carrier := {g | ∃ U : (MvPowerSeries (Fin N) A)ˣ,
    τ (g : K) = C (g : K) * rescaleMap A T hT (U : MvPowerSeries (Fin N) A)}
  mul_mem' := by
    rintro a b ⟨U, hU⟩ ⟨V, hV⟩
    refine ⟨U * V, ?_⟩
    simp only [Units.val_mul, map_mul, hU, hV]
    ring
  one_mem' := ⟨1, by simp⟩
  inv_mem' := by
    rintro a ⟨U, hU⟩
    refine ⟨U⁻¹, ?_⟩
    have h1 : τ ((a⁻¹ : Kˣ) : K) * τ (a : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : (C ((a⁻¹ : Kˣ) : K) * rescaleMap A T hT ((U⁻¹ : (MvPowerSeries (Fin N) A)ˣ) : MvPowerSeries (Fin N) A)) *
        τ (a : K) = 1 := by
      rw [hU]
      calc C ((a⁻¹ : Kˣ) : K) * rescaleMap A T hT ((U⁻¹ : (MvPowerSeries (Fin N) A)ˣ) : MvPowerSeries (Fin N) A) *
            (C (a : K) * rescaleMap A T hT (U : MvPowerSeries (Fin N) A))
          = C (((a⁻¹ : Kˣ) : K) * (a : K)) * rescaleMap A T hT (((U⁻¹ : (MvPowerSeries (Fin N) A)ˣ) :
              MvPowerSeries (Fin N) A) * (U : MvPowerSeries (Fin N) A)) := by rw [map_mul, map_mul]; ring
        _ = 1 := by rw [Units.inv_mul, Units.inv_mul, map_one, map_one, one_mul]
    show τ ((a⁻¹ : Kˣ) : K) = _
    calc τ ((a⁻¹ : Kˣ) : K) = τ ((a⁻¹ : Kˣ) : K) * (τ (a : K) *
          (C ((a⁻¹ : Kˣ) : K) * rescaleMap A T hT ((U⁻¹ : (MvPowerSeries (Fin N) A)ˣ) : MvPowerSeries (Fin N) A))) := by
            rw [mul_comm (τ (a : K)), h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem mem_range_rescaleMap_of_translates (x : Fin N → K) (ε : Fin N → Bool) (hTr : Translates τ x ε X T) (hx0 : ∀ i, ε i = true → x i ≠ 0)
    (f : K) (hfA : f ∈ A)
    (hf : (∃ i, ε i = false ∧ f = x i) ∨ ∃ a : Fin N → ℤ, (∀ i, ε i = false → a i = 0) ∧ f = ∏ i, x i ^ a i) :
    τ f ∈ (rescaleMap (σ := Fin N) A T hT).range := by
  classical
  rcases hf with ⟨i, hi, rfl⟩ | ⟨a, ha, rfl⟩
  · refine ⟨C ⟨x i, hfA⟩ + X i, ?_⟩
    have h := hTr i
    rw [hi] at h
    rw [map_add, rescaleMap_C, rescaleMap_X, h]
    rfl
  · let y : Fin N → K := fun i => if ε i then x i else 1
    have hy : ∀ i, y i ≠ 0 := by
      intro i
      by_cases h : ε i = true
      · simp only [y, h, if_true]; exact hx0 i h
      · simp only [y, h]; simp
    have hmem : ∀ i, Units.mk0 (y i) (hy i) ∈ unitsScaledByRescaledUnit A T hT τ := by
      intro i
      by_cases h : ε i = true
      · have hu : IsUnit (1 + X i : MvPowerSeries (Fin N) A) := by
          rw [isUnit_iff_constantCoeff]; simp
        refine ⟨hu.unit, ?_⟩
        rw [IsUnit.unit_spec, map_add, map_one, rescaleMap_X]
        have e := hTr i
        simp only [h, if_true] at e
        simp only [Units.val_mk0, y, h, if_true]
        exact e
      · have e : Units.mk0 (y i) (hy i) = 1 := by
          ext; simp [y, h]
        rw [e]; exact (unitsScaledByRescaledUnit A T hT τ).one_mem
    have hw : (∏ i, Units.mk0 (y i) (hy i) ^ a i) ∈ unitsScaledByRescaledUnit A T hT τ :=
      Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (hmem i) _
    have hval : ((∏ i, Units.mk0 (y i) (hy i) ^ a i : Kˣ) : K) = ∏ i, x i ^ a i := by
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
      by_cases h : ε i = true
      · simp [y, h]
      · have : ε i = false := by simpa using h
        simp [y, h, ha i this]
    obtain ⟨U, hU⟩ := hw
    rw [hval] at hU
    refine ⟨C ⟨_, hfA⟩ * (U : MvPowerSeries (Fin N) A), ?_⟩
    rw [map_mul, rescaleMap_C, hU]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries
