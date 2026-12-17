import Mathlib
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps

section
variable {σ R : Type*} [CommRing R]

def vanishingBelowDegree (σ R : Type*) [CommRing R] (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {F | ∀ d : σ →₀ ℕ, d.degree < n → coeff d F = 0}
  add_mem' := by
    intro a b ha hb d hd
    simp [ha d hd, hb d hd]
  zero_mem' := by intro d _; simp
  smul_mem' := by
    classical
    intro c x hx d hd
    simp only [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have : p.2.degree < n := by
      have h2 : d.degree = p.1.degree + p.2.degree := by rw [← h1, map_add]
      omega
    simp [hx _ this]

lemma mem_vanishingBelowDegree_iff {n : ℕ} {F : MvPowerSeries σ R} : F ∈ vanishingBelowDegree σ R n ↔ ∀ d : σ →₀ ℕ, d.degree < n → coeff d F = 0 :=
  Iff.rfl

lemma mul_mem_vanishingBelowDegree {a b : ℕ} {F G : MvPowerSeries σ R} (hF : F ∈ vanishingBelowDegree σ R a) (hG : G ∈ vanishingBelowDegree σ R b) :
    F * G ∈ vanishingBelowDegree σ R (a + b) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h2 : d.degree = p.1.degree + p.2.degree := by rw [← h1, map_add]
  by_cases h : p.1.degree < a
  · simp [hF _ h]
  · have : p.2.degree < b := by omega
    simp [hG _ this]

lemma pow_vanishingBelowDegree_one_le (n : ℕ) : (vanishingBelowDegree σ R 1) ^ n ≤ vanishingBelowDegree σ R n := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, eq_top_iff]
    intro F _ d hd
    exact absurd hd (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ]
    refine le_trans (Ideal.mul_mono_left ih) ?_
    rw [Ideal.mul_le]
    intro x hx y hy
    exact mul_mem_vanishingBelowDegree hx hy

lemma vanishingBelowDegree_antitone {m n : ℕ} (h : m ≤ n) : vanishingBelowDegree σ R n ≤ vanishingBelowDegree σ R m := by
  intro F hF d hd
  exact hF d (lt_of_lt_of_le hd h)

lemma vanishingBelowDegree_one_eq_ker_constantCoeff : vanishingBelowDegree σ R 1 = RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
  ext F
  simp only [mem_vanishingBelowDegree_iff, RingHom.mem_ker]
  constructor
  · intro h
    simpa using h 0 (by simp)
  · intro h d hd
    have : d = 0 := by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd
      exact hd
    subst this
    simpa using h

lemma eq_of_forall_sub_mem_vanishingBelowDegree {F G : MvPowerSeries σ R} (h : ∀ n, F - G ∈ vanishingBelowDegree σ R n) : F = G := by
  ext d
  have := h (d.degree + 1) d (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at this
  exact this

lemma vanishingBelowDegree_le_ker_constantCoeff {n : ℕ} (hn : 1 ≤ n) : vanishingBelowDegree σ R n ≤ RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
  rw [← vanishingBelowDegree_one_eq_ker_constantCoeff]; exact vanishingBelowDegree_antitone hn

end

section
variable {P σ R : Type*} [CommRing P] [CommRing R] [Algebra P R] [Algebra P (MvPowerSeries σ R)]

noncomputable def constantCoeffAlgHomOfCommutes (hc : ∀ p, constantCoeff (algebraMap P (MvPowerSeries σ R) p) = algebraMap P R p) :
    MvPowerSeries σ R →ₐ[P] R :=
  { (constantCoeff : MvPowerSeries σ R →+* R) with commutes' := hc }

noncomputable def constantCoeffQuotient (hc : ∀ p, constantCoeff (algebraMap P (MvPowerSeries σ R) p) = algebraMap P R p)
    (n : ℕ) : (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) →ₐ[P] R :=
  Ideal.Quotient.liftₐ (vanishingBelowDegree σ R (n + 1)) (constantCoeffAlgHomOfCommutes hc) (fun F hF => by
    have := vanishingBelowDegree_le_ker_constantCoeff (Nat.le_add_left 1 n) hF
    simpa [constantCoeffAlgHomOfCommutes, RingHom.mem_ker] using this)

variable (hc : ∀ p, constantCoeff (algebraMap P (MvPowerSeries σ R) p) = algebraMap P R p)
include hc

lemma constantCoeffQuotient_mk (n : ℕ) (F : MvPowerSeries σ R) :
    constantCoeffQuotient hc n (Ideal.Quotient.mk _ F) = constantCoeff F := by
  simp [constantCoeffQuotient, constantCoeffAlgHomOfCommutes]

lemma constantCoeffQuotient_surjective (n : ℕ) : Function.Surjective (constantCoeffQuotient hc n) := by
  intro a
  exact ⟨Ideal.Quotient.mk _ (C a), by rw [constantCoeffQuotient_mk]; simp⟩

lemma isNilpotent_ker_constantCoeffQuotient (n : ℕ) : IsNilpotent (RingHom.ker ((constantCoeffQuotient hc n : (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) →ₐ[P] R) :
    (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) →+* R)) := by
  refine ⟨n + 1, ?_⟩
  have hk : RingHom.ker ((constantCoeffQuotient hc n : (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) →ₐ[P] R) :
    (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) →+* R) ≤ (vanishingBelowDegree σ R 1).map (Ideal.Quotient.mk (vanishingBelowDegree σ R (n + 1))) := by
    intro x hx
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker] at hx
    have hx' : constantCoeff F = 0 := by
      rw [← constantCoeffQuotient_mk hc n F]; exact hx
    refine Ideal.mem_map_of_mem _ ?_
    rw [vanishingBelowDegree_one_eq_ker_constantCoeff, RingHom.mem_ker]; exact hx'
  have h2 : ((vanishingBelowDegree σ R 1).map (Ideal.Quotient.mk (vanishingBelowDegree σ R (n + 1)))) ^ (n + 1) = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff]
    refine le_trans (Ideal.map_mono (pow_vanishingBelowDegree_one_le (n + 1))) ?_
    rw [Ideal.map_quotient_self]
  rw [Ideal.zero_eq_bot, eq_bot_iff, ← h2]
  exact Ideal.pow_right_mono hk _

lemma constantCoeffQuotient_factor {m n : ℕ} (h : m ≤ n) (x : MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) :
    constantCoeffQuotient hc m (Ideal.Quotient.factorₐ P (vanishingBelowDegree_antitone (Nat.succ_le_succ h)) x) = constantCoeffQuotient hc n x := by
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factorₐ_apply_mk, constantCoeffQuotient_mk, constantCoeffQuotient_mk]

end

section
variable {P S σ R : Type*} [CommRing P] [CommRing S] [CommRing R] [Algebra P S]

theorem ringHom_ext_of_formallyUnramified [Algebra.FormallyUnramified P S] (ψ ψ' : S →+* MvPowerSeries σ R)
    (h : ψ.comp (algebraMap P S) = ψ'.comp (algebraMap P S))
    (h0 : ∀ s, constantCoeff (ψ s) = constantCoeff (ψ' s)) : ψ = ψ' := by
  let _ : Algebra P (MvPowerSeries σ R) := (ψ.comp (algebraMap P S)).toAlgebra
  let _ : Algebra P R := ((constantCoeff).comp (ψ.comp (algebraMap P S))).toAlgebra
  have hc : ∀ p, constantCoeff (algebraMap P (MvPowerSeries σ R) p) = algebraMap P R p := fun p => rfl
  refine RingHom.ext fun s => eq_of_forall_sub_mem_vanishingBelowDegree fun n => vanishingBelowDegree_antitone (Nat.le_succ n) ?_
  let L₁ : S →ₐ[P] MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1) :=
    { (Ideal.Quotient.mk _).comp ψ with commutes' := fun p => rfl }
  have hc2 : ∀ p, Ideal.Quotient.mk (vanishingBelowDegree σ R (n + 1)) (ψ' (algebraMap P S p)) =
      algebraMap P (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) p := by
    intro p
    rw [← RingHom.comp_apply ψ', ← h]; rfl
  let L₂ : S →ₐ[P] MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1) :=
    { (Ideal.Quotient.mk _).comp ψ' with commutes' := hc2 }
  have hL : L₁ = L₂ := Algebra.FormallyUnramified.lift_unique' (constantCoeffQuotient hc n) (isNilpotent_ker_constantCoeffQuotient hc n) L₁ L₂ (by
    ext s
    simp only [AlgHom.comp_apply]
    show constantCoeffQuotient hc n (Ideal.Quotient.mk _ (ψ s)) = constantCoeffQuotient hc n (Ideal.Quotient.mk _ (ψ' s))
    rw [constantCoeffQuotient_mk, constantCoeffQuotient_mk, h0])
  have := congrArg (fun L => L s) hL
  change Ideal.Quotient.mk _ (ψ s) = Ideal.Quotient.mk _ (ψ' s) at this
  rwa [Ideal.Quotient.eq] at this

theorem exists_ringHom_lift_of_formallyEtale [Algebra.FormallySmooth P S] [Algebra.FormallyUnramified P S]
    (φ : P →+* MvPowerSeries σ R) (j : S →+* R) (hφ : ∀ p, constantCoeff (φ p) = j (algebraMap P S p)) :
    ∃ ψ : S →+* MvPowerSeries σ R, ψ.comp (algebraMap P S) = φ ∧ ∀ s, constantCoeff (ψ s) = j s := by
  let _ : Algebra P (MvPowerSeries σ R) := φ.toAlgebra
  let _ : Algebra P R := (j.comp (algebraMap P S)).toAlgebra
  have hc : ∀ p, constantCoeff (algebraMap P (MvPowerSeries σ R) p) = algebraMap P R p := hφ
  let f : S →ₐ[P] R := { j with commutes' := fun p => rfl }
  let ℓ : ∀ n : ℕ, S →ₐ[P] MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1) := fun n =>
    Algebra.FormallySmooth.liftOfSurjective f (constantCoeffQuotient hc n) (constantCoeffQuotient_surjective hc n) (isNilpotent_ker_constantCoeffQuotient hc n)
  have hℓ : ∀ n s, constantCoeffQuotient hc n (ℓ n s) = f s := fun n s =>
    Algebra.FormallySmooth.liftOfSurjective_apply f (constantCoeffQuotient hc n) (constantCoeffQuotient_surjective hc n) (isNilpotent_ker_constantCoeffQuotient hc n) s
  have hcomp : ∀ m n (hmn : m ≤ n) s,
      Ideal.Quotient.factorₐ P (vanishingBelowDegree_antitone (Nat.succ_le_succ hmn)) (ℓ n s) = ℓ m s := by
    intro m n hmn s
    let L : S →ₐ[P] _ := (Ideal.Quotient.factorₐ P (vanishingBelowDegree_antitone (Nat.succ_le_succ hmn))).comp (ℓ n)
    have hL : L = ℓ m := Algebra.FormallyUnramified.lift_unique' (constantCoeffQuotient hc m) (isNilpotent_ker_constantCoeffQuotient hc m) L (ℓ m) (by
      ext s
      simp only [AlgHom.comp_apply, L]
      rw [constantCoeffQuotient_factor hc hmn, hℓ, hℓ])
    exact congrArg (fun L => L s) hL
  let rep : ∀ n, (MvPowerSeries σ R ⧸ vanishingBelowDegree σ R (n + 1)) → MvPowerSeries σ R := fun n x =>
    (Ideal.Quotient.mk_surjective x).choose
  have hrep : ∀ n x, Ideal.Quotient.mk _ (rep n x) = x := fun n x =>
    (Ideal.Quotient.mk_surjective x).choose_spec
  let ψ₀ : S → MvPowerSeries σ R := fun s d => coeff d (rep d.degree (ℓ d.degree s))
  have hkey : ∀ n s, Ideal.Quotient.mk (vanishingBelowDegree σ R (n + 1)) (ψ₀ s) = ℓ n s := by
    intro n s
    conv_rhs => rw [← hrep n (ℓ n s)]
    rw [Ideal.Quotient.eq, mem_vanishingBelowDegree_iff]
    intro d hd
    have hdn : d.degree ≤ n := Nat.lt_succ_iff.mp hd
    have h1 := hcomp d.degree n hdn s
    rw [← hrep n (ℓ n s), Ideal.Quotient.factorₐ_apply_mk, ← hrep d.degree (ℓ d.degree s),
      Ideal.Quotient.eq, mem_vanishingBelowDegree_iff] at h1
    have h2 := h1 d (Nat.lt_succ_self _)
    rw [map_sub, sub_eq_zero] at h2
    rw [map_sub, sub_eq_zero]
    exact h2.symm
  have hinj : ∀ F G : MvPowerSeries σ R,
      (∀ n, Ideal.Quotient.mk (vanishingBelowDegree σ R (n + 1)) F = Ideal.Quotient.mk _ G) → F = G := by
    intro F G h
    refine eq_of_forall_sub_mem_vanishingBelowDegree fun n => vanishingBelowDegree_antitone (Nat.le_succ n) ?_
    rw [← Ideal.Quotient.eq]; exact h n
  let ψ : S →+* MvPowerSeries σ R :=
    { toFun := ψ₀
      map_one' := hinj _ _ fun n => by simp only [hkey, map_one]
      map_mul' := fun a b => hinj _ _ fun n => by simp only [hkey, map_mul]
      map_zero' := hinj _ _ fun n => by simp only [hkey, map_zero]
      map_add' := fun a b => hinj _ _ fun n => by simp only [hkey, map_add] }
  refine ⟨ψ, RingHom.ext fun p => hinj _ _ fun n => ?_, fun s => ?_⟩
  · show Ideal.Quotient.mk _ (ψ₀ (algebraMap P S p)) = _
    rw [hkey, AlgHom.commutes]; rfl
  · have := hℓ 0 s
    rw [← hkey 0 s, constantCoeffQuotient_mk] at this
    exact this

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
