import LargeCharacteristic.Foundations.PBasisLifting

noncomputable section

namespace LargeCharacteristic

theorem derivationCompletion_exists_localization {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (d : Derivation ℤ R R) :
    ∃ d' : Derivation ℤ S S, ∀ x : R, d' (algebraMap R S x) = algebraMap R S (d x) := by
  let g : R →+* TrivSqZeroExt S S :=
    { toFun := fun x => TrivSqZeroExt.inl (algebraMap R S x) +
        TrivSqZeroExt.inr (algebraMap R S (d x))
      map_one' := by ext <;> simp
      map_mul' := fun x y => by
        ext
        · simp
        · simp [Derivation.leibniz, smul_eq_mul]
          simp only [Algebra.smul_def]
          ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by
        ext
        · simp
        · simp
          simp only [Algebra.smul_def, mul_one] }
  have hg : ∀ y : M, IsUnit (g y) := fun y => by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa [g] using IsLocalization.map_units S y
  let φ : S →+* TrivSqZeroExt S S := IsLocalization.lift hg
  have hφ : ∀ x : R, φ (algebraMap R S x) = g x := IsLocalization.lift_eq hg
  have hcomp : ((TrivSqZeroExt.fstHom ℤ S S).toRingHom.comp φ) = RingHom.id S := by
    apply IsLocalization.ringHom_ext M
    ext x
    simp [hφ, g]
  have hfst : ∀ y : S, (φ y).fst = y := fun y => by
    have := congrArg (fun f : S →+* S => f y) hcomp
    simpa using this
  let D : S →+ S := AddMonoidHom.mk' (fun y => (φ y).snd) (fun a b => by simp)
  refine ⟨Derivation.mk' D.toIntLinearMap (fun a b => ?_), fun x => ?_⟩
  · show (φ (a * b)).snd = a • (φ b).snd + b • (φ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (φ (algebraMap R S x)).snd = _
    rw [hφ]
    simp [g]
    simp only [Algebra.smul_def, mul_one]

private theorem derivationCompletion_map_pow_succ {R : Type*} [CommRing R] (I : Ideal R)
    (d : Derivation ℤ R R) : ∀ (n : ℕ) {x : R}, x ∈ I ^ (n + 1) → d x ∈ I ^ n := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x => d x ∈ I ^ (n + 1)) hx
      (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb (ih ha)
    · rw [map_add]
      exact add_mem ha hb

private theorem derivationCompletion_mk_eq {R : Type*} [CommRing R] (I : Ideal R)
    (d : Derivation ℤ R R) {n : ℕ} {a b : R}
    (h : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal R) a =
      Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal R) b) :
    Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (d a) = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (d b) := by
  rw [Ideal.Quotient.eq] at h ⊢
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h ⊢
  rw [← map_sub]
  exact derivationCompletion_map_pow_succ I d n h

private noncomputable def derivationCompletion_rep {R : Type*} [CommRing R] (J : Ideal R)
    (q : R ⧸ J) : R :=
  (Ideal.Quotient.mk_surjective q).choose

private theorem derivationCompletion_mk_rep {R : Type*} [CommRing R] (J : Ideal R) (q : R ⧸ J) :
    Ideal.Quotient.mk J (derivationCompletion_rep J q) = q :=
  (Ideal.Quotient.mk_surjective q).choose_spec

private theorem derivationCompletion_compat {R : Type*} [CommRing R] (I : Ideal R)
    (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) (a : R)
    (h : Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) a = x.val n) :
    Ideal.Quotient.mk (I ^ m • ⊤ : Ideal R) a = x.val m := by
  rw [← x.prop hmn, ← h]
  rfl

private noncomputable def derivationCompletion_fun {R : Type*} [CommRing R] (I : Ideal R)
    (d : Derivation ℤ R R) (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨fun n => Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R)
      (d (derivationCompletion_rep (I ^ (n + 1) • ⊤ : Ideal R) (x.val (n + 1)))),
    fun {m n} hmn => by
      show Ideal.Quotient.mk (I ^ m • ⊤ : Ideal R) _ = _
      apply derivationCompletion_mk_eq I d
      rw [derivationCompletion_mk_rep]
      exact derivationCompletion_compat I x (Nat.succ_le_succ hmn) _
        (derivationCompletion_mk_rep _ _)⟩

private theorem derivationCompletion_fun_val {R : Type*} [CommRing R] (I : Ideal R)
    (d : Derivation ℤ R R) (x : AdicCompletion I R) (n : ℕ) (a : R)
    (h : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal R) a = x.val (n + 1)) :
    (derivationCompletion_fun I d x).val n = Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) (d a) := by
  show Ideal.Quotient.mk (I ^ n • ⊤ : Ideal R) _ = _
  apply derivationCompletion_mk_eq I d
  rw [derivationCompletion_mk_rep, h]

theorem derivationCompletion_exists_adicCompletion {R : Type*} [CommRing R] (I : Ideal R)
    (d : Derivation ℤ R R) :
    ∃ d' : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ x : R,
      d' (algebraMap R (AdicCompletion I R) x) = algebraMap R (AdicCompletion I R) (d x) := by
  set F := derivationCompletion_fun I d
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    ext n
    set a := derivationCompletion_rep (I ^ (n + 1) • ⊤ : Ideal R) (x.val (n + 1))
    set b := derivationCompletion_rep (I ^ (n + 1) • ⊤ : Ideal R) (y.val (n + 1))
    rw [derivationCompletion_fun_val I d (x + y) n (a + b)
      (by rw [map_add, derivationCompletion_mk_rep, derivationCompletion_mk_rep]; rfl)]
    rw [map_add, map_add]
    rfl
  refine ⟨Derivation.mk' (AddMonoidHom.mk' F hadd).toIntLinearMap (fun x y => ?_), fun x => ?_⟩
  · show F (x * y) = x • F y + y • F x
    ext n
    set a := derivationCompletion_rep (I ^ (n + 1) • ⊤ : Ideal R) (x.val (n + 1))
    set b := derivationCompletion_rep (I ^ (n + 1) • ⊤ : Ideal R) (y.val (n + 1))
    have ha : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal R) a = x.val (n + 1) :=
      derivationCompletion_mk_rep _ _
    have hb : Ideal.Quotient.mk (I ^ (n + 1) • ⊤ : Ideal R) b = y.val (n + 1) :=
      derivationCompletion_mk_rep _ _
    have hl : d (a * b) = a * d b + b * d a := by rw [Derivation.leibniz]; rfl
    rw [derivationCompletion_fun_val I d (x * y) n (a * b)
      (by rw [map_mul, ha, hb]; rfl)]
    rw [hl, map_add, map_mul, map_mul,
      derivationCompletion_compat I x (Nat.le_succ n) a ha,
      derivationCompletion_compat I y (Nat.le_succ n) b hb,
      ← derivationCompletion_fun_val I d x n a ha, ← derivationCompletion_fun_val I d y n b hb]
    rfl
  · show F (algebraMap R (AdicCompletion I R) x) = algebraMap R (AdicCompletion I R) (d x)
    ext n
    rw [derivationCompletion_fun_val I d _ n x rfl]
    rfl

theorem derivationCompletion_exists_dual {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [CharP R p] {ι : Type*} [DecidableEq ι] {b : ι → R} (hb : IsPBasis p b) (i : ι) :
    ∃ D : Derivation ℤ R R, ∀ j, D (b j) = if j = i then 1 else 0 := by
  obtain ⟨D, -, hD, -⟩ := (taylorMap_isTaylorMap_of_isPBasis hb ({i} : Set ι)).exists_derivation
    Function.injective_id i (Set.mem_singleton i)
  exact ⟨D, hD⟩

theorem derivationCompletion_exists_localization_addMonoidHom {R : Type*} [CommRing R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (d : R →+ R)
    (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    ∃ d' : S →+ S, (∀ a b, d' (a * b) = a * d' b + b * d' a) ∧
      ∀ x : R, d' (algebraMap R S x) = algebraMap R S (d x) := by
  obtain ⟨d', hd'⟩ := derivationCompletion_exists_localization M S
    (Derivation.mk' d.toIntLinearMap fun a b => by simp [smul_eq_mul, hd])
  exact ⟨d'.toLinearMap.toAddMonoidHom, fun a b => by simp [smul_eq_mul], fun x => hd' x⟩

theorem derivationCompletion_exists_adicCompletion_addMonoidHom {R : Type*} [CommRing R]
    (I : Ideal R) (d : R →+ R) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    ∃ d' : AdicCompletion I R →+ AdicCompletion I R,
      (∀ a b, d' (a * b) = a * d' b + b * d' a) ∧ ∀ x : R,
        d' (algebraMap R (AdicCompletion I R) x) = algebraMap R (AdicCompletion I R) (d x) := by
  obtain ⟨d', hd'⟩ := derivationCompletion_exists_adicCompletion I
    (Derivation.mk' d.toIntLinearMap fun a b => by simp [smul_eq_mul, hd])
  exact ⟨d'.toLinearMap.toAddMonoidHom, fun a b => by simp [smul_eq_mul], fun x => hd' x⟩

theorem derivationCompletion_exists_dual_addMonoidHom {p : ℕ} [Fact p.Prime] {R : Type*}
    [CommRing R] [CharP R p] {ι : Type*} [DecidableEq ι] {b : ι → R} (hb : IsPBasis p b) (i : ι) :
    ∃ D : R →+ R, (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ j, D (b j) = if j = i then 1 else 0 := by
  obtain ⟨D, hD⟩ := derivationCompletion_exists_dual hb i
  exact ⟨D.toLinearMap.toAddMonoidHom, fun a b => by simp [smul_eq_mul], fun j => hD j⟩

end LargeCharacteristic

end
