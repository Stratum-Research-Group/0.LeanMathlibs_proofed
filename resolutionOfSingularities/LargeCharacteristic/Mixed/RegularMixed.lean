import Mathlib
import LargeCharacteristic.Mixed.CohenRing
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.Dimension

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open IsLocalRing

private lemma regularMixed_smodEq_iff {R : Type*} [CommRing R] (I : Ideal R) (x y : R) :
    x ≡ y [SMOD (I • ⊤ : Submodule R R)] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

private def regularMixedCoeffIdeal {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ) :
    Ideal (PowerSeries R) where
  carrier := {f | ∀ j, PowerSeries.coeff j f ∈ m ^ (k - j)}
  add_mem' := fun ha hb j => by rw [map_add]; exact Ideal.add_mem _ (ha j) (hb j)
  zero_mem' := fun j => by rw [map_zero]; exact Ideal.zero_mem _
  smul_mem' := fun c f hf j => by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    exact Ideal.pow_le_pow_right (by omega) (hf x.2)

private lemma regularMixedCoeffIdeal_mul_le {R : Type*} [CommRing R] (m : Ideal R) (a b : ℕ) :
    regularMixedCoeffIdeal m a * regularMixedCoeffIdeal m b ≤ regularMixedCoeffIdeal m (a + b) := by
  rw [Ideal.mul_le]
  intro f hf g hg j
  rw [PowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 : PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g ∈ m ^ (a - x.1) * m ^ (b - x.2) :=
    Ideal.mul_mem_mul (hf x.1) (hg x.2)
  rw [← pow_add] at h1
  exact Ideal.pow_le_pow_right (by omega) h1

private def regularMixedMaxIdeal {R : Type*} [CommRing R] (m : Ideal R) : Ideal (PowerSeries R) :=
  m.map PowerSeries.C ⊔ Ideal.span {PowerSeries.X}

private lemma regularMixedMaxIdeal_le {R : Type*} [CommRing R] (m : Ideal R) :
    regularMixedMaxIdeal m ≤ regularMixedCoeffIdeal m 1 := by
  refine sup_le ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr j
    show PowerSeries.coeff j (PowerSeries.C r) ∈ _
    rw [PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simpa using hr
    · exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro _ rfl j
    show PowerSeries.coeff j PowerSeries.X ∈ _
    rw [PowerSeries.coeff_X]
    split_ifs with h
    · subst h; simp
    · exact Ideal.zero_mem _

private lemma regularMixedMaxIdeal_pow_le {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ) :
    regularMixedMaxIdeal m ^ k ≤ regularMixedCoeffIdeal m k := by
  induction k with
  | zero =>
    intro f _ j
    rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (regularMixedMaxIdeal_le m)).trans (regularMixedCoeffIdeal_mul_le m k 1)

private lemma regularMixedCoeffIdeal_mem_iff {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ)
    (f : PowerSeries R) : f ∈ regularMixedCoeffIdeal m k ↔ ∀ j, PowerSeries.coeff j f ∈ m ^ (k - j) :=
  Iff.rfl

private lemma regularMixedMaxIdeal_X_mem {R : Type*} [CommRing R] (m : Ideal R) :
    (PowerSeries.X : PowerSeries R) ∈ regularMixedMaxIdeal m :=
  Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

private lemma regularMixedMaxIdeal_C_mem {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ) {r : R}
    (hr : r ∈ m ^ k) : PowerSeries.C r ∈ regularMixedMaxIdeal m ^ k := by
  have h2 : PowerSeries.C r ∈ (m ^ k).map (PowerSeries.C (R := R)) := Ideal.mem_map_of_mem _ hr
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono (le_sup_left : m.map PowerSeries.C ≤ regularMixedMaxIdeal m) k h2

private lemma regularMixed_trunc_mem {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ)
    (f : PowerSeries R) (hf : ∀ j, PowerSeries.coeff j f ∈ m ^ (k - j)) :
    Polynomial.coeToPowerSeries.ringHom (PowerSeries.trunc k f) ∈ regularMixedMaxIdeal m ^ k := by
  rw [(PowerSeries.trunc k f).as_sum_range_C_mul_X_pow, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
    PowerSeries.coeff_trunc]
  by_cases hik : i < k
  · rw [if_pos hik]
    have h4 := Ideal.mul_mem_mul (regularMixedMaxIdeal_C_mem m (k - i) (hf i))
      (Ideal.pow_mem_pow (regularMixedMaxIdeal_X_mem m) i)
    rwa [← pow_add, Nat.sub_add_cancel hik.le] at h4
  · rw [if_neg hik, map_zero, zero_mul]
    exact Ideal.zero_mem _

private lemma regularMixedCoeffIdeal_le_pow {R : Type*} [CommRing R] (m : Ideal R) (k : ℕ) :
    regularMixedCoeffIdeal m k ≤ regularMixedMaxIdeal m ^ k := by
  intro f hf
  rw [regularMixedCoeffIdeal_mem_iff] at hf
  have hdvd : (PowerSeries.X : PowerSeries R) ^ k ∣ f - (PowerSeries.trunc k f : PowerSeries R) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hj, sub_self]
  obtain ⟨h, hh⟩ := hdvd
  have hf' : f = (PowerSeries.trunc k f : PowerSeries R) + PowerSeries.X ^ k * h := by
    rw [← hh, add_sub_cancel]
  rw [hf']
  exact Ideal.add_mem _ (regularMixed_trunc_mem m k f hf) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (regularMixedMaxIdeal_X_mem m) k))

private lemma regularMixedMaxIdeal_isAdicComplete {R : Type*} [CommRing R] (m : Ideal R)
    [IsAdicComplete m R] : IsAdicComplete (regularMixedMaxIdeal m) (PowerSeries R) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    ext j
    rw [map_zero]
    refine IsHausdorff.haus (I := m) inferInstance _ fun N => ?_
    rw [regularMixed_smodEq_iff, sub_zero]
    have h1 := (regularMixed_smodEq_iff _ _ _).mp (hx (N + j))
    rw [sub_zero] at h1
    have h2 := regularMixedMaxIdeal_pow_le m (N + j) h1 j
    rwa [Nat.add_sub_cancel] at h2
  · intro f hf
    have hcauchy : ∀ j, ∀ {a b : ℕ}, a ≤ b → PowerSeries.coeff j (f (a + j)) ≡
        PowerSeries.coeff j (f (b + j)) [SMOD (m ^ a • ⊤ : Submodule R R)] := by
      intro j a b hab
      rw [regularMixed_smodEq_iff, ← map_sub]
      have h1 := (regularMixed_smodEq_iff _ _ _).mp (hf (show a + j ≤ b + j by omega))
      have h2 := regularMixedMaxIdeal_pow_le m (a + j) h1 j
      rwa [Nat.add_sub_cancel] at h2
    choose L hL using fun j => IsPrecomplete.prec (I := m) inferInstance (hcauchy j)
    refine ⟨PowerSeries.mk L, fun n => ?_⟩
    rw [regularMixed_smodEq_iff]
    apply regularMixedCoeffIdeal_le_pow
    intro j
    rw [map_sub, PowerSeries.coeff_mk]
    by_cases hj : j ≤ n
    · have h1 := (regularMixed_smodEq_iff _ _ _).mp (hL j (n - j))
      rwa [Nat.sub_add_cancel hj] at h1
    · rw [show n - j = 0 by omega, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

private lemma regularMixed_powerSeries_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] :
    maximalIdeal (PowerSeries R) = regularMixedMaxIdeal (maximalIdeal R) := by
  apply le_antisymm
  · intro f hf
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      ← mem_nonunits_iff, ← mem_maximalIdeal] at hf
    rw [PowerSeries.eq_X_mul_shift_add_const f]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (regularMixedMaxIdeal_X_mem _)) ?_
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
        PowerSeries.constantCoeff_C, ← mem_nonunits_iff, ← mem_maximalIdeal]
      exact hr
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_maximalIdeal,
        mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
      exact not_isUnit_zero

private lemma regularMixed_powerSeries_isAdicComplete {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] :
    IsAdicComplete (maximalIdeal (PowerSeries R)) (PowerSeries R) := by
  rw [regularMixed_powerSeries_maximalIdeal]
  exact regularMixedMaxIdeal_isAdicComplete _

private lemma regularMixed_maximalIdeal_eq {p : ℕ} {C : Type*} [CommRing C] [IsLocalRing C]
    (hC : IsCohenRing p C) : maximalIdeal C = Ideal.span {(p : C)} := by
  ext c
  rw [mem_maximalIdeal, hC.mem_nonunits_iff]

lemma regularMixed_isAdicComplete {V : Type*} [CommRing V] [IsLocalRing V]
    [IsAdicComplete (maximalIdeal V) V] (n : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) V)) (MvPowerSeries (Fin n) V) := by
  induction n with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv.symm
    rw [← map_ringEquiv_maximalIdeal e]
    exact (IsAdicComplete.congr_ringEquiv _ e).mpr inferInstance
  | succ n ih =>
    have h1 := regularMixed_powerSeries_isAdicComplete (R := MvPowerSeries (Fin n) V)
    let e := (MvPowerSeries.finSuccEquiv V n).toRingEquiv.symm
    rw [← map_ringEquiv_maximalIdeal e]
    exact (IsAdicComplete.congr_ringEquiv _ e).mpr h1

def regularMixedShear {V : Type*} [CommRing V] {n : ℕ} (a : Fin (n + 1) → ℕ) (c : V) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) V :=
  fun i => if i = Fin.last n then MvPowerSeries.X i
    else MvPowerSeries.X i + MvPowerSeries.C c * MvPowerSeries.X (Fin.last n) ^ a i

lemma regularMixedShear_hasSubst {V : Type*} [CommRing V] {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 1 ≤ a i) (c : V) : MvPowerSeries.HasSubst (regularMixedShear a c) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  unfold regularMixedShear
  split_ifs
  · exact MvPowerSeries.constantCoeff_X _
  · rw [map_add, map_mul, map_pow, MvPowerSeries.constantCoeff_X, MvPowerSeries.constantCoeff_X,
      zero_pow (by have := ha i; omega), mul_zero, add_zero]

lemma regularMixedShear_comp {V : Type*} [CommRing V] {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 1 ≤ a i) (c : V) (f : MvPowerSeries (Fin (n + 1)) V) :
    MvPowerSeries.subst (regularMixedShear a (-c)) (MvPowerSeries.subst (regularMixedShear a c) f) = f := by
  have hU := regularMixedShear_hasSubst a ha c
  have hV := regularMixedShear_hasSubst a ha (-c)
  rw [MvPowerSeries.subst_comp_subst_apply hU hV]
  have hfun : (fun s => MvPowerSeries.subst (regularMixedShear a (-c)) (regularMixedShear a c s)) =
      MvPowerSeries.X := by
    funext s
    by_cases hs : s = Fin.last n
    · subst hs
      simp only [regularMixedShear, if_true]
      rw [MvPowerSeries.subst_X hV, regularMixedShear, if_pos rfl]
    · simp only [regularMixedShear, if_neg hs]
      rw [MvPowerSeries.subst_add hV, MvPowerSeries.subst_mul hV, MvPowerSeries.subst_pow hV,
        MvPowerSeries.subst_X hV, MvPowerSeries.subst_X hV, MvPowerSeries.subst_C]
      simp only [regularMixedShear, if_neg hs, if_true, map_neg]
      ring
  rw [hfun, MvPowerSeries.subst_self]
  rfl

lemma regularMixedShear_map {V W : Type*} [CommRing V] [CommRing W] (π : V →+* W) {n : ℕ}
    (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    MvPowerSeries.map π (regularMixedShear a (1 : V) i) = regularMixedShear a (1 : W) i := by
  unfold regularMixedShear
  split_ifs
  · exact MvPowerSeries.map_X _ _
  · rw [map_add, map_mul, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_X, MvPowerSeries.map_C,
      map_one]

lemma regularMixed_exists_ringEquiv_coeff {V : Type*} [CommRing V] [IsLocalRing V] {n : ℕ}
    (g : MvPowerSeries (Fin (n + 1)) V) (hg : MvPowerSeries.map (residue V) g ≠ 0) :
    ∃ θ : MvPowerSeries (Fin (n + 1)) V ≃+* MvPowerSeries (Fin (n + 1)) V, ∃ m : ℕ,
      residue V (MvPowerSeries.coeff (Finsupp.single (Fin.last n) m) (θ g)) ≠ 0 := by
  obtain ⟨a, ha, m, hm⟩ := powerSeries_exists_subst_pow_ne_zero _ hg
  have hS := regularMixedShear_hasSubst a ha (1 : V)
  have hinv : Function.Bijective (MvPowerSeries.subst (R := V) (regularMixedShear a (1 : V))) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨MvPowerSeries.subst (regularMixedShear a (-1 : V)), fun f => ?_, fun f => ?_⟩
    · exact regularMixedShear_comp a ha 1 f
    · have := regularMixedShear_comp a ha (-1 : V) f
      rwa [neg_neg] at this
  rw [← MvPowerSeries.coe_substAlgHom (R := V) hS] at hinv
  refine ⟨RingEquiv.ofBijective (MvPowerSeries.substAlgHom (R := V) hS) hinv, m, ?_⟩
  rw [RingEquiv.ofBijective_apply, MvPowerSeries.substAlgHom_apply, ← MvPowerSeries.coeff_map,
    MvPowerSeries.map_subst hS]
  have hfun : (fun i => MvPowerSeries.map (residue V) (regularMixedShear a (1 : V) i)) =
      regularMixedShear a (1 : ResidueField V) := funext (regularMixedShear_map _ a)
  have hfun2 : regularMixedShear a (1 : ResidueField V) = fun i => if i = Fin.last n then
      (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField V))
      else MvPowerSeries.X i + MvPowerSeries.X (Fin.last n) ^ a i := by
    funext i
    simp only [regularMixedShear, map_one, one_mul]
  rw [hfun, hfun2]
  exact hm

def regularMixedLastEquiv (V : Type*) [CommRing V] (n : ℕ) :
    MvPowerSeries (Fin (n + 1)) V ≃ₐ[V] PowerSeries (MvPowerSeries (Fin n) V) :=
  (MvPowerSeries.renameEquiv V (finSuccEquivLast (n := n))).trans
    (MvPowerSeries.optionEquivLeft (Fin n) V)

lemma regularMixedLastEquiv_constantCoeff_coeff {V : Type*} [CommRing V] (n m : ℕ)
    (f : MvPowerSeries (Fin (n + 1)) V) :
    MvPowerSeries.constantCoeff (PowerSeries.coeff m (regularMixedLastEquiv V n f)) =
      MvPowerSeries.coeff (Finsupp.single (Fin.last n) m) f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, regularMixedLastEquiv, AlgEquiv.trans_apply,
    MvPowerSeries.coeff_coeff_optionEquivLeft, Finsupp.optionElim_zero]
  have h1 : (Finsupp.single none m : Option (Fin n) →₀ ℕ) =
      Finsupp.embDomain (finSuccEquivLast (n := n)).toEmbedding
        (Finsupp.single (Fin.last n) m) := by
    rw [Finsupp.embDomain_single, Equiv.coe_toEmbedding, finSuccEquivLast_last]
  rw [h1]
  exact MvPowerSeries.coeff_embDomain_rename _ f _

lemma regularMixed_mem_maximalIdeal_iff {V : Type*} [CommRing V] [IsLocalRing V] {σ : Type*}
    (f : MvPowerSeries σ V) :
    f ∈ maximalIdeal (MvPowerSeries σ V) ↔ MvPowerSeries.constantCoeff f ∈ maximalIdeal V := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, ← mem_nonunits_iff,
    ← mem_maximalIdeal]

private lemma regularMixed_exists_equiv_distinguished {V : Type*} [CommRing V] [IsLocalRing V] {n : ℕ}
    [IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) V)) (MvPowerSeries (Fin n) V)]
    (g : MvPowerSeries (Fin (n + 1)) V) (hg : MvPowerSeries.map (residue V) g ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n + 1)) V ≃+* PowerSeries (MvPowerSeries (Fin n) V),
      ∃ W : Polynomial (MvPowerSeries (Fin n) V), ∃ h : PowerSeries (MvPowerSeries (Fin n) V),
      (e g).IsWeierstrassFactorization W h := by
  obtain ⟨θ, m, hm⟩ := regularMixed_exists_ringEquiv_coeff g hg
  refine ⟨θ.trans (regularMixedLastEquiv V n).toRingEquiv, ?_⟩
  obtain ⟨W, h, hWh⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := (θ.trans (regularMixedLastEquiv V n).toRingEquiv) g) (by
      intro h0
      apply hm
      have := congrArg (PowerSeries.coeff m) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, regularMixed_mem_maximalIdeal_iff,
        RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
        regularMixedLastEquiv_constantCoeff_coeff] at this
      exact (residue_eq_zero_iff _).mpr this)
  exact ⟨W, h, hWh⟩

lemma regularMixed_exists_algEquiv_coeff {V : Type*} [CommRing V] [IsLocalRing V] {n : ℕ}
    (g : MvPowerSeries (Fin (n + 1)) V) (hg : MvPowerSeries.map (residue V) g ≠ 0) :
    ∃ θ : MvPowerSeries (Fin (n + 1)) V ≃ₐ[V] MvPowerSeries (Fin (n + 1)) V, ∃ m : ℕ,
      residue V (MvPowerSeries.coeff (Finsupp.single (Fin.last n) m) (θ g)) ≠ 0 := by
  obtain ⟨a, ha, m, hm⟩ := powerSeries_exists_subst_pow_ne_zero _ hg
  have hS := regularMixedShear_hasSubst a ha (1 : V)
  have hinv : Function.Bijective (MvPowerSeries.subst (R := V) (regularMixedShear a (1 : V))) := by
    rw [Function.bijective_iff_has_inverse]
    refine ⟨MvPowerSeries.subst (regularMixedShear a (-1 : V)), fun f => ?_, fun f => ?_⟩
    · exact regularMixedShear_comp a ha 1 f
    · have := regularMixedShear_comp a ha (-1 : V) f
      rwa [neg_neg] at this
  rw [← MvPowerSeries.coe_substAlgHom (R := V) hS] at hinv
  refine ⟨AlgEquiv.ofBijective (MvPowerSeries.substAlgHom (R := V) hS) hinv, m, ?_⟩
  rw [AlgEquiv.ofBijective_apply, MvPowerSeries.substAlgHom_apply, ← MvPowerSeries.coeff_map,
    MvPowerSeries.map_subst hS]
  have hfun : (fun i => MvPowerSeries.map (residue V) (regularMixedShear a (1 : V) i)) =
      regularMixedShear a (1 : ResidueField V) := funext (regularMixedShear_map _ a)
  have hfun2 : regularMixedShear a (1 : ResidueField V) = fun i => if i = Fin.last n then
      (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField V))
      else MvPowerSeries.X i + MvPowerSeries.X (Fin.last n) ^ a i := by
    funext i
    simp only [regularMixedShear, map_one, one_mul]
  rw [hfun, hfun2]
  exact hm

lemma regularMixed_exists_algEquiv_distinguished {V : Type*} [CommRing V] [IsLocalRing V] {n : ℕ}
    [IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) V)) (MvPowerSeries (Fin n) V)]
    (g : MvPowerSeries (Fin (n + 1)) V) (hg : MvPowerSeries.map (residue V) g ≠ 0) :
    ∃ e : MvPowerSeries (Fin (n + 1)) V ≃ₐ[V] PowerSeries (MvPowerSeries (Fin n) V),
      ∃ W : Polynomial (MvPowerSeries (Fin n) V), ∃ h : PowerSeries (MvPowerSeries (Fin n) V),
      (e g).IsWeierstrassFactorization W h := by
  obtain ⟨θ, m, hm⟩ := regularMixed_exists_algEquiv_coeff g hg
  refine ⟨θ.trans (regularMixedLastEquiv V n), ?_⟩
  obtain ⟨W, h, hWh⟩ := PowerSeries.exists_isWeierstrassFactorization
    (g := (θ.trans (regularMixedLastEquiv V n)) g) (by
      intro h0
      apply hm
      have := congrArg (PowerSeries.coeff m) h0
      rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, regularMixed_mem_maximalIdeal_iff,
        AlgEquiv.trans_apply, regularMixedLastEquiv_constantCoeff_coeff] at this
      exact (residue_eq_zero_iff _).mpr this)
  exact ⟨W, h, hWh⟩

lemma regularMixed_ker_map {V : Type*} [CommRing V] [IsLocalRing V] {σ : Type*} (q : V)
    (hq : maximalIdeal V = Ideal.span {q}) :
    RingHom.ker (MvPowerSeries.map (residue V) : MvPowerSeries σ V →+* _) =
      Ideal.span {MvPowerSeries.C q} := by
  classical
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hc : ∀ d, MvPowerSeries.coeff d f ∈ Ideal.span {q} := by
      intro d
      have := congrArg (MvPowerSeries.coeff d) hf
      rw [MvPowerSeries.coeff_map, map_zero, residue_eq_zero_iff, hq] at this
      exact this
    choose g hg using fun d => Ideal.mem_span_singleton'.mp (hc d)
    let G : MvPowerSeries σ V := fun d => g d
    rw [Ideal.mem_span_singleton']
    refine ⟨G, ?_⟩
    ext d
    rw [MvPowerSeries.coeff_mul_C]
    exact hg d
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    ext d
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_C, map_zero]
    split_ifs
    · rw [residue_eq_zero_iff, hq]
      exact Ideal.mem_span_singleton_self q
    · exact map_zero _

private lemma regularMixed_map_surjective {V : Type*} [CommRing V] [IsLocalRing V] {σ : Type*} :
    Function.Surjective (MvPowerSeries.map (residue V) : MvPowerSeries σ V →+* _) := by
  intro f
  choose g hg using fun d => residue_surjective (MvPowerSeries.coeff d f)
  let G : MvPowerSeries σ V := fun d => g d
  refine ⟨G, ?_⟩
  ext d
  rw [MvPowerSeries.coeff_map]
  exact hg d

private lemma regularMixed_isRegularLocalRing_bot {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal R)) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Submodule.spanFinrank_bot]
  exact ringKrullDim_nonneg_of_nontrivial

private lemma regularMixed_height_span {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (x : R) (hx : x ≠ 0) [(Ideal.span {x}).IsPrime] : (Ideal.span {x}).height = 1 := by
  have hmin : Ideal.span {x} ∈ (Ideal.span {x}).minimalPrimes :=
    ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩
  have h1 : (Ideal.span {x}).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have h2 : (Ideal.span {x}).height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot]
    exact hx
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h2)

private lemma regularMixed_isRegularLocalRing_span {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (x : R) (hx : x ≠ 0) [(Ideal.span {x}).IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (Ideal.span {x})) := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton,
    IsLocalization.AtPrime.ringKrullDim_eq_height (Ideal.span {x}), regularMixed_height_span x hx]
  have h := Submodule.spanFinrank_span_le_ncard_of_finite
    (R := Localization.AtPrime (Ideal.span {x})) (Set.finite_singleton (algebraMap R (Localization.AtPrime (Ideal.span {x})) x))
  rw [Set.ncard_singleton] at h
  exact_mod_cast h

private lemma regularMixed_isRegularLocalRing_of_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (y : Ideal S) [y.IsPrime] (z : Ideal R) [z.IsPrime] (hz : ∀ r, r ∈ z ↔ e r ∈ y)
    (h : IsRegularLocalRing (Localization.AtPrime z)) :
    IsRegularLocalRing (Localization.AtPrime y) := by
  have H : z.primeCompl.map (e : R →* S) = y.primeCompl := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact fun hy => hr ((hz r).mpr hy)
    · intro hs
      refine ⟨e.symm s, fun hc => hs ?_, by simp⟩
      simpa using (hz _).mp hc
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (S := Localization.AtPrime z)
      (Q := Localization.AtPrime y) e H)

private lemma regularMixed_eq_span_of_le {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (x : R) (hxm : x ∈ maximalIdeal R) (y : Ideal R) [y.IsPrime]
    (hy : y ≤ Ideal.span {x}) (hy0 : y ≠ ⊥) : y = Ideal.span {x} := by
  by_cases hxy : x ∈ y
  · exact le_antisymm hy ((Ideal.span_singleton_le_iff_mem _).mpr hxy)
  · exfalso
    apply hy0
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) y
      (IsNoetherian.noetherian y) ?_ ?_
    · intro g hg
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hy hg)
      have ha : a ∈ y := ((inferInstance : y.IsPrime).mem_or_mem hg).resolve_right hxy
      rw [smul_eq_mul, mul_comm a x]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) ha
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hxm

private lemma regularMixed_mem_map_of_factorization {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (P : Ideal R) {g : R} (hg : g ∈ P) {W h : S} (heq : e g = W * h) (hh : IsUnit h) :
    W ∈ P.map e := by
  have h1 : e g ∈ P.map e := Ideal.mem_map_of_mem _ hg
  obtain ⟨u, rfl⟩ := hh
  rw [heq] at h1
  have := Ideal.mul_mem_right (↑u⁻¹ : S) _ h1
  simpa [mul_assoc] using this

private lemma regularMixed_isIntegral_quotient_of_monic {A : Type*} [CommRing A] (W : Polynomial A)
    (hW : W.Monic) (P : Ideal (Polynomial A)) (hWP : W ∈ P) :
    Algebra.IsIntegral A (Polynomial A ⧸ P) := by
  have : Module.Finite A (AdjoinRoot W) := (AdjoinRoot.powerBasis' hW).finite
  have : Algebra.IsIntegral A (Polynomial A ⧸ Ideal.span {W}) := by
    have h := Algebra.IsIntegral.of_finite A (AdjoinRoot W)
    exact h
  have hle : Ideal.span {W} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hWP
  exact Algebra.IsIntegral.of_surjective (Ideal.Quotient.factorₐ A hle)
    (Ideal.Quotient.factor_surjective hle)

private lemma regularMixed_eq_of_monic {A : Type*} [CommRing A] (W : Polynomial A) (hW : W.Monic)
    (Q P : Ideal (Polynomial A)) [Q.IsPrime] (hWQ : W ∈ Q) (hQP : Q ≤ P)
    (hc : P.comap (algebraMap A (Polynomial A)) ≤ Q.comap (algebraMap A (Polynomial A))) : Q = P := by
  by_contra hne
  obtain ⟨x, hxP, hxQ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hQP hne)
  have : Algebra.IsIntegral A (Polynomial A ⧸ Q) := regularMixed_isIntegral_quotient_of_monic W hW Q hWQ
  have : IsDomain (Polynomial A ⧸ Q) := Ideal.Quotient.isDomain Q
  have hbot : (⊥ : Ideal (Polynomial A ⧸ Q)).IsPrime := Ideal.isPrime_bot
  have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := A) (I := (⊥ : Ideal (Polynomial A ⧸ Q)))
    (J := P.map (Ideal.Quotient.mk Q)) bot_le (x := Ideal.Quotient.mk Q x)
    ⟨Ideal.mem_map_of_mem _ hxP, fun h => hxQ (Ideal.Quotient.eq_zero_iff_mem.mp
      ((Submodule.mem_bot _).mp h))⟩ (Algebra.IsIntegral.isIntegral _)
  have halg : algebraMap A (Polynomial A ⧸ Q) =
      (Ideal.Quotient.mk Q).comp (algebraMap A (Polynomial A)) := rfl
  have h1 : (⊥ : Ideal (Polynomial A ⧸ Q)).comap (algebraMap A (Polynomial A ⧸ Q)) =
      Q.comap (algebraMap A (Polynomial A)) := by
    rw [halg, ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have h2 : (P.map (Ideal.Quotient.mk Q)).comap (algebraMap A (Polynomial A ⧸ Q)) =
      P.comap (algebraMap A (Polynomial A)) := by
    rw [halg, ← Ideal.comap_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hQP]
  change (⊥ : Ideal (Polynomial A ⧸ Q)).comap (algebraMap A (Polynomial A ⧸ Q)) <
    (P.map (Ideal.Quotient.mk Q)).comap (algebraMap A (Polynomial A ⧸ Q)) at hlt
  rw [h1, h2] at hlt
  exact absurd hc (not_le_of_gt hlt)

private lemma regularMixed_height_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A]
    (P : Ideal (Polynomial A)) [P.IsPrime] (W : Polynomial A) (hW : W.Monic) (hWP : W ∈ P) :
    P.height = (P.comap (algebraMap A (Polynomial A))).height + 1 := by
  set p := P.comap (algebraMap A (Polynomial A)) with hp
  have : P.LiesOver p := ⟨rfl⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  congr 1
  set I := p.map (algebraMap A (Polynomial A)) with hI
  have hIP : I ≤ P := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hpprime : p.IsPrime := by rw [hp]; infer_instance
  have hIprime : I.IsPrime := by
    rw [hI, Polynomial.algebraMap_eq]; exact Ideal.isPrime_map_C_of_isPrime
  have : IsDomain (Polynomial A ⧸ I) := Ideal.Quotient.isDomain I
  set Pb := P.map (Ideal.Quotient.mk I) with hPb
  have hPbprime : Pb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hWI : W ∉ I := by
    intro h
    have := (Ideal.mem_map_C_iff.mp (by rwa [hI, Polynomial.algebraMap_eq] at h)) W.natDegree
    rw [hW.coeff_natDegree] at this
    exact hpprime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hmin : Pb ∈ (Ideal.span {Ideal.Quotient.mk I W}).minimalPrimes := by
    refine ⟨⟨hPbprime, (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hWP)⟩,
      fun Q ⟨hQ, hWQ⟩ hQP => ?_⟩
    set Qt := Q.comap (Ideal.Quotient.mk I) with hQt
    have hQtp : Qt.IsPrime := Ideal.comap_isPrime _ _
    have hWQt : W ∈ Qt := Ideal.mem_comap.mpr ((Ideal.span_singleton_le_iff_mem _).mp hWQ)
    have hIQt : I ≤ Qt := by
      intro x hx
      rw [hQt, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact Q.zero_mem
    have hQtP : Qt ≤ P := by
      have h1 : Qt ≤ Pb.comap (Ideal.Quotient.mk I) := Ideal.comap_mono hQP
      rwa [hPb, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hIP] at h1
    have hc : p ≤ Qt.comap (algebraMap A (Polynomial A)) := fun a ha => hIQt (Ideal.mem_map_of_mem _ ha)
    have heq := regularMixed_eq_of_monic W hW Qt P hWQt hQtP hc
    have : Pb = Q := by
      rw [hPb, ← heq, hQt, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact this.le
  have h1 : Pb.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Pb hmin
  have h2 : Pb ≠ ⊥ := by
    intro h
    have : Ideal.Quotient.mk I W ∈ Pb := Ideal.mem_map_of_mem _ hWP
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact hWI this
  have h3 : Pb.height ≠ 0 := fun h => h2 (Ideal.height_eq_zero_iff_eq_bot.mp h)
  exact le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h3)

private lemma regularMixed_exists_poly {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (W : Polynomial A) (hW : W.IsDistinguishedAt (maximalIdeal A))
    (f : PowerSeries A) : ∃ (q : Polynomial A) (t : PowerSeries A), f = q + t * W := by
  have H := hW.isWeierstrassDivisorAt'
  have hD := H.isWeierstrassDivisionAt_div_mod f
  refine ⟨H.mod f, H.div f, ?_⟩
  nth_rewrite 1 [hD.eq_mul_add]
  ring

section Induction

variable {V : Type*} [CommRing V] [IsDomain V] [IsLocalRing V] [IsNoetherianRing V]
  [IsAdicComplete (maximalIdeal V) V]

private instance regularMixed_isDomain {σ : Type*} : IsDomain (MvPowerSeries σ V) :=
  NoZeroDivisors.to_isDomain _

private lemma regularMixed_C_ne_zero {σ : Type*} {q : V} (hq0 : q ≠ 0) :
    (MvPowerSeries.C q : MvPowerSeries σ V) ≠ 0 := fun h =>
  hq0 (by simpa using congrArg MvPowerSeries.constantCoeff h)

private lemma regularMixed_C_mem {σ : Type*} {q : V} (hq : maximalIdeal V = Ideal.span {q}) :
    (MvPowerSeries.C q : MvPowerSeries σ V) ∈ maximalIdeal (MvPowerSeries σ V) := by
  rw [regularMixed_mem_maximalIdeal_iff, MvPowerSeries.constantCoeff_C, hq]
  exact Ideal.mem_span_singleton_self q

private lemma regularMixed_stepB {n : ℕ} (q : V) (hq0 : q ≠ 0) (hq : maximalIdeal V = Ideal.span {q})
    (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime] (hy : y ≤ Ideal.span {MvPowerSeries.C q})
    (hy0 : y ≠ ⊥) :
    IsRegularLocalRing (Localization.AtPrime y) ∧
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by
  have hyeq := regularMixed_eq_span_of_le _ (regularMixed_C_mem hq) y hy hy0
  have hCq0 := regularMixed_C_ne_zero (σ := Fin n) hq0
  subst hyeq
  refine ⟨regularMixed_isRegularLocalRing_span _ hCq0, ?_⟩
  rw [regularMixed_height_span _ hCq0]
  have hdim : ringKrullDim (MvPowerSeries (Fin n) V ⧸ Ideal.span {MvPowerSeries.C q}) = n := by
    rw [← regularMixed_ker_map q hq, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective regularMixed_map_surjective),
      ringKrullDim_mvPowerSeries, Fintype.card_fin]
  rw [hdim, WithBot.coe_one, Nat.cast_succ, add_comm]

private lemma regularMixed_stepA {n : ℕ} (ihR : IsRegularRing (MvPowerSeries (Fin n) V))
    (ihH : ∀ (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime],
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
        ((n + 1 : ℕ) : WithBot ℕ∞))
    (y : Ideal (MvPowerSeries (Fin (n + 1)) V)) [y.IsPrime] (g : MvPowerSeries (Fin (n + 1)) V)
    (hgy : g ∈ y) (hg : MvPowerSeries.map (residue V) g ≠ 0) :
    IsRegularLocalRing (Localization.AtPrime y) ∧
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin (n + 1)) V ⧸ y) =
        ((n + 1 + 1 : ℕ) : WithBot ℕ∞) := by
  have := regularMixed_isAdicComplete (V := V) n
  have := ihR
  obtain ⟨e, W, h, hWh⟩ := regularMixed_exists_equiv_distinguished g hg
  have hyp : (y.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hWy : (W : PowerSeries (MvPowerSeries (Fin n) V)) ∈ y.map e :=
    regularMixed_mem_map_of_factorization e y hgy hWh.eq_mul hWh.isUnit
  have hWm : W.Monic := hWh.isDistinguishedAt.monic
  have hWd : ∀ i < W.natDegree, W.coeff i ∈ maximalIdeal (MvPowerSeries (Fin n) V) :=
    fun i hi => hWh.isDistinguishedAt.mem hi
  have hWy0 : W ∈ (y.map e).comap Polynomial.coeToPowerSeries.ringHom := hWy
  constructor
  · have hreg : IsRegularLocalRing (Localization.AtPrime (y.map e)) :=
      powerSeries_isRegularLocalRing_of_distinguished W hWm hWd (y.map e) hWy inferInstance
    refine regularMixed_isRegularLocalRing_of_equiv e.symm y (y.map e) (fun r => ?_) hreg
    rw [Ideal.mem_map_iff_of_surjective e e.surjective]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hr
      exact ⟨e.symm r, hr, by simp⟩
  · have hht : y.height = (((y.map e).comap Polynomial.coeToPowerSeries.ringHom).comap
        (algebraMap (MvPowerSeries (Fin n) V) (Polynomial (MvPowerSeries (Fin n) V)))).height + 1 := by
      rw [← RingEquiv.height_map e y, powerSeries_height_eq_of_distinguished W hWm hWd (y.map e) hWy,
        regularMixed_height_polynomial _ W hWm hWy0]
    have hdim1 : ringKrullDim (MvPowerSeries (Fin (n + 1)) V ⧸ y) =
        ringKrullDim (PowerSeries (MvPowerSeries (Fin n) V) ⧸ y.map e) :=
      ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv y (y.map e) e rfl)
    have hdim2 : ringKrullDim (PowerSeries (MvPowerSeries (Fin n) V) ⧸ y.map e) =
        ringKrullDim (Polynomial (MvPowerSeries (Fin n) V) ⧸
          (y.map e).comap Polynomial.coeToPowerSeries.ringHom) := by
      let φ : Polynomial (MvPowerSeries (Fin n) V) →+*
          PowerSeries (MvPowerSeries (Fin n) V) ⧸ y.map e :=
        (Ideal.Quotient.mk (y.map e)).comp Polynomial.coeToPowerSeries.ringHom
      have hφ : Function.Surjective φ := by
        intro f
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
        obtain ⟨r, t, hf⟩ := regularMixed_exists_poly W hWh.isDistinguishedAt f
        refine ⟨r, ?_⟩
        show Ideal.Quotient.mk (y.map e) (r : PowerSeries (MvPowerSeries (Fin n) V)) =
          Ideal.Quotient.mk (y.map e) f
        rw [Ideal.Quotient.eq, hf]
        have : (r : PowerSeries (MvPowerSeries (Fin n) V)) - (r + t * W) = -(t * W) := by ring
        rw [this]
        exact (y.map e).neg_mem ((y.map e).mul_mem_left _ hWy)
      have hker : RingHom.ker φ = (y.map e).comap Polynomial.coeToPowerSeries.ringHom := by
        rw [← RingHom.comap_ker, Ideal.mk_ker]
      exact (ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hφ))).symm
    have hdim3 : ringKrullDim (Polynomial (MvPowerSeries (Fin n) V) ⧸
          (y.map e).comap Polynomial.coeToPowerSeries.ringHom) =
        ringKrullDim (MvPowerSeries (Fin n) V ⧸ (((y.map e).comap
          Polynomial.coeToPowerSeries.ringHom).comap
            (algebraMap (MvPowerSeries (Fin n) V) (Polynomial (MvPowerSeries (Fin n) V))))) := by
      have : Algebra.IsIntegral (MvPowerSeries (Fin n) V) (Polynomial (MvPowerSeries (Fin n) V) ⧸
          (y.map e).comap Polynomial.coeToPowerSeries.ringHom) :=
        regularMixed_isIntegral_quotient_of_monic W hWm _ hWy0
      have : Algebra.IsIntegral (MvPowerSeries (Fin n) V ⧸ (((y.map e).comap
          Polynomial.coeToPowerSeries.ringHom).comap
            (algebraMap (MvPowerSeries (Fin n) V) (Polynomial (MvPowerSeries (Fin n) V)))))
          (Polynomial (MvPowerSeries (Fin n) V) ⧸
            (y.map e).comap Polynomial.coeToPowerSeries.ringHom) :=
        Algebra.IsIntegral.tower_top (MvPowerSeries (Fin n) V)
      exact (ringKrullDim_eq_of_isIntegral Ideal.algebraMap_quotient_injective).symm
    rw [hht, hdim1, hdim2, hdim3, WithBot.coe_add, WithBot.coe_one, add_right_comm, ihH,
      Nat.cast_succ (n + 1)]

private lemma regularMixed_map_eq_zero_of_fin_zero (g : MvPowerSeries (Fin 0) V)
    (hg : g ∈ maximalIdeal (MvPowerSeries (Fin 0) V)) : MvPowerSeries.map (residue V) g = 0 := by
  ext d
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  rw [MvPowerSeries.coeff_map, map_zero, residue_eq_zero_iff,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (regularMixed_mem_maximalIdeal_iff g).mp hg

private lemma regularMixed_level (q : V) (hq0 : q ≠ 0) (hq : maximalIdeal V = Ideal.span {q}) (n : ℕ)
    (hA : ∀ (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime] (g : MvPowerSeries (Fin n) V), g ∈ y →
      MvPowerSeries.map (residue V) g ≠ 0 → IsRegularLocalRing (Localization.AtPrime y) ∧
        (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
          ((n + 1 : ℕ) : WithBot ℕ∞)) :
    IsRegularRing (MvPowerSeries (Fin n) V) ∧ ∀ (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime],
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by
  have step : ∀ (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime], y ≠ ⊥ →
      IsRegularLocalRing (Localization.AtPrime y) ∧
        (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
          ((n + 1 : ℕ) : WithBot ℕ∞) := by
    intro y _ hy0
    by_cases hle : y ≤ Ideal.span {MvPowerSeries.C q}
    · exact regularMixed_stepB q hq0 hq y hle hy0
    · obtain ⟨g, hgy, hgq⟩ := SetLike.not_le_iff_exists.mp hle
      exact hA y g hgy (fun h => hgq (by rw [← regularMixed_ker_map q hq]; exact h))
  have hm0 : maximalIdeal (MvPowerSeries (Fin n) V) ≠ ⊥ := fun h =>
    regularMixed_C_ne_zero (σ := Fin n) hq0 (by
      rw [← Ideal.mem_bot, ← h]; exact regularMixed_C_mem hq)
  have hmax := (step (maximalIdeal _) hm0).2
  rw [ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      inferInstance), add_zero, IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at hmax
  refine ⟨isRegularRing_iff.mpr fun y _ => ?_, fun y _ => ?_⟩
  · by_cases hy0 : y = ⊥
    · subst hy0
      exact regularMixed_isRegularLocalRing_bot
    · exact (step y hy0).1
  · by_cases hy0 : y = ⊥
    · subst hy0
      rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), hmax]
      simp
    · exact (step y hy0).2

private lemma regularMixed_main (q : V) (hq0 : q ≠ 0) (hq : maximalIdeal V = Ideal.span {q}) (n : ℕ) :
    IsRegularRing (MvPowerSeries (Fin n) V) ∧ ∀ (y : Ideal (MvPowerSeries (Fin n) V)) [y.IsPrime],
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) V ⧸ y) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by
  induction n with
  | zero =>
    refine regularMixed_level q hq0 hq 0 fun y hy g hgy hg => ?_
    exact absurd (regularMixed_map_eq_zero_of_fin_zero g (le_maximalIdeal hy.ne_top hgy)) hg
  | succ k ih =>
    exact regularMixed_level q hq0 hq (k + 1) fun y _ g hgy hg =>
      regularMixed_stepA ih.1 ih.2 y g hgy hg

end Induction

section Cohen

variable {p : ℕ} [Fact p.Prime] {C : Type u} [CommRing C]

private lemma regularMixed_cohen_main (hC : IsCohenRing p C) (n : ℕ) :
    IsRegularRing (MvPowerSeries (Fin n) C) ∧ ∀ (y : Ideal (MvPowerSeries (Fin n) C)) [y.IsPrime],
      (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) C ⧸ y) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by
  have := hC.isDomain
  have := hC.isLocalRing
  have := hC.isDiscreteValuationRing
  have hmax := regularMixed_maximalIdeal_eq hC
  have : IsAdicComplete (maximalIdeal C) C := by
    rw [hmax]
    exact hC.isAdicComplete
  exact regularMixed_main (p : C) hC.natCast_ne_zero hmax n

theorem regularMixed_isNoetherianRing (hC : IsCohenRing p C) (n : ℕ) :
    IsNoetherianRing (MvPowerSeries (Fin n) C) := by
  have := (regularMixed_cohen_main hC n).1
  infer_instance

theorem regularMixed_isRegularLocalRing (hC : IsCohenRing p C) (n : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin n) C) := by
  have := hC.isLocalRing
  have := (regularMixed_cohen_main hC n).1
  exact IsRegularLocalRing.of_isRegularRing_of_isLocalRing _

theorem regularMixed_ringKrullDim (hC : IsCohenRing p C) (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) C) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
  have := hC.isDomain
  have h := (regularMixed_cohen_main hC n).2 ⊥
  rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)] at h
  simpa using h

theorem regularMixed_localization_isRegularLocalRing_of_mem (hC : IsCohenRing p C) (n : ℕ)
    (y : Ideal (MvPowerSeries (Fin n) C)) [y.IsPrime] (hy : (p : MvPowerSeries (Fin n) C) ∈ y) :
    IsRegularLocalRing (Localization.AtPrime y) :=
  (regularMixed_cohen_main hC n).1.isRegularLocalRing_localization y

theorem regularMixed_localization_isRegularLocalRing_of_not_mem (hC : IsCohenRing p C) (n : ℕ)
    (y : Ideal (MvPowerSeries (Fin n) C)) [y.IsPrime] (hy : (p : MvPowerSeries (Fin n) C) ∉ y) :
    IsRegularLocalRing (Localization.AtPrime y) :=
  (regularMixed_cohen_main hC n).1.isRegularLocalRing_localization y

theorem regularMixed_isRegularRing (hC : IsCohenRing p C) (n : ℕ) :
    IsRegularRing (MvPowerSeries (Fin n) C) :=
  (regularMixed_cohen_main hC n).1

theorem regularMixed_height_add_ringKrullDim (hC : IsCohenRing p C) (n : ℕ)
    (y : Ideal (MvPowerSeries (Fin n) C)) [y.IsPrime] :
    (y.height : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) C ⧸ y) =
      ((n + 1 : ℕ) : WithBot ℕ∞) :=
  (regularMixed_cohen_main hC n).2 y

end Cohen

end LargeCharacteristic.Mixed

end
