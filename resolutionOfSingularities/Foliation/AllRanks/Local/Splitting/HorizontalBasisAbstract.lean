import Mathlib

namespace Foliation.AllRanks.Local.Splitting

open LieModule

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Comm

variable {Ω V : Type*} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem connection_pow_succ_apply (nab : V →+ V) (T U : Module.End Ω V) (hTU : T * U = U * T)
    (h : ∀ v, nab (T v) = T (nab v) + U v) :
    ∀ (m : ℕ) (v : V), nab ((T ^ (m + 1)) v) =
      (T ^ (m + 1)) (nab v) + ((m + 1 : ℕ) : Ω) • (T ^ m) (U v) := by
  intro m
  induction m with
  | zero => intro v; simp [h]
  | succ m ih =>
    intro v
    have hc : Commute T U := hTU
    have hc' : ∀ w, U ((T ^ (m + 1)) w) = (T ^ (m + 1)) (U w) := fun w => by
      have := LinearMap.congr_fun ((Commute.pow_left hc (m + 1)).eq) w
      simpa [Module.End.mul_apply] using this.symm
    rw [pow_succ' T (m + 1), Module.End.mul_apply, h, ih, hc' v, map_add, map_smul,
      ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', ← pow_succ']
    rw [add_assoc]
    congr 1
    push_cast
    simp only [add_smul, one_smul]

theorem pow_two_mul_connection_eq_zero (nab : V →+ V) (T U : Module.End Ω V) (hTU : T * U = U * T)
    (h : ∀ v, nab (T v) = T (nab v) + U v) (m : ℕ) (w : V) (hw : (T ^ m) w = 0) :
    (T ^ (2 * m)) (nab w) = 0 := by
  cases m with
  | zero => simp at hw; subst hw; simp
  | succ m =>
    have key := connection_pow_succ_apply nab T U hTU h m w
    rw [hw, map_zero] at key
    have hc : Commute T U := hTU

    have e1 : (T ^ (m + 1)) ((T ^ (m + 1)) (nab w)) = -(((m + 1 : ℕ) : Ω) • (T ^ (m + 1)) ((T ^ m) (U w))) := by
      rw [eq_neg_iff_add_eq_zero, ← map_smul, ← map_add, ← key, map_zero]
    have e2 : (T ^ (m + 1)) ((T ^ m) (U w)) = U ((T ^ m) ((T ^ (m + 1)) w)) := by
      rw [← Module.End.mul_apply, ← pow_add]
      have := LinearMap.congr_fun ((Commute.pow_left hc (m + 1 + m)).eq) w
      rw [← Module.End.mul_apply, this, Module.End.mul_apply, show m + 1 + m = m + (m + 1) by omega, pow_add,
        Module.End.mul_apply]
    rw [e2, hw, map_zero, map_zero, smul_zero, neg_zero, ← Module.End.mul_apply, ← pow_add] at e1
    rw [show 2 * (m + 1) = m + 1 + (m + 1) by omega]
    exact e1

theorem eq_zero_of_connection_commutator_locallyNilpotent [CharZero Ω] (nab : V →+ V) (N : Submodule Ω V) (hN : N ≠ ⊥)
    (hnabN : ∀ w ∈ N, nab w ∈ N) (T n : Module.End Ω V) (d : Ω) (hTn : T * n = n * T)
    (h : ∀ v, nab (T v) = T (nab v) + (d • v + n v))
    (hT : ∃ m, ∀ w ∈ N, (T ^ m) w = 0)
    (hnN : ∀ w ∈ N, n w ∈ N) (hn : ∀ w ∈ N, ∃ j, (n ^ j) w = 0) : d = 0 := by
  classical
  by_contra hd
  let U : Module.End Ω V := d • 1 + n
  have hU : ∀ v, U v = d • v + n v := fun v => by simp [U]
  have hTU : T * U = U * T := by
    simp only [U, mul_add, add_mul, hTn, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have h' : ∀ v, nab (T v) = T (nab v) + U v := fun v => by rw [hU]; exact h v
  let m0 := Nat.find hT
  have hm0 : ∀ w ∈ N, (T ^ m0) w = 0 := Nat.find_spec hT
  obtain ⟨w0, hw0N, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hm0pos : m0 ≠ 0 := by
    intro h0
    have := hm0 w0 hw0N
    rw [h0, pow_zero, Module.End.one_apply] at this
    exact hw0 this
  obtain ⟨m, hm⟩ : ∃ m, m0 = m + 1 := Nat.exists_eq_succ_of_ne_zero hm0pos
  have hm0' : ∀ w ∈ N, (T ^ (m + 1)) w = 0 := by rw [← hm]; exact hm0

  have hTmU : ∀ w ∈ N, (T ^ m) (U w) = 0 := by
    intro w hw
    have key := connection_pow_succ_apply nab T U hTU h' m w
    rw [hm0' w hw, map_zero, hm0' _ (hnabN w hw), zero_add] at key
    have hne : ((m + 1 : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact (smul_eq_zero.mp key.symm).resolve_left hne

  have hpow : ∀ j, ∀ w ∈ N, (d ^ j) • (T ^ m) w = ((-1 : Ω) ^ j) • (T ^ m) ((n ^ j) w) := by
    intro j
    induction j with
    | zero => intro w _; simp
    | succ j ih =>
      intro w hw
      have e := hTmU w hw
      rw [hU, map_add, map_smul, add_eq_zero_iff_eq_neg] at e
      rw [pow_succ, mul_smul, e, smul_neg, ih (n w) (hnN w hw), pow_succ n j, Module.End.mul_apply,
        pow_succ (-1 : Ω) j, mul_neg_one, neg_smul]
  have hall : ∀ w ∈ N, (T ^ m) w = 0 := by
    intro w hw
    obtain ⟨j, hj⟩ := hn w hw
    have := hpow j w hw
    rw [hj, map_zero, smul_zero] at this
    exact (smul_eq_zero.mp this).resolve_left (pow_ne_zero _ hd)
  have := Nat.find_min hT (show m < m0 by omega)
  exact this hall

end Comm

section Main

variable {k Ω V W : Type*} [CommRing k] [Field Ω] [Algebra k Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup W] [Module Ω W]

def commutingRangeLieSubalgebra (ψ : W →ₗ[Ω] Module.End Ω V) (hcomm : ∀ Y Z, ψ Y * ψ Z = ψ Z * ψ Y) :
    LieSubalgebra Ω (Module.End Ω V) where
  toSubmodule := LinearMap.range ψ
  lie_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    rw [Ring.lie_def, hcomm, sub_self]
    exact ⟨0, map_zero ψ⟩

theorem commutingRangeLieSubalgebra_isLieAbelian (ψ : W →ₗ[Ω] Module.End Ω V) (hcomm : ∀ Y Z, ψ Y * ψ Z = ψ Z * ψ Y) :
    IsLieAbelian (commutingRangeLieSubalgebra ψ hcomm) := by
  constructor
  intro x y
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp x.2
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp y.2
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def, ← ha, ← hb, hcomm, sub_self]
  rfl

def toCommutingRangeLieSubalgebra (ψ : W →ₗ[Ω] Module.End Ω V) (hcomm : ∀ Y Z, ψ Y * ψ Z = ψ Z * ψ Y) :
    W →ₗ[Ω] commutingRangeLieSubalgebra ψ hcomm where
  toFun Y := ⟨ψ Y, Y, rfl⟩
  map_add' Y Z := by apply Subtype.ext; simp
  map_smul' c Y := by apply Subtype.ext; simp

theorem exists_basis_killed_by_adjoint [IsAlgClosed Ω] [CharZero Ω] [FiniteDimensional Ω V]
    [FiniteDimensional Ω W]
    (D : Derivation k Ω Ω) (nab : V →+ V) (hnab : ∀ (c : Ω) (v : V), nab (c • v) = D c • v + c • nab v)
    (ad : W →+ W)
    (ψ : W →ₗ[Ω] Module.End Ω V) (hcomm : ∀ Y Z, ψ Y * ψ Z = ψ Z * ψ Y)
    (hnil : ∀ Y, _root_.IsNilpotent (ψ Y) → Y = 0)
    (hcompat : ∀ Y v, ψ (ad Y) v = nab (ψ Y v) - ψ Y (nab v)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) Ω W), ∀ i, ad (b i) = 0 := by
  classical
  set L' := commutingRangeLieSubalgebra ψ hcomm
  haveI : IsLieAbelian L' := commutingRangeLieSubalgebra_isLieAbelian ψ hcomm
  set ψ' := toCommutingRangeLieSubalgebra ψ hcomm
  have hψ' : ∀ Y, ((ψ' Y : L') : Module.End Ω V) = ψ Y := fun Y => rfl
  have hsurj : ∀ x : L', ∃ Y, ψ' Y = x := fun x => by
    obtain ⟨Y, hY⟩ := LinearMap.mem_range.mp x.2
    exact ⟨Y, Subtype.ext hY⟩
  have htoEnd : ∀ (Y : W), toEnd Ω L' V (ψ' Y) = ψ Y := fun Y => rfl
  have hrel : ∀ (Z : W) (c : Ω) (v : V), nab ((ψ Z - c • 1) v) =
      (ψ Z - c • 1) (nab v) + (ψ (ad Z) - D c • (1 : Module.End Ω V)) v := by
    intro Z c v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, hnab, hcompat]
    abel
  have hcommZ : ∀ (Z Z' : W) (c c' : Ω),
      (ψ Z - c • 1) * (ψ Z' - c' • 1) = (ψ Z' - c' • 1) * (ψ Z - c • (1 : Module.End Ω V)) := by
    intro Z Z' c c'
    have hc : Commute (ψ Z) (ψ Z') := hcomm Z Z'
    have h1 : Commute (ψ Z - c • (1 : Module.End Ω V)) (ψ Z' - c' • 1) := by
      refine Commute.sub_left (Commute.sub_right hc ?_) (Commute.sub_right ?_ ?_)
      · exact Commute.smul_right (Commute.one_right _) c'
      · exact Commute.smul_left (Commute.one_left _) c
      · exact Commute.smul_left (Commute.one_left _) c
    exact h1.eq
  have hT : ∀ (χ : L' → Ω) (Z : W),
      (toEnd Ω L' V (ψ' Z) - χ (ψ' Z) • (1 : Module.End Ω V)) = ψ Z - χ (ψ' Z) • 1 := by
    intro χ Z; rw [htoEnd]

  have hstab : ∀ (χ : L' → Ω) (w : V), w ∈ genWeightSpace V χ → nab w ∈ genWeightSpace V χ := by
    intro χ w hw
    rw [mem_genWeightSpace] at hw ⊢
    intro x
    obtain ⟨Z, rfl⟩ := hsurj x
    obtain ⟨m, hm⟩ := hw (ψ' Z)
    refine ⟨2 * m, ?_⟩
    rw [hT] at hm ⊢
    exact pow_two_mul_connection_eq_zero nab _ _ (hcommZ Z (ad Z) _ _) (hrel Z _) m w hm

  have hhor : ∀ (χ : Weight Ω L' V) (Y : W), χ (ψ' (ad Y)) = D (χ (ψ' Y)) := by
    intro χ Y
    set c := χ (ψ' Y)
    set e := χ (ψ' (ad Y))
    let N : Submodule Ω V := (genWeightSpace V (χ : L' → Ω)).toSubmodule
    have hN : N ≠ ⊥ := by
      intro h
      apply χ.genWeightSpace_ne_bot
      exact (LieSubmodule.toSubmodule_eq_bot _).mp h
    have h1 : ∀ v, nab ((ψ Y - c • 1) v) = (ψ Y - c • 1) (nab v) +
        ((e - D c) • v + (ψ (ad Y) - e • (1 : Module.End Ω V)) v) := by
      intro v
      rw [hrel]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_smul]
      abel
    have hTk : ∃ m, ∀ w ∈ N, ((ψ Y - c • (1 : Module.End Ω V)) ^ m) w = 0 := by
      obtain ⟨m, hm⟩ := exists_genWeightSpace_le_ker_of_isNoetherian V (χ : L' → Ω) (ψ' Y)
      refine ⟨m, fun w hw => ?_⟩
      have := hm hw
      rw [LinearMap.mem_ker, Algebra.algebraMap_eq_smul_one, htoEnd] at this
      exact this
    have hnN : ∀ w ∈ N, (ψ (ad Y) - e • (1 : Module.End Ω V)) w ∈ N := by
      intro w hw
      have h2 : ⁅ψ' (ad Y), w⁆ ∈ genWeightSpace V (χ : L' → Ω) := LieSubmodule.lie_mem _ hw
      have h3 : ⁅ψ' (ad Y), w⁆ = ψ (ad Y) w := rfl
      rw [h3] at h2
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
      exact N.sub_mem h2 (N.smul_mem _ hw)
    have hn : ∀ w ∈ N, ∃ j, ((ψ (ad Y) - e • (1 : Module.End Ω V)) ^ j) w = 0 := by
      intro w hw
      have := (mem_genWeightSpace V (χ : L' → Ω) w).mp hw (ψ' (ad Y))
      rw [hT] at this
      exact this
    have := eq_zero_of_connection_commutator_locallyNilpotent nab N hN (fun w hw => hstab χ w hw) (ψ Y - c • 1) (ψ (ad Y) - e • 1) (e - D c)
      (hcommZ Y (ad Y) c e) h1 hTk hnN hn
    exact sub_eq_zero.mp this

  have hsep : ∀ Y : W, (∀ χ : Weight Ω L' V, χ (ψ' Y) = 0) → Y = 0 := by
    intro Y hY
    apply hnil
    have htop : ⨆ χ : Weight Ω L' V, (genWeightSpace V (χ : L' → Ω)).toSubmodule = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' Ω L' V)
    have hle : ⊤ ≤ (ψ Y).maxGenEigenspace 0 := by
      rw [← htop]
      refine iSup_le fun χ => ?_
      intro w hw
      rw [Module.End.mem_maxGenEigenspace]
      have := (mem_genWeightSpace V (χ : L' → Ω) w).mp hw (ψ' Y)
      rw [hT, hY χ] at this
      exact this
    rw [Module.End.maxGenEigenspace_eq, Module.End.genEigenspace_nat] at hle
    refine ⟨(ψ Y).maxGenEigenspaceIndex 0, ?_⟩
    ext v
    have := hle (Submodule.mem_top (x := v))
    rw [LinearMap.mem_ker, zero_smul, sub_zero] at this
    simpa using this

  let lam : Weight Ω L' V → Module.Dual Ω W := fun χ => (χ : L' →ₗ[Ω] Ω).comp ψ'
  have hlam : ∀ χ Y, lam χ Y = χ (ψ' Y) := fun _ _ => rfl
  have hspan : Submodule.span Ω (Set.range lam) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hf0
    set Y := (Module.evalEquiv Ω W).symm f
    have hfY : f = Module.evalEquiv Ω W Y := by simp [Y]
    have hY0 : Y = 0 := hsep Y (fun χ => by
      have := hle (Submodule.subset_span ⟨χ, rfl⟩)
      rw [LinearMap.mem_ker, hfY] at this
      simpa [hlam] using this)
    rw [hfY, hY0, map_zero]
  obtain ⟨s, hst, hsspan, hli⟩ := exists_linearIndependent Ω (Set.range lam)
  let β : Module.Basis s Ω (Module.Dual Ω W) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe, hsspan, hspan])
  have : Finite s := Module.Finite.finite_basis β
  let β' : Module.Basis s Ω W := β.dualBasis.map (Module.evalEquiv Ω W).symm
  have hβ' : ∀ i, ad (β' i) = 0 := by
    intro i
    have hall : ∀ j : s, (j : Module.Dual Ω W) (ad (β' i)) = 0 := by
      intro j
      obtain ⟨χ, hχ⟩ := hst j.2
      have h1 : (j : Module.Dual Ω W) (β' i) = if j = i then 1 else 0 := by
        have := β.dualBasis_apply_self i j
        simp only [β', Module.Basis.map_apply]
        rw [Module.apply_evalEquiv_symm_apply]
        simpa [β, Module.Basis.mk_apply] using this
      rw [← hχ, hlam, hhor, ← hlam, hχ, h1]
      split_ifs <;> simp
    have h2 : Module.evalEquiv Ω W (ad (β' i)) = 0 := by
      apply β.ext
      intro j
      simpa [β, Module.Basis.mk_apply] using hall j
    exact (Module.evalEquiv Ω W).injective (by rw [h2, map_zero])
  refine ⟨Nat.card s, β'.reindex (Finite.equivFin s), fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hβ' _

end Main

end Foliation.AllRanks.Local.Splitting
