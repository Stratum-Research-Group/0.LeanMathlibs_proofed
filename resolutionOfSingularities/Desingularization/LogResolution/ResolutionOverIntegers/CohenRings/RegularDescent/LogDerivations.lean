import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace DerivationOfLift

open TrivSqZeroExt

variable {S : Type u} [CommRing S]

theorem smodEq_smul_top_iff_sub_mem {R : Type*} [CommRing R] (A : Ideal R) (x y : R) :
    x ≡ y [SMOD (A • ⊤ : Submodule R R)] ↔ x - y ∈ A := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem eq_zero_of_forall_mem_pow {cc : Ideal S} (hH : IsHausdorff cc S) (y : S) (hy : ∀ n : ℕ, y ∈ cc ^ n) :
    y = 0 :=
  hH.haus y fun n => (smodEq_smul_top_iff_sub_mem _ _ _).2 (by simpa using hy n)

def epsilonIdeal (S : Type u) [CommRing S] : Ideal (TrivSqZeroExt S S) := Ideal.span {inr 1}

theorem mem_epsilonIdeal {x : TrivSqZeroExt S S} : x ∈ epsilonIdeal S ↔ x.fst = 0 := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp
  · intro hx
    have h1 : x = inl x.snd * inr 1 := by ext <;> simp [hx]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

def extendedIdealSupEpsilon (cc : Ideal S) : Ideal (TrivSqZeroExt S S) := Ideal.map (inlHom S S) cc ⊔ epsilonIdeal S

theorem mem_extendedIdealSupEpsilon {cc : Ideal S} {x : TrivSqZeroExt S S} : x ∈ extendedIdealSupEpsilon cc ↔ x.fst ∈ cc := by
  constructor
  · intro hx
    have h : extendedIdealSupEpsilon cc ≤ Ideal.comap (fstHom S S S) cc := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]; intro a ha; simpa using ha
      · intro y hy; simp [mem_epsilonIdeal.1 hy]
    simpa using h hx
  · intro hx
    rw [← inl_fst_add_inr_snd_eq x]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem (inlHom S S) hx)) (Ideal.mem_sup_right ?_)
    exact mem_epsilonIdeal.2 (by simp)

def filtrationIdeal (cc : Ideal S) (k : ℕ) : Ideal (TrivSqZeroExt S S) where
  carrier := {x | x.fst ∈ cc ^ (k + 1) ∧ x.snd ∈ cc ^ k}
  add_mem' ha hb := ⟨by simpa using Ideal.add_mem _ ha.1 hb.1, by simpa using Ideal.add_mem _ ha.2 hb.2⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c x hx := by
    have h1 : x.fst ∈ cc ^ k := Ideal.pow_le_pow_right (Nat.le_succ k) hx.1
    refine ⟨?_, ?_⟩
    · simpa [smul_eq_mul] using Ideal.mul_mem_left _ c.fst hx.1
    · simp only [smul_eq_mul, snd_mul, op_smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx.2) (Ideal.mul_mem_left _ _ h1)

theorem extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal (cc : Ideal S) (k : ℕ) : extendedIdealSupEpsilon cc ^ (k + 1) ≤ filtrationIdeal cc k := by
  induction k with
  | zero =>
    intro x hx
    rw [pow_one] at hx
    exact ⟨by simpa using mem_extendedIdealSupEpsilon.1 hx, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx' := ih hx
    have hy' := mem_extendedIdealSupEpsilon.1 hy
    refine ⟨?_, ?_⟩
    · simp only [fst_mul]; rw [pow_succ]; exact Ideal.mul_mem_mul hx'.1 hy'
    · simp only [snd_mul, smul_eq_mul, op_smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx'.1) ?_
      rw [pow_succ]; exact Ideal.mul_mem_mul hx'.2 hy'

theorem mem_extendedIdealSupEpsilon_pow_of_mem_pow (cc : Ideal S) (n : ℕ) {x : TrivSqZeroExt S S} (h1 : x.fst ∈ cc ^ n)
    (h2 : x.snd ∈ cc ^ n) : x ∈ extendedIdealSupEpsilon cc ^ n := by
  have hle : Ideal.map (inlHom S S) (cc ^ n) ≤ extendedIdealSupEpsilon cc ^ n := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono le_sup_left n
  rw [← inl_fst_add_inr_snd_eq x]
  refine Ideal.add_mem _ (hle (Ideal.mem_map_of_mem (inlHom S S) h1)) ?_
  have h3 : (inr x.snd : TrivSqZeroExt S S) = inr 1 * inl x.snd := by ext <;> simp
  rw [h3]
  exact Ideal.mul_mem_left _ _ (hle (Ideal.mem_map_of_mem (inlHom S S) h2))

theorem isAdicComplete_extendedIdealSupEpsilon (cc : Ideal S) (hc : IsAdicComplete cc S) :
    IsAdicComplete (extendedIdealSupEpsilon cc) (TrivSqZeroExt S S) := by
  have hH := hc.toIsHausdorff
  have hP := hc.toIsPrecomplete
  rw [isAdicComplete_iff]
  refine ⟨⟨fun x hx => ?_⟩, ⟨fun f hf => ?_⟩⟩
  · have hx' : ∀ n, x ∈ extendedIdealSupEpsilon cc ^ n := fun n => by simpa using (smodEq_smul_top_iff_sub_mem _ _ _).1 (hx n)
    refine TrivSqZeroExt.ext ?_ ?_
    · exact eq_zero_of_forall_mem_pow hH _ fun n =>
        Ideal.pow_le_pow_right (Nat.le_succ n) (extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal cc n (hx' (n + 1))).1
    · exact eq_zero_of_forall_mem_pow hH _ fun n => (extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal cc n (hx' (n + 1))).2
  · have hf' : ∀ {m n : ℕ}, m ≤ n → f (m + 1) - f (n + 1) ∈ filtrationIdeal cc m := fun {m n} h =>
      extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal cc m ((smodEq_smul_top_iff_sub_mem _ _ _).1 (hf (Nat.succ_le_succ h)))
    obtain ⟨a, ha⟩ := hP.prec (f := fun k => (f (k + 1)).fst) fun {m n} h =>
      (smodEq_smul_top_iff_sub_mem _ _ _).2 (by simpa using Ideal.pow_le_pow_right (Nat.le_succ m) (hf' h).1)
    obtain ⟨b, hb⟩ := hP.prec (f := fun k => (f (k + 1)).snd) fun {m n} h =>
      (smodEq_smul_top_iff_sub_mem _ _ _).2 (by simpa using (hf' h).2)
    refine ⟨inl a + inr b, fun n => (smodEq_smul_top_iff_sub_mem _ _ _).2 ?_⟩
    have h1 : f n - f (n + 1) ∈ extendedIdealSupEpsilon cc ^ n := (smodEq_smul_top_iff_sub_mem _ _ _).1 (hf (Nat.le_succ n))
    have h2 : f (n + 1) - (inl a + inr b) ∈ extendedIdealSupEpsilon cc ^ n := by
      apply mem_extendedIdealSupEpsilon_pow_of_mem_pow
      · simpa using (smodEq_smul_top_iff_sub_mem _ _ _).1 (ha n)
      · simpa using (smodEq_smul_top_iff_sub_mem _ _ _).1 (hb n)
    have h3 := Ideal.add_mem _ h1 h2
    rwa [sub_add_sub_cancel] at h3

theorem formalEtaleTarget_extendedIdealSupEpsilon (p : ℕ) (cc : Ideal S) (hfg : cc.FG) (hc : IsAdicComplete cc S) (N : ℕ)
    (hN : (p : S) ^ N ∈ cc) : FormalEtaleTarget p (extendedIdealSupEpsilon cc) (epsilonIdeal S) := by
  refine ⟨?_, isAdicComplete_extendedIdealSupEpsilon cc hc, ⟨N, ?_⟩, le_sup_right, ?_⟩
  · exact Submodule.FG.sup (hfg.map (inlHom S S)) (Submodule.fg_span_singleton _)
  · apply mem_extendedIdealSupEpsilon.2; simpa using hN
  · unfold NilpotentLifting.IsAdicClosed
    apply le_antisymm
    · intro x hx
      have hx0 : ∀ m, x ∈ epsilonIdeal S ⊔ extendedIdealSupEpsilon cc ^ m := fun m => by
        exact (Submodule.mem_iInf _).1 hx m
      have hx' : ∀ m, x.fst ∈ cc ^ m := fun m => by
        obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hx0 (m + 1))
        rw [← hyz, fst_add, mem_epsilonIdeal.1 hy, zero_add]
        exact Ideal.pow_le_pow_right (Nat.le_succ m) (extendedIdealSupEpsilon_pow_succ_le_filtrationIdeal cc m hz).1
      exact mem_epsilonIdeal.2 (eq_zero_of_forall_mem_pow hc.toIsHausdorff _ hx')
    · exact le_iInf fun m => le_sup_left

def derivationOfLift (f : S →+* TrivSqZeroExt S S) (hf : ∀ s, (f s).fst = s) : Derivation ℤ S S :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun s => (f s).snd, map_zero' := by simp, map_add' := fun a b => by simp })
    fun a b => by
      simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, snd_mul,
        hf, smul_eq_mul, op_smul_eq_mul]
      ring

@[simp] theorem derivationOfLift_apply (f : S →+* TrivSqZeroExt S S) (hf : ∀ s, (f s).fst = s) (s : S) :
    derivationOfLift f hf s = (f s).snd := rfl

def ringHomOfDerivation (δ : Derivation ℤ S S) : S →+* TrivSqZeroExt S S where
  toFun s := inl s + inr (δ s)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, smul_eq_mul]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp

@[simp] theorem ringHomOfDerivation_fst (δ : Derivation ℤ S S) (s : S) : (ringHomOfDerivation δ s).fst = s := by simp [ringHomOfDerivation]
@[simp] theorem ringHomOfDerivation_snd (δ : Derivation ℤ S S) (s : S) : (ringHomOfDerivation δ s).snd = δ s := by simp [ringHomOfDerivation]

end DerivationOfLift

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DerivationOfLift in
theorem existsUnique_derivation_of_isPBasisPair (p : ℕ) (hp : p.Prime) {S : Type u} [CommRing S] {d : ℕ}
    (t : Fin d → S) (hS : IsPBasisPair p t) (i : Fin d) :
    ∃! δ : Derivation ℤ S S, ∀ j, δ (t j) = if j = i then 1 else 0 := by
  have hT : FormalEtaleTarget p (extendedIdealSupEpsilon (Ideal.span {(p : S)})) (epsilonIdeal S) :=
    formalEtaleTarget_extendedIdealSupEpsilon p _ (Submodule.fg_span_singleton _) hS.2.1 1
      (by rw [pow_one]; exact Ideal.mem_span_singleton_self (p : S))
  obtain ⟨f, hf0, hft⟩ := FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (PBasisExpansionLifting.formallyEtaleAdicLifting p hp) S d t hS (TrivSqZeroExt S S) _ _ hT
    ((Ideal.Quotient.mk _).comp (TrivSqZeroExt.inlHom S S))
    (fun j => TrivSqZeroExt.inl (t j) + TrivSqZeroExt.inr (if j = i then 1 else 0))
    (fun j => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq]
      exact mem_epsilonIdeal.2 (by split_ifs <;> simp))
  have hfst : ∀ s, (f s).fst = s := fun s => by
    have h := RingHom.congr_fun hf0 s
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq] at h
    simpa [sub_eq_zero] using mem_epsilonIdeal.1 h
  refine ⟨derivationOfLift f hfst, fun j => ?_, fun δ hδ => ?_⟩
  · rw [derivationOfLift_apply, hft j]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  · have h := FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S d t hS (TrivSqZeroExt S S) _ _ hT (ringHomOfDerivation δ) f
      (fun j => by
        rw [hft j]
        ext <;> simp only [ringHomOfDerivation_fst, ringHomOfDerivation_snd, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, hδ j] <;> simp)
      (fun s => mem_epsilonIdeal.2 (by simp [hfst]))
    ext s
    have h2 := congrArg (fun g : S →+* TrivSqZeroExt S S => (g s).snd) h
    simpa using h2

namespace StrictLogChart

variable {p n : ℕ} {S : Type w} [CommRing S]

noncomputable def partialDerivation (C : StrictLogChart p n S) (hp : p.Prime) (i : Fin n) : Derivation ℤ S S :=
  (existsUnique_derivation_of_isPBasisPair p hp C.coord C.fpair i).exists.choose

theorem partialDerivation_coord (C : StrictLogChart p n S) (hp : p.Prime) (i j : Fin n) :
    C.partialDerivation hp i (C.coord j) = if j = i then 1 else 0 :=
  (existsUnique_derivation_of_isPBasisPair p hp C.coord C.fpair i).exists.choose_spec j

noncomputable def logDerivation (C : StrictLogChart p n S) (hp : p.Prime) (i : Fin n) : Derivation ℤ S S := C.logFactor i • C.partialDerivation hp i

theorem logDerivation_coord (C : StrictLogChart p n S) (hp : p.Prime) (i j : Fin n) :
    C.logDerivation hp i (C.coord j) = if j = i then C.logFactor i else 0 := by
  rw [logDerivation, Derivation.smul_apply, partialDerivation_coord]
  split_ifs <;> simp

end StrictLogChart

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
