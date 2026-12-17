import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.NilpotentLifting

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting

open Finset

universe u

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ} {R : Type*} [CommRing R] [CharP R p]
  {t : Fin d → R}

theorem smodEq_smul_top_iff_sub_mem {C : Type*} [CommRing C] (I : Ideal C) (x y : C) :
    x ≡ y [SMOD (I • ⊤ : Submodule C C)] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]

theorem pow_succ_le_self {C : Type*} [CommRing C] (I : Ideal C) (m : ℕ) : I ^ (m + 1) ≤ I :=
  Ideal.pow_le_self m.succ_ne_zero

theorem existsUnique_lift_quotient_pow_succ (ht : IsPBasis R p t) {C : Type u} [CommRing C] [CharP C p]
    (cc : Ideal C) (m : ℕ) (hq : cc ^ (m + 1) ≠ ⊤) (φ0 : R →+* C ⧸ cc) (ts : Fin d → C)
    (hts : ∀ i, Ideal.Quotient.mk cc (ts i) = φ0 (t i)) :
    ∃! φ : R →+* C ⧸ cc ^ (m + 1), (Ideal.Quotient.factor (pow_succ_le_self cc m)).comp φ = φ0 ∧
      ∀ i, φ (t i) = Ideal.Quotient.mk _ (ts i) := by
  have := charP_quotient (p := p) _ hq
  refine hasUniqueNilpotentLifting.{u} ht (C ⧸ cc ^ (m + 1)) (C ⧸ cc) (Ideal.Quotient.factor (pow_succ_le_self cc m))
    (Ideal.Quotient.factor_surjective _) ⟨m + 1, ?_⟩ φ0 _ (fun i => by
      rw [Ideal.Quotient.factor_mk, hts])
  have hker : RingHom.ker (Ideal.Quotient.factor (pow_succ_le_self cc m)) ≤
      cc.map (Ideal.Quotient.mk (cc ^ (m + 1))) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.mem_map_of_mem _ hx
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  calc _ ≤ (cc.map (Ideal.Quotient.mk (cc ^ (m + 1)))) ^ (m + 1) := Ideal.pow_right_mono hker _
    _ = (cc ^ (m + 1)).map (Ideal.Quotient.mk (cc ^ (m + 1))) := (Ideal.map_pow _ _ _).symm
    _ = ⊥ := Ideal.map_quotient_self _
    _ ≤ ⊥ := le_rfl

theorem hasUniqueAdicLiftingCharP (ht : IsPBasis R p t) : HasUniqueAdicLiftingCharP.{u} R p t := by
  intro C _ _ cc _ φ0 ts hts
  have : Nontrivial C := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have hH : IsHausdorff cc C := inferInstance
  have hP : IsPrecomplete cc C := inferInstance
  have hcc : cc ≠ ⊤ := by
    intro h
    apply one_ne_zero (α := C)
    refine hH.haus 1 fun n => ?_
    rw [smodEq_smul_top_iff_sub_mem, h, Ideal.top_pow]; trivial
  have hq : ∀ m : ℕ, cc ^ (m + 1) ≠ ⊤ := fun m h =>
    hcc (top_le_iff.1 (h ▸ pow_succ_le_self cc m))
  have E := fun m => existsUnique_lift_quotient_pow_succ ht cc m (hq m) φ0 ts hts
  let ψ : ∀ m, R →+* C ⧸ cc ^ (m + 1) := fun m => (E m).exists.choose
  have hψ : ∀ m, (Ideal.Quotient.factor (pow_succ_le_self cc m)).comp (ψ m) = φ0 ∧
      ∀ i, ψ m (t i) = Ideal.Quotient.mk _ (ts i) := fun m => (E m).exists.choose_spec
  let f : ℕ → R → C := fun m r => (Ideal.Quotient.mk_surjective (ψ m r)).choose
  have hf : ∀ m r, Ideal.Quotient.mk _ (f m r) = ψ m r := fun m r =>
    (Ideal.Quotient.mk_surjective (ψ m r)).choose_spec
  have uniq : ∀ (φ₁ φ₂ : R →+* C), (Ideal.Quotient.mk cc).comp φ₁ = φ0 → (∀ i, φ₁ (t i) = ts i) →
      (Ideal.Quotient.mk cc).comp φ₂ = φ0 → (∀ i, φ₂ (t i) = ts i) →
      ∀ m r, φ₁ r - φ₂ r ∈ cc ^ (m + 1) := by
    intro φ₁ φ₂ h1 h1t h2 h2t m r
    have hc : ∀ φ : R →+* C, (Ideal.Quotient.mk cc).comp φ = φ0 → (∀ i, φ (t i) = ts i) →
        (Ideal.Quotient.factor (pow_succ_le_self cc m)).comp
          ((Ideal.Quotient.mk (cc ^ (m + 1))).comp φ) = φ0 ∧
        ∀ i, (Ideal.Quotient.mk (cc ^ (m + 1))).comp φ (t i) = Ideal.Quotient.mk _ (ts i) := by
      intro φ h ht'
      refine ⟨?_, fun i => by simp [ht']⟩
      rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk, h]
    have := (E m).unique (hc φ₁ h1 h1t) (hc φ₂ h2 h2t)
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun this r
  have hcomp : ∀ m n, m ≤ n → ∀ r, f m r - f n r ∈ cc ^ m := by
    intro m n hmn r
    have hfac : cc ^ (n + 1) ≤ cc ^ (m + 1) := Ideal.pow_le_pow_right (by omega)
    let ρ : R →+* C ⧸ cc ^ (m + 1) := (Ideal.Quotient.factor hfac).comp (ψ n)
    have hρ : (Ideal.Quotient.factor (pow_succ_le_self cc m)).comp ρ = φ0 ∧
        ∀ i, ρ (t i) = Ideal.Quotient.mk _ (ts i) := by
      refine ⟨?_, fun i => ?_⟩
      · rw [← (hψ n).1, ← RingHom.comp_assoc]
        congr 1
        ext x
        simp
      · show Ideal.Quotient.factor hfac (ψ n (t i)) = _
        rw [(hψ n).2 i, Ideal.Quotient.factor_mk]
    have e : ρ = ψ m := (E m).unique hρ (hψ m)
    have : Ideal.Quotient.mk (cc ^ (m + 1)) (f n r) = Ideal.Quotient.mk _ (f m r) := by
      rw [hf m r, ← e]
      show _ = Ideal.Quotient.factor hfac (ψ n r)
      rw [← hf n r, Ideal.Quotient.factor_mk]
    rw [Ideal.Quotient.eq] at this
    have h' := (Ideal.neg_mem_iff _).2 this
    rw [neg_sub] at h'
    exact Ideal.pow_le_pow_right (Nat.le_succ m) h'
  have hlim : ∀ r, ∃ L : C, ∀ n, f n r - L ∈ cc ^ n := by
    intro r
    obtain ⟨L, hL⟩ := hP.prec (f := fun n => f n r) (fun {m n} hmn => by
      rw [smodEq_smul_top_iff_sub_mem]; exact hcomp m n hmn r)
    exact ⟨L, fun n => (smodEq_smul_top_iff_sub_mem _ _ _).1 (hL n)⟩
  choose Φ hΦ using hlim
  have heq : ∀ x y : C, (∀ n, x - y ∈ cc ^ n) → x = y := fun x y h =>
    (IsHausdorff.eq_iff_smodEq (I := cc)).2 fun n => (smodEq_smul_top_iff_sub_mem _ _ _).2 (h n)
  have hmk : ∀ n (x : C), Ideal.Quotient.mk (cc ^ (n + 1)) x = 0 → x ∈ cc ^ n := fun n x h =>
    Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hΦ' : ∀ n r, Φ r - f n r ∈ cc ^ n := fun n r => by
    have := (Ideal.neg_mem_iff _).2 (hΦ r n); rwa [neg_sub] at this
  let Φh : R →+* C :=
    { toFun := Φ
      map_one' := heq _ _ fun n => by
        have h2 : f n 1 - 1 ∈ cc ^ n := hmk n _ (by rw [map_sub, hf, map_one, map_one, sub_self])
        rw [show Φ 1 - 1 = (Φ 1 - f n 1) + (f n 1 - 1) by ring]
        exact add_mem (hΦ' n 1) h2
      map_zero' := heq _ _ fun n => by
        have h2 : f n 0 - 0 ∈ cc ^ n := hmk n _ (by rw [map_sub, hf, map_zero, map_zero, sub_self])
        rw [show Φ 0 - 0 = (Φ 0 - f n 0) + (f n 0 - 0) by ring]
        exact add_mem (hΦ' n 0) h2
      map_add' := fun r s => heq _ _ fun n => by
        have h2 : f n (r + s) - (f n r + f n s) ∈ cc ^ n :=
          hmk n _ (by rw [map_sub, map_add, hf, hf, hf, map_add, sub_self])
        rw [show Φ (r + s) - (Φ r + Φ s) = (Φ (r + s) - f n (r + s)) +
          (f n (r + s) - (f n r + f n s)) - (Φ r - f n r) - (Φ s - f n s) by ring]
        exact sub_mem (sub_mem (add_mem (hΦ' n _) h2) (hΦ' n r)) (hΦ' n s)
      map_mul' := fun r s => heq _ _ fun n => by
        have h2 : f n (r * s) - f n r * f n s ∈ cc ^ n :=
          hmk n _ (by rw [map_sub, map_mul, hf, hf, hf, map_mul, sub_self])
        rw [show Φ (r * s) - Φ r * Φ s = (Φ (r * s) - f n (r * s)) +
          (f n (r * s) - f n r * f n s) - (Φ r - f n r) * f n s - Φ r * (Φ s - f n s) by ring]
        exact sub_mem (sub_mem (add_mem (hΦ' n _) h2) (Ideal.mul_mem_right _ _ (hΦ' n r)))
          (Ideal.mul_mem_left _ _ (hΦ' n s)) }
  have hlift : (Ideal.Quotient.mk cc).comp Φh = φ0 := by
    ext r
    show Ideal.Quotient.mk cc (Φ r) = φ0 r
    have h1 : Ideal.Quotient.mk cc (Φ r) = Ideal.Quotient.mk cc (f 1 r) :=
      Ideal.Quotient.eq.2 (by simpa using hΦ' 1 r)
    rw [h1, ← Ideal.Quotient.factor_mk (pow_succ_le_self cc 1), hf]
    exact RingHom.congr_fun (hψ 1).1 r
  have hlt : ∀ i, Φh (t i) = ts i := fun i => heq _ _ fun n => by
    have h2 : f n (t i) - ts i ∈ cc ^ n := hmk n _ (by rw [map_sub, hf, (hψ n).2 i, sub_self])
    show Φ (t i) - ts i ∈ cc ^ n
    rw [show Φ (t i) - ts i = (Φ (t i) - f n (t i)) + (f n (t i) - ts i) by ring]
    exact add_mem (hΦ' n _) h2
  refine ⟨Φh, ⟨hlift, hlt⟩, fun φ' h' => RingHom.ext fun r => heq _ _ fun n => ?_⟩
  exact Ideal.pow_le_pow_right (Nat.le_succ n) (uniq φ' Φh h'.1 h'.2 hlift hlt n r)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting
