import Foliation.Statement.RationalCharts
import Foliation.AllRanks.Local.Slicing.TwistedDerivations

universe u

namespace Foliation.AllRanks.Local.Slicing

open Polynomial IsLocalRing

section TSZ

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

def trivSqZeroExtFstRingHom : TrivSqZeroExt R M →+* R where
  toFun := TrivSqZeroExt.fst
  map_one' := TrivSqZeroExt.fst_one
  map_mul' := TrivSqZeroExt.fst_mul
  map_zero' := TrivSqZeroExt.fst_zero
  map_add' := TrivSqZeroExt.fst_add

theorem trivSqZeroExtFstRingHom_apply (x : TrivSqZeroExt R M) : (trivSqZeroExtFstRingHom : TrivSqZeroExt R M →+* R) x = x.fst := rfl

theorem trivSqZeroExt_isUnit_iff_fst (x : TrivSqZeroExt R M) : IsUnit x ↔ IsUnit x.fst := TrivSqZeroExt.isUnit_iff_isUnit_fst

theorem trivSqZeroExt_isLocalRing [IsLocalRing R] : IsLocalRing (TrivSqZeroExt R M) := by
  have : Nontrivial (TrivSqZeroExt R M) := ⟨⟨0, 1, fun h => by
    have := congrArg TrivSqZeroExt.fst h; simp at this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_)
  rw [trivSqZeroExt_isUnit_iff_fst, trivSqZeroExt_isUnit_iff_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst

theorem trivSqZeroExt_mul_inr_eq (x : TrivSqZeroExt R M) (s : M) : x * TrivSqZeroExt.inr s = TrivSqZeroExt.inr (x.fst • s) := by
  ext
  · simp
  · simp

theorem trivSqZeroExt_henselianLocalRing [HenselianLocalRing R] : HenselianLocalRing (TrivSqZeroExt R M) := by
  have := trivSqZeroExt_isLocalRing (R := R) (M := M)
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  have hmem : ∀ x : TrivSqZeroExt R M, x ∈ maximalIdeal (TrivSqZeroExt R M) ↔ x.fst ∈ maximalIdeal R := by
    intro x; rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, trivSqZeroExt_isUnit_iff_fst]
  have hev : ∀ (g : Polynomial (TrivSqZeroExt R M)) (x : TrivSqZeroExt R M),
      (g.eval x).fst = (g.map trivSqZeroExtFstRingHom).eval x.fst := by
    intro g x; rw [eval_map, ← trivSqZeroExtFstRingHom_apply, ← trivSqZeroExtFstRingHom_apply, eval₂_hom]
  set fb := f.map (trivSqZeroExtFstRingHom : TrivSqZeroExt R M →+* R)
  have hfb : fb.Monic := hf.map _
  have h1' : fb.eval a₀.fst ∈ maximalIdeal R := by rw [← hev]; exact (hmem _).mp h₁
  have h2' : IsUnit (fb.derivative.eval a₀.fst) := by
    rw [derivative_map, ← hev, ← trivSqZeroExt_isUnit_iff_fst]; exact h₂
  obtain ⟨r, hr, hra⟩ := HenselianLocalRing.is_henselian fb hfb a₀.fst h1' h2'
  have hdu : IsUnit (fb.derivative.eval r) := by
    obtain ⟨c, hc⟩ := sub_dvd_eval_sub r a₀.fst fb.derivative
    have e : fb.derivative.eval r = fb.derivative.eval a₀.fst + (r - a₀.fst) * c := by rw [← hc]; ring
    rw [e]
    by_contra hn
    have h3 : fb.derivative.eval a₀.fst + (r - a₀.fst) * c ∈ maximalIdeal R := (mem_maximalIdeal _).mpr hn
    have h4 : fb.derivative.eval a₀.fst ∈ maximalIdeal R := by
      have := sub_mem h3 (Ideal.mul_mem_right c _ hra); rwa [add_sub_cancel_right] at this
    exact (mem_maximalIdeal _).mp h4 h2'
  obtain ⟨u, hu⟩ := hdu
  set b₀ : TrivSqZeroExt R M := TrivSqZeroExt.inl r
  have hb₀ : (f.eval b₀).fst = 0 := by rw [hev]; exact hr
  set m₀ := (f.eval b₀).snd
  have hfb₀ : f.eval b₀ = TrivSqZeroExt.inr m₀ := TrivSqZeroExt.ext hb₀ rfl
  have hdfst : (f.derivative.eval b₀).fst = (u : R) := by rw [hev, ← derivative_map, hu]; rfl
  set s : M := -(((u⁻¹ : Rˣ) : R) • m₀)
  refine ⟨b₀ + TrivSqZeroExt.inr s, ?_, ?_⟩
  · show f.eval (b₀ + TrivSqZeroExt.inr s) = 0
    rw [eval_add_of_sq_eq_zero f b₀ _ (by rw [sq, TrivSqZeroExt.inr_mul_inr]), hfb₀, trivSqZeroExt_mul_inr_eq, hdfst]
    rw [← TrivSqZeroExt.inr_add, smul_neg, smul_smul, Units.mul_inv, one_smul, add_neg_cancel, TrivSqZeroExt.inr_zero]
  · rw [hmem, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inr, add_zero]
    exact hra

end TSZ

section Der

variable {k EH : Type u} [Field k] [Field EH] [Algebra k EH]

def derivationPreimageSubfield (Δ : Derivation k EH EH) (F : IntermediateField k EH) (M : Subalgebra k EH) (hFM : ∀ x ∈ F, x ∈ M) :
    IntermediateField k EH where
  carrier := {w | w ∈ F ∧ Δ w ∈ M}
  mul_mem' {a b} ha hb := ⟨F.mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact M.add_mem (M.mul_mem (hFM _ ha.1) hb.2) (M.mul_mem (hFM _ hb.1) ha.2)⟩
  add_mem' {a b} ha hb := ⟨F.add_mem ha.1 hb.1, by rw [_root_.map_add]; exact M.add_mem ha.2 hb.2⟩
  algebraMap_mem' c := ⟨F.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact M.zero_mem⟩
  inv_mem' w hw := by
    refine ⟨F.inv_mem hw.1, ?_⟩
    by_cases h0 : w = 0
    · rw [h0, inv_zero, _root_.map_zero]; exact M.zero_mem
    · have e : Δ w⁻¹ = -(w⁻¹ * w⁻¹ * Δ w) := by
        have h1 : Δ (w * w⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
        have e2 : Δ w⁻¹ = w⁻¹ * (w * Δ w⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
        rw [e2, show w * Δ w⁻¹ = -(w⁻¹ * Δ w) by linear_combination h1]; ring
      rw [e]
      have hi : w⁻¹ ∈ M := hFM _ (F.inv_mem hw.1)
      exact M.neg_mem (M.mul_mem (M.mul_mem hi hi) hw.2)

theorem mem_derivationPreimageSubfield {Δ : Derivation k EH EH} {F : IntermediateField k EH} {M : Subalgebra k EH}
    {hFM : ∀ x ∈ F, x ∈ M} {w : EH} : w ∈ derivationPreimageSubfield Δ F M hFM ↔ w ∈ F ∧ Δ w ∈ M := Iff.rfl

theorem derivation_mem_of_root (Δ : Derivation k EH EH) (M : Subalgebra k EH) (p : Polynomial EH)
    (hp : ∀ i, Δ (p.coeff i) ∈ M) (z : EH) (hzM : z ∈ M) (hpz : p.eval z = 0)
    (hd0 : p.derivative.eval z ≠ 0) (hd : (p.derivative.eval z)⁻¹ ∈ M) : Δ z ∈ M := by
  have h := (isTwistedDerivation_of_derivation Δ).map_eval p z
  rw [hpz, _root_.map_zero] at h
  simp only [RingHom.id_apply] at h
  have e : Δ z = -((p.derivative.eval z)⁻¹ * (p.sum fun n c => Δ c * z ^ n)) := by
    have e2 : Δ z = (p.derivative.eval z)⁻¹ * (p.derivative.eval z * Δ z) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [e2, show p.derivative.eval z * Δ z = -(p.sum fun n c => Δ c * z ^ n) by linear_combination (-1 : EH) * h]
    ring
  rw [e]
  refine M.neg_mem (M.mul_mem hd ?_)
  unfold Polynomial.sum
  exact M.sum_mem (fun n _ => M.mul_mem (hp n) (M.pow_mem hzM n))

set_option maxHeartbeats 2000000 in

theorem derivation_mem_of_isHenselizationAtOrigin (κ : IntermediateField k EH) (R : Subalgebra k EH) {V : Type*} (y : V → R)
    (hH : Statement.RationalCharts.IsHenselizationAtOrigin κ R y) (Δ : Derivation k EH EH) (hκ : ∀ c ∈ κ, Δ c ∈ R)
    (hy : ∀ v, Δ (y v) ∈ R) : ∀ z ∈ R, Δ z ∈ R := by
  obtain ⟨hk, hHL, hym, -, hUP⟩ := hH
  letI : HenselianLocalRing R := hHL
  letI : Module Rᵐᵒᵖ EH := Module.compHom EH ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)
  have : IsCentralScalar R EH := ⟨fun _ _ => rfl⟩

  let φB : κ →+* TrivSqZeroExt R EH :=
    { toFun := fun c => TrivSqZeroExt.inl ⟨c, hk c c.2⟩ + TrivSqZeroExt.inr (Δ c)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [Derivation.leibniz]; first | rfl | ring
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [add_left_comm, add_assoc] }
  let φ0 : κ →+* TrivSqZeroExt R R :=
    { toFun := fun c => TrivSqZeroExt.inl ⟨c, hk c c.2⟩ + TrivSqZeroExt.inr ⟨Δ c, hκ c c.2⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [Derivation.leibniz]; first | rfl | ring
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [add_left_comm, add_assoc] }
  letI aB : Algebra κ (TrivSqZeroExt R EH) := φB.toAlgebra
  letI aB0 : Algebra κ (TrivSqZeroExt R R) := φ0.toAlgebra
  have hB : HenselianLocalRing (TrivSqZeroExt R EH) := trivSqZeroExt_henselianLocalRing
  have hB0 : HenselianLocalRing (TrivSqZeroExt R R) := trivSqZeroExt_henselianLocalRing
  have hmem0 : ∀ (x : TrivSqZeroExt R R), x.fst ∈ maximalIdeal R → x ∈ maximalIdeal (TrivSqZeroExt R R) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff, trivSqZeroExt_isUnit_iff_fst]; exact (mem_maximalIdeal _).mp hx
  have hmem1 : ∀ (x : TrivSqZeroExt R EH), x.fst ∈ maximalIdeal R → x ∈ maximalIdeal (TrivSqZeroExt R EH) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff, trivSqZeroExt_isUnit_iff_fst]; exact (mem_maximalIdeal _).mp hx

  let ψ1 : R →+* TrivSqZeroExt R EH :=
    { toFun := fun z => TrivSqZeroExt.inl z + TrivSqZeroExt.inr (Δ z)
      map_one' := by ext <;> simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [Derivation.leibniz]; first | rfl | ring
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp [add_left_comm, add_assoc] }
  obtain ⟨ψ0, ⟨h0κ, h0y⟩, -⟩ := hUP (TrivSqZeroExt R R)
    (fun v => TrivSqZeroExt.inl (y v) + TrivSqZeroExt.inr ⟨Δ (y v), hy v⟩)
    (fun v => hmem0 _ (by simpa using hym v))
  let L : R →ₗ[R] EH := Algebra.linearMap R EH
  let ψ' : R →+* TrivSqZeroExt R EH := (TrivSqZeroExt.map L).toRingHom.comp ψ0
  obtain ⟨ψ, -, huniq⟩ := hUP (TrivSqZeroExt R EH)
    (fun v => TrivSqZeroExt.inl (y v) + TrivSqZeroExt.inr (Δ (y v)))
    (fun v => hmem1 _ (by simpa using hym v))
  have e1 : ψ1 = ψ := huniq ψ1 ⟨fun c h => rfl, fun v => rfl⟩
  have e2 : ψ' = ψ := huniq ψ' ⟨fun c h => by
      show TrivSqZeroExt.map L (ψ0 ⟨c, h⟩) = φB c
      rw [h0κ c h]
      show TrivSqZeroExt.map L (φ0 c) = φB c
      ext
      · simp [L, φ0, φB]
      · simp [L, φ0, φB]
        rw [Algebra.smul_def, mul_one]; rfl,
    fun v => by
      show TrivSqZeroExt.map L (ψ0 (y v)) = _
      rw [h0y v]
      ext
      · simp [L]
      · simp [L]
        rw [Algebra.smul_def, mul_one]; rfl⟩
  intro z hz
  have h1 : (ψ1 ⟨z, hz⟩).snd = Δ z := by simp [ψ1]
  have h2 : (ψ' ⟨z, hz⟩).snd = ((ψ0 ⟨z, hz⟩).snd : EH) := by
    simp [ψ', L]
  rw [← h1, e1, ← e2, h2]
  exact ((ψ0 ⟨z, hz⟩).snd).2

end Der

end Foliation.AllRanks.Local.Slicing
