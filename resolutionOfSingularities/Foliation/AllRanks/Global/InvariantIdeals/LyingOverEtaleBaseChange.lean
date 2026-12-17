import Mathlib
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras

noncomputable section

universe u

namespace Foliation.AllRanks.Global.InvariantIdeals

open TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_prime_liesOver_etale_baseChange (B N Cg D : Subalgebra k E) (hBN : B ≤ N) (hBCg : B ≤ Cg)
    (hEt : Stages.EtaleBaseChange.IsEtaleInclusion hBCg) (hND : N ≤ D) (hCgD : Cg ≤ D)
    (hDI : ∀ T : Subalgebra k E, N ≤ T → Cg ≤ T → ∀ x ∈ D, IsIntegral T x)
    (s : E) (hsB : s ∈ B) (hs0 : s ≠ 0) (hden : ∀ x ∈ N, ∃ n : ℕ, s ^ n * x ∈ B)
    (P' : Ideal N) (hP' : P'.IsPrime) (q : Ideal Cg) (hq : q.IsPrime)
    (hpq : ∀ b (hb : b ∈ B), (⟨b, hBN hb⟩ : N) ∈ P' ↔ (⟨b, hBCg hb⟩ : Cg) ∈ q) :
    ∃ Q : Ideal D, Q.IsPrime ∧ ∀ x (hx : x ∈ N), (⟨x, hND hx⟩ : D) ∈ Q ↔ (⟨x, hx⟩ : N) ∈ P' := by
  letI iBCg : Algebra B Cg := (Subalgebra.inclusion hBCg).toRingHom.toAlgebra
  haveI : Algebra.Etale B Cg := hEt
  letI iBN : Algebra B N := (Subalgebra.inclusion hBN).toRingHom.toAlgebra
  haveI : IsScalarTower B N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower B Cg E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hP'
  haveI := hq
  let ψ : N ⊗[B] Cg →ₐ[B] E := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom B N E)
    (IsScalarTower.toAlgHom B Cg E) (fun _ _ => Commute.all _ _)
  have hψ : ∀ (b : N) (c : Cg), ψ (b ⊗ₜ c) = (b : E) * (c : E) := fun b c =>
    Algebra.TensorProduct.lift_tmul _ _ _ b c

  let sB : B := ⟨s, hsB⟩
  have hsm : ∀ (n : ℕ) (x : N), ((sB ^ n • x : N) : E) = s ^ n * (x : E) := by
    intro n x
    rw [_root_.Algebra.smul_def, Subalgebra.coe_mul]
    show ((sB ^ n : B) : E) * (x : E) = s ^ n * (x : E)
    rw [SubmonoidClass.coe_pow]
  have hclear : ∀ t : N ⊗[B] Cg, ∃ (n : ℕ) (c : Cg), sB ^ n • t = (1 : N) ⊗ₜ c := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul x y =>
      obtain ⟨n, hn⟩ := hden x.1 x.2
      let b : B := ⟨s ^ n * x, hn⟩
      refine ⟨n, b • y, ?_⟩
      have e : sB ^ n • x = b • (1 : N) := by
        apply Subtype.ext
        rw [hsm, _root_.Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_one, mul_one]
        rfl
      rw [TensorProduct.smul_tmul', e, TensorProduct.smul_tmul]
    | add t1 t2 h1 h2 =>
      obtain ⟨n1, c1, h1⟩ := h1
      obtain ⟨n2, c2, h2⟩ := h2
      refine ⟨n1 + n2, sB ^ n2 • c1 + sB ^ n1 • c2, ?_⟩
      have e : sB ^ (n1 + n2) • (t1 + t2) = sB ^ n2 • (sB ^ n1 • t1) + sB ^ n1 • (sB ^ n2 • t2) := by
        rw [_root_.smul_add, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add, add_comm n2 n1]
      rw [e, h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have hinjS : ∀ n : ℕ, Function.Injective (fun t : N ⊗[B] Cg => sB ^ n • t) := by
    intro n
    let f : N →ₗ[B] N := (sB ^ n) • (LinearMap.id : N →ₗ[B] N)
    have hf : Function.Injective f := by
      intro x y hxy
      have h1 : ((sB ^ n • x : N) : E) = ((sB ^ n • y : N) : E) := congrArg Subtype.val hxy
      rw [hsm, hsm] at h1
      exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero n hs0) h1)
    have hrt := Module.Flat.rTensor_preserves_injective_linearMap (M := Cg) f hf
    have heq : ∀ t : N ⊗[B] Cg, LinearMap.rTensor Cg f t = sB ^ n • t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
        rfl
      | add a b ha hb => rw [map_add, ha, hb, _root_.smul_add]
    intro a b hab
    apply hrt
    rw [heq, heq]
    exact hab
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨n, c, hc⟩ := hclear t
    have h1 : ψ (sB ^ n • t) = 0 := by rw [map_smul, ht, _root_.smul_zero]
    rw [hc, hψ] at h1
    have hc0 : c = 0 := by
      apply Subtype.ext
      simpa using h1
    apply hinjS n
    show sB ^ n • t = sB ^ n • (0 : N ⊗[B] Cg)
    rw [hc, hc0, TensorProduct.tmul_zero, _root_.smul_zero]

  let p : Ideal B := q.comap (algebraMap B Cg)
  have hp1 : p = P'.comap (algebraMap B N) := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap]
    exact (hpq b.1 b.2).symm
  let f1 : p.ResidueField →+* P'.ResidueField := Ideal.ResidueField.map p P' (algebraMap B N) hp1
  let f2 : p.ResidueField →+* q.ResidueField := Ideal.ResidueField.map p q (algebraMap B Cg) rfl
  letI : Algebra p.ResidueField P'.ResidueField := f1.toAlgebra
  letI : Algebra p.ResidueField q.ResidueField := f2.toAlgebra
  haveI : Nontrivial (P'.ResidueField ⊗[p.ResidueField] q.ResidueField) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain p.ResidueField P'.ResidueField
      q.ResidueField f1.injective f2.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (P'.ResidueField ⊗[p.ResidueField] q.ResidueField)
  let α0 : N →+* P'.ResidueField ⊗[p.ResidueField] q.ResidueField :=
    Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap N P'.ResidueField)
  let β0 : Cg →+* P'.ResidueField ⊗[p.ResidueField] q.ResidueField :=
    (Algebra.TensorProduct.includeRight :
      q.ResidueField →ₐ[p.ResidueField] P'.ResidueField ⊗[p.ResidueField] q.ResidueField).toRingHom.comp
      (algebraMap Cg q.ResidueField)
  have hcomp : ∀ b : B, α0 (algebraMap B N b) = β0 (algebraMap B Cg b) := by
    intro b
    have e1 : algebraMap N P'.ResidueField (algebraMap B N b) = f1 (algebraMap B p.ResidueField b) :=
      (Ideal.ResidueField.map_algebraMap p P' (algebraMap B N) hp1 b).symm
    have e2 : algebraMap Cg q.ResidueField (algebraMap B Cg b) = f2 (algebraMap B p.ResidueField b) :=
      (Ideal.ResidueField.map_algebraMap p q (algebraMap B Cg) rfl b).symm
    have h1 : f1 (algebraMap B p.ResidueField b) = (algebraMap B p.ResidueField b) • (1 : P'.ResidueField) :=
      Algebra.algebraMap_eq_smul_one _
    have h2 : f2 (algebraMap B p.ResidueField b) = (algebraMap B p.ResidueField b) • (1 : q.ResidueField) :=
      Algebra.algebraMap_eq_smul_one _
    show Algebra.TensorProduct.includeLeftRingHom (algebraMap N P'.ResidueField (algebraMap B N b)) =
      Algebra.TensorProduct.includeRight (algebraMap Cg q.ResidueField (algebraMap B Cg b))
    rw [e1, e2, Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply, h1, h2,
      TensorProduct.smul_tmul]
  have hnat : ∀ b : B, algebraMap B (P'.ResidueField ⊗[p.ResidueField] q.ResidueField) b = α0 (algebraMap B N b) := by
    intro b
    rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply B N P'.ResidueField b]
    rfl
  let αA : N →ₐ[B] P'.ResidueField ⊗[p.ResidueField] q.ResidueField :=
    { α0 with commutes' := fun b => (hnat b).symm }
  let βA : Cg →ₐ[B] P'.ResidueField ⊗[p.ResidueField] q.ResidueField :=
    { β0 with commutes' := fun b => ((hnat b).trans (hcomp b)).symm }
  let φ : N ⊗[B] Cg →ₐ[B] P'.ResidueField ⊗[p.ResidueField] q.ResidueField :=
    Algebra.TensorProduct.lift αA βA (fun _ _ => Commute.all _ _)
  have hφ : ∀ x : N, φ (x ⊗ₜ (1 : Cg)) = α0 x := by
    intro x
    show Algebra.TensorProduct.lift αA βA (fun _ _ => Commute.all _ _) (x ⊗ₜ (1 : Cg)) = α0 x
    rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]
    rfl
  let QT : Ideal (N ⊗[B] Cg) := m.comap φ.toRingHom
  haveI hQTp : QT.IsPrime := Ideal.comap_isPrime _ _
  have hQT : ∀ x : N, x ⊗ₜ (1 : Cg) ∈ QT ↔ x ∈ P' := by
    intro x
    rw [Ideal.mem_comap]
    show φ (x ⊗ₜ (1 : Cg)) ∈ m ↔ _
    rw [hφ]
    have hmem : x ∈ P' ↔ algebraMap N P'.ResidueField x = 0 := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    rw [hmem]
    constructor
    · intro h
      by_contra hz
      have hu : IsUnit (α0 x) := (IsUnit.mk0 _ hz).map Algebra.TensorProduct.includeLeftRingHom
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
    · intro h
      show Algebra.TensorProduct.includeLeftRingHom (algebraMap N P'.ResidueField x) ∈ m
      rw [h, map_zero]
      exact m.zero_mem

  have hψD : ∀ t : N ⊗[B] Cg, ψ t ∈ D := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa using D.zero_mem
    | tmul b c => rw [hψ]; exact D.mul_mem (hND b.2) (hCgD c.2)
    | add x y hx hy => rw [map_add]; exact D.add_mem hx hy
  have hImN : ∀ b ∈ N, b ∈ Set.range ψ := fun b hb => ⟨(⟨b, hb⟩ : N) ⊗ₜ (1 : Cg), by rw [hψ]; simp⟩
  have hImCg : ∀ c ∈ Cg, c ∈ Set.range ψ := fun c hc => ⟨(1 : N) ⊗ₜ (⟨c, hc⟩ : Cg), by rw [hψ]; simp⟩
  let ImK : Subalgebra k E :=
    { carrier := Set.range ψ
      mul_mem' := fun {a b} ha hb => ψ.range.mul_mem ha hb
      add_mem' := fun {a b} ha hb => ψ.range.add_mem ha hb
      algebraMap_mem' := fun c => hImN _ (N.algebraMap_mem c) }
  let ψD : N ⊗[B] Cg →+* D := ψ.toRingHom.codRestrict D hψD
  letI : Algebra (N ⊗[B] Cg) D := ψD.toAlgebra
  letI : Algebra (N ⊗[B] Cg) E := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower (N ⊗[B] Cg) D E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral (N ⊗[B] Cg) D := by
    constructor
    intro d
    have h1 : IsIntegral (N ⊗[B] Cg) (d : E) :=
      Stages.EtaleBaseChange.isIntegral_trans_of_subalgebra (R := N ⊗[B] Cg) ImK (fun t ht => by
        obtain ⟨u, rfl⟩ := ht; exact isIntegral_algebraMap (x := u))
        (hDI ImK (fun b hb => hImN b hb) (fun c hc => hImCg c hc) d d.2)
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (N ⊗[B] Cg) D E) Subtype.val_injective).1 h1
  have hker : Ideal.comap (algebraMap (N ⊗[B] Cg) D) ⊥ ≤ QT := by
    intro t ht
    rw [Ideal.mem_comap, Ideal.mem_bot] at ht
    have h0 : ψ t = 0 := congrArg Subtype.val ht
    rw [hψinj (h0.trans (map_zero ψ).symm)]
    exact QT.zero_mem
  obtain ⟨Q, -, hQp, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral QT ⊥ hker
  refine ⟨Q, hQp, fun x hx => ?_⟩
  have e : (⟨x, hND hx⟩ : D) = algebraMap (N ⊗[B] Cg) D ((⟨x, hx⟩ : N) ⊗ₜ (1 : Cg)) := by
    apply Subtype.ext
    show x = ψ ((⟨x, hx⟩ : N) ⊗ₜ (1 : Cg))
    rw [hψ]
    simp
  rw [e, ← Ideal.mem_comap]
  change ((⟨x, hx⟩ : N) ⊗ₜ (1 : Cg)) ∈ Q.under (N ⊗[B] Cg) ↔ _
  rw [hQc, hQT]

end Foliation.AllRanks.Global.InvariantIdeals
