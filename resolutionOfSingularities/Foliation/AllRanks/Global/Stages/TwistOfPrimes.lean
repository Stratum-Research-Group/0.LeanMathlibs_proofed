import Foliation.AllRanks.Global.Stages.TwistedChartLemmas
import Foliation.AllRanks.Global.Stages.TensorProductPrimes
import Foliation.AllRanks.Global.FieldCriterion.AutomorphismsExtendingEmbeddings

set_option linter.style.haveILetI false

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Stages TensorProduct

universe u

theorem isAlgebraic_of_forall_mem_fracE {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (hKE : Algebra.IsAlgebraic K E) (B : Subalgebra k E) (hK : ∀ a : K, (a : E) ∈ fracE B) (z : E) :
    IsAlgebraic B z := by
  set FR := IntermediateField.adjoin k (B : Set E) with hFR
  have hKFR : ∀ a : K, (a : E) ∈ FR := fun a => FieldCriterion.mem_adjoin_of_mem_fracE (hK a)
  have halgFR : Algebra.IsAlgebraic FR E :=
    FieldCriterion.algebra_isAlgebraic_of_compatible_map K hKE FR
      { toFun := fun a => ⟨a, hKFR a⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl } (fun a => rfl)
  letI iRFR := Curves.LocalToGlobal.algebraToFractionField B
  haveI hfrR := Curves.LocalToGlobal.isFractionRing_adjoin B
  haveI : IsScalarTower B FR E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (IsFractionRing.isAlgebraic_iff B FR E).2 (halgFR.isAlgebraic z)

theorem coe_mem_idealSet_iff'' {k E : Type u} [Field k] [Field E] [Algebra k E] {S : Subalgebra k E} (I : Ideal S) (x : S) :
    (x : E) ∈ idealSet I ↔ x ∈ I := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

set_option maxHeartbeats 400000 in
theorem tensorPrimeLiesOnTwistComponent : TensorPrimeLiesOnTwistComponent.{u} := by
  intro k E _ _ _ hE K hKE B N C hK hBN hBC P Q hP hQ hPQ
  classical
  obtain ⟨hBC', hEt⟩ := hBC
  letI iBN : Algebra B N := (Subalgebra.inclusion hBN).toRingHom.toAlgebra
  letI iBC : Algebra B C := (Subalgebra.inclusion hBC').toRingHom.toAlgebra
  haveI : Algebra.Etale B C := hEt
  haveI : Module.Flat B C := inferInstance
  haveI : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsAlgClosed E := hE
  have halgB := isAlgebraic_of_forall_mem_fracE K hKE B hK
  haveI : Algebra.IsAlgebraic B C := ⟨fun c =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom B C E) Subtype.val_injective).1 (halgB c)⟩
  haveI := hP
  haveI := hQ
  have hPQ' : P.comap (algebraMap B N) = Q.comap (algebraMap B C) := by
    ext b
    rw [Ideal.mem_comap, Ideal.mem_comap, ← coe_mem_idealSet_iff'' P, ← coe_mem_idealSet_iff'' Q]
    have e := Set.ext_iff.1 hPQ (b : E)
    exact ⟨fun h => (e.1 ⟨h, b.2⟩).1, fun h => (e.2 ⟨h, b.2⟩).1⟩
  obtain ⟨Φ, hΦN, -, 𝔭, h𝔭, hker, hL, hR⟩ :=
    exists_twist_of_comap_eq (B := B) (N := N) (C := C) (M := E) (Subalgebra.inclusion_injective hBN) Subtype.val_injective
      P Q hPQ'
  let j : C →+* E := Φ.comp (Algebra.TensorProduct.includeRight : C →ₐ[B] N ⊗[B] C).toRingHom
  have hj : ∀ r : E, ∀ hr : r ∈ B, j ⟨r, hBC' hr⟩ = r := by
    intro r hr
    show Φ ((1 : N) ⊗ₜ[B] (algebraMap B C ⟨r, hr⟩)) = r
    rw [← tmul_one_algebraMap, hΦN]
    rfl
  obtain ⟨ρ, -, hρ⟩ := FieldCriterion.exists_algEquiv_extending_ringHom K hE hKE B C hBC' hK j hj
  have hΦ1 : ∀ c : C, Φ ((1 : N) ⊗ₜ[B] c) = ρ c := fun c => (hρ c).symm
  have hΦmul : ∀ (n : N) (c : C), Φ (n ⊗ₜ[B] c) = (n : E) * ρ c := by
    intro n c
    have e : n ⊗ₜ[B] c = (n ⊗ₜ[B] (1 : C)) * ((1 : N) ⊗ₜ[B] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, _root_.map_mul, hΦN, hΦ1]
    rfl
  set R : Subalgebra k E := Algebra.adjoin k ((N : Set E) ∪ autImage K ρ C) with hRdef
  have hNR : ∀ x ∈ N, x ∈ R := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hCR : ∀ c : C, ρ c ∈ R := fun c => Algebra.subset_adjoin (Or.inr ⟨c, c.2, rfl⟩)
  have hrange : ∀ t, Φ t ∈ R := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact R.zero_mem
    | tmul n c => rw [hΦmul]; exact R.mul_mem (hNR _ n.2) (hCR c)
    | add x y hx hy => rw [RingHom.map_add]; exact R.add_mem hx hy
  let θ : N ⊗[B] C →+* R := Φ.codRestrict R hrange
  have hsurj : Function.Surjective θ := by
    rintro ⟨y, hy⟩
    let S' : Subalgebra k E :=
      { Φ.rangeS with
        algebraMap_mem' := fun r => RingHom.mem_rangeS.2 ⟨(algebraMap k N r) ⊗ₜ[B] (1 : C), by rw [hΦN]; rfl⟩ }
    have hle : R ≤ S' := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        exact RingHom.mem_rangeS.2 ⟨(⟨x, hx⟩ : N) ⊗ₜ[B] (1 : C), by rw [hΦN]; rfl⟩
      · rintro x ⟨c, hc, rfl⟩
        exact RingHom.mem_rangeS.2 ⟨(1 : N) ⊗ₜ[B] (⟨c, hc⟩ : C), hΦ1 ⟨c, hc⟩⟩
    obtain ⟨t, ht⟩ := RingHom.mem_rangeS.1 (show y ∈ Φ.rangeS from hle hy)
    exact ⟨t, Subtype.ext ht⟩
  have hkerθ : RingHom.ker θ ≤ 𝔭 := by
    intro t ht
    apply hker
    rw [RingHom.mem_ker] at ht ⊢
    exact congrArg Subtype.val ht
  haveI hprime : (Ideal.map θ 𝔭).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkerθ
  have hcm : Ideal.comap θ (Ideal.map θ 𝔭) = 𝔭 := by
    rw [Ideal.comap_map_of_surjective _ hsurj, sup_eq_left, ← RingHom.ker_eq_comap_bot]
    exact hkerθ
  have hRle : R ≤ normE R := fun x hx =>
    ⟨isIntegral_algebraMap (x := (⟨x, hx⟩ : R)), IntermediateField.subset_adjoin k (R : Set E) hx⟩
  letI iRn : Algebra R (normE R) := (Subalgebra.inclusion hRle).toRingHom.toAlgebra
  haveI : IsScalarTower R (normE R) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral R (normE R) := ⟨fun y =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R (normE R) E) Subtype.val_injective).1 y.2.1⟩
  obtain ⟨PP, -, hPPp, hPPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.map θ 𝔭) (⊥ : Ideal (normE R)) (by
    intro x hx
    rw [Ideal.mem_comap] at hx
    have hx' : algebraMap R (normE R) x = 0 := Ideal.mem_bot.1 hx
    have hx0 : x = 0 := Subalgebra.inclusion_injective hRle (by rw [map_zero]; exact hx')
    rw [hx0]
    exact Ideal.zero_mem _)
  have key : ∀ t, Φ t ∈ idealSet PP ↔ t ∈ 𝔭 := by
    intro t
    rw [← hcm, Ideal.mem_comap, ← hPPc, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, hyz⟩
      have e : algebraMap R (normE R) (θ t) = y := Subtype.ext hyz.symm
      rw [e]
      exact hy
    · intro h
      exact ⟨_, h, rfl⟩
  have kN : ∀ n : N, (n : E) ∈ idealSet PP ↔ n ∈ P := fun n => by
    have e : Φ (n ⊗ₜ[B] (1 : C)) = (n : E) := hΦN n
    rw [← hL n, ← key, e]
  have kC : ∀ c : C, ρ c ∈ idealSet PP ↔ c ∈ Q := fun c => by
    rw [← hR c, ← key, hΦ1]
  refine ⟨ρ, fun b hb => (hρ ⟨b, hBC' hb⟩).trans (hj b hb), PP, hPPp, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxN⟩
      exact (coe_mem_idealSet_iff'' P ⟨x, hxN⟩).2 ((kN ⟨x, hxN⟩).1 hx)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(kN y).2 hy, y.2⟩
  · ext x
    constructor
    · rintro ⟨hx, c, hc, rfl⟩
      exact ⟨c, (coe_mem_idealSet_iff'' Q ⟨c, hc⟩).2 ((kC ⟨c, hc⟩).1 hx), rfl⟩
    · rintro ⟨c, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(kC q).2 hq, ⟨q, q.2, rfl⟩⟩

end Foliation.AllRanks.Global.Stages
