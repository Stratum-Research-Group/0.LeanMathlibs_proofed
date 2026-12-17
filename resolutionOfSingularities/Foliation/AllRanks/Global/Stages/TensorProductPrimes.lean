import Mathlib

set_option linter.style.haveILetI false

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open TensorProduct

theorem tmul_one_algebraMap {B N C : Type*} [CommRing B] [CommRing N] [CommRing C] [Algebra B N] [Algebra B C]
    (b : B) : (algebraMap B N b) ⊗ₜ[B] (1 : C) = (1 : N) ⊗ₜ[B] (algebraMap B C b) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem exists_prime_tensorProduct {B N C : Type*} [CommRing B] [CommRing N] [CommRing C] [Algebra B N] [Algebra B C]
    (P : Ideal N) (Q : Ideal C) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap B N) = Q.comap (algebraMap B C)) :
    ∃ 𝔭 : Ideal (N ⊗[B] C), 𝔭.IsPrime ∧ (∀ n : N, n ⊗ₜ[B] (1 : C) ∈ 𝔭 ↔ n ∈ P) ∧
      (∀ c : C, (1 : N) ⊗ₜ[B] c ∈ 𝔭 ↔ c ∈ Q) := by
  classical
  set p := P.comap (algebraMap B N) with hp
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  let fP : p.ResidueField →+* P.ResidueField := Ideal.ResidueField.map p P (algebraMap B N) rfl
  let fQ : p.ResidueField →+* Q.ResidueField := Ideal.ResidueField.map p Q (algebraMap B C) h
  letI : Algebra p.ResidueField P.ResidueField := fP.toAlgebra
  letI : Algebra p.ResidueField Q.ResidueField := fQ.toAlgebra
  haveI : Nontrivial (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _ fQ.injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (P.ResidueField ⊗[p.ResidueField] Q.ResidueField)
  letI : Field ((P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m) := Ideal.Quotient.field m
  let iP : P.ResidueField →+* (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m :=
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let iQ : Q.ResidueField →+* (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m :=
    (Ideal.Quotient.mk m).comp (Algebra.TensorProduct.includeRight.toRingHom)
  let gN : N →+* (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m := iP.comp (algebraMap N P.ResidueField)
  let gC : C →+* (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m := iQ.comp (algebraMap C Q.ResidueField)
  have hcomp : ∀ b : B, gN (algebraMap B N b) = gC (algebraMap B C b) := by
    intro b
    have e1 : algebraMap N P.ResidueField (algebraMap B N b) = fP (algebraMap B p.ResidueField b) :=
      (Ideal.ResidueField.map_algebraMap p P (algebraMap B N) rfl b).symm
    have e2 : algebraMap C Q.ResidueField (algebraMap B C b) = fQ (algebraMap B p.ResidueField b) :=
      (Ideal.ResidueField.map_algebraMap p Q (algebraMap B C) h b).symm
    simp only [gN, gC, iP, iQ, RingHom.comp_apply, e1, e2]
    congr 1
    show (algebraMap p.ResidueField P.ResidueField (algebraMap B p.ResidueField b)) ⊗ₜ[p.ResidueField]
        (1 : Q.ResidueField) = (1 : P.ResidueField) ⊗ₜ[p.ResidueField]
        (algebraMap p.ResidueField Q.ResidueField (algebraMap B p.ResidueField b))
    exact tmul_one_algebraMap _
  letI : Algebra B ((P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m) := (gN.comp (algebraMap B N)).toAlgebra
  let fN : N →ₐ[B] (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m :=
    { gN with commutes' := fun b => rfl }
  let fC : C →ₐ[B] (P.ResidueField ⊗[p.ResidueField] Q.ResidueField) ⧸ m :=
    { gC with commutes' := fun b => (hcomp b).symm }
  let Φ := Algebra.TensorProduct.productMap fN fC
  refine ⟨RingHom.ker Φ.toRingHom, RingHom.ker_isPrime _, fun n => ?_, fun c => ?_⟩
  · rw [RingHom.mem_ker]
    show Φ (n ⊗ₜ 1) = 0 ↔ n ∈ P
    rw [Algebra.TensorProduct.productMap_left_apply]
    show iP (algebraMap N P.ResidueField n) = 0 ↔ n ∈ P
    rw [map_eq_zero_iff iP iP.injective, Ideal.algebraMap_residueField_eq_zero]
  · rw [RingHom.mem_ker]
    show Φ (1 ⊗ₜ c) = 0 ↔ c ∈ Q
    rw [Algebra.TensorProduct.productMap_right_apply]
    show iQ (algebraMap C Q.ResidueField c) = 0 ↔ c ∈ Q
    rw [map_eq_zero_iff iQ iQ.injective, Ideal.algebraMap_residueField_eq_zero]

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open TensorProduct

theorem exists_twist_of_comap_eq {B N C M : Type*} [CommRing B] [CommRing N] [CommRing C] [Field M] [IsAlgClosed M]
    [IsDomain N] [IsDomain C] [Algebra B N] [Algebra B C] [Algebra N M]
    [Module.Flat B C] [Algebra.IsAlgebraic B C]
    (hBN : Function.Injective (algebraMap B N)) (hNM : Function.Injective (algebraMap N M))
    (P : Ideal N) (Q : Ideal C) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap B N) = Q.comap (algebraMap B C)) :
    ∃ Φ : N ⊗[B] C →+* M, (∀ n : N, Φ (n ⊗ₜ 1) = algebraMap N M n) ∧
      Function.Injective (fun c : C => Φ ((1 : N) ⊗ₜ[B] c)) ∧
      ∃ 𝔭 : Ideal (N ⊗[B] C), 𝔭.IsPrime ∧ RingHom.ker Φ ≤ 𝔭 ∧
        (∀ n : N, n ⊗ₜ[B] (1 : C) ∈ 𝔭 ↔ n ∈ P) ∧ (∀ c : C, (1 : N) ⊗ₜ[B] c ∈ 𝔭 ↔ c ∈ Q) := by
  classical
  obtain ⟨𝔭, h𝔭, hL, hR⟩ := exists_prime_tensorProduct P Q h
  have halgN : ∀ n : N, algebraMap N (N ⊗[B] C) n = n ⊗ₜ 1 := fun n => rfl
  haveI : 𝔭.LiesOver P := ⟨by ext n; rw [Ideal.under_def, Ideal.mem_comap, halgN, hL]⟩
  haveI : (⊥ : Ideal N).IsPrime := Ideal.isPrime_bot
  obtain ⟨𝔭₁, h1le, h1p, h1lo⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal N)) (q := P) 𝔭 bot_le
  have h1N : ∀ n : N, n ⊗ₜ[B] (1 : C) ∈ 𝔭₁ ↔ n = 0 := by
    intro n
    rw [← halgN, ← Ideal.mem_of_liesOver 𝔭₁ (⊥ : Ideal N) n, Ideal.mem_bot]

  haveI : FaithfulSMul B N := (faithfulSMul_iff_algebraMap_injective B N).mpr hBN
  have hND : Function.Injective (algebraMap N ((N ⊗[B] C) ⧸ 𝔭₁)) := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have e : algebraMap N ((N ⊗[B] C) ⧸ 𝔭₁) n = Ideal.Quotient.mk 𝔭₁ (n ⊗ₜ 1) := rfl
    rw [e, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact (h1N n).1 hn
  haveI : Module.IsTorsionFree N ((N ⊗[B] C) ⧸ 𝔭₁) := Module.isTorsionFree_iff_algebraMap_injective.mpr hND
  haveI : Module.IsTorsionFree N M := Module.isTorsionFree_iff_algebraMap_injective.mpr hNM
  haveI : Algebra.IsAlgebraic N (N ⊗[B] C) := inferInstance
  haveI halgD : Algebra.IsAlgebraic N ((N ⊗[B] C) ⧸ 𝔭₁) := ⟨fun x => by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p, hp, hpt⟩ := Algebra.IsAlgebraic.isAlgebraic (R := N) t
    exact ⟨p, hp, by rw [← Ideal.Quotient.mkₐ_eq_mk N, Polynomial.aeval_algHom_apply, hpt, map_zero]⟩⟩
  let φ : ((N ⊗[B] C) ⧸ 𝔭₁) →ₐ[N] M := IsAlgClosed.lift
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    apply Ideal.comap_ne_bot_of_algebraic_mem hx0 (I := RingHom.ker φ) (RingHom.mem_ker.2 hx)
      (halgD.isAlgebraic x)
    rw [eq_bot_iff]
    intro n hn
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes] at hn
    rw [Ideal.mem_bot]
    exact hNM (by rw [hn, map_zero])
  let Φ : N ⊗[B] C →+* M := φ.toRingHom.comp (Ideal.Quotient.mk 𝔭₁)
  have hΦker : ∀ t, Φ t = 0 ↔ t ∈ 𝔭₁ := by
    intro t
    show φ (Ideal.Quotient.mk 𝔭₁ t) = 0 ↔ _
    rw [map_eq_zero_iff φ hφ, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨Φ, fun n => ?_, ?_, 𝔭, h𝔭, fun t ht => h1le ((hΦker t).1 (RingHom.mem_ker.1 ht)), hL, hR⟩
  · have e : Ideal.Quotient.mk 𝔭₁ (n ⊗ₜ[B] (1 : C)) = algebraMap N ((N ⊗[B] C) ⧸ 𝔭₁) n := rfl
    show φ (Ideal.Quotient.mk 𝔭₁ (n ⊗ₜ 1)) = _
    rw [e, AlgHom.commutes]
  ·
    let ψ : C →+* M := Φ.comp (Algebra.TensorProduct.includeRight : C →ₐ[B] N ⊗[B] C).toRingHom
    have hψ : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hc1 : (1 : N) ⊗ₜ[B] c ∈ 𝔭₁ := (hΦker _).1 hc
      by_contra hc0
      let q₁ := 𝔭₁.comap (Algebra.TensorProduct.includeRight : C →ₐ[B] N ⊗[B] C).toRingHom
      apply Ideal.comap_ne_bot_of_algebraic_mem hc0 (I := q₁) (show c ∈ q₁ from hc1)
        (Algebra.IsAlgebraic.isAlgebraic (R := B) c)
      rw [eq_bot_iff]
      intro b hb
      rw [Ideal.mem_comap] at hb
      have hb' : (1 : N) ⊗ₜ[B] (algebraMap B C b) ∈ 𝔭₁ := hb
      rw [← tmul_one_algebraMap, h1N] at hb'
      rw [Ideal.mem_bot]
      exact hBN (by rw [hb', map_zero])
    exact hψ

end Foliation.AllRanks.Global.Stages
