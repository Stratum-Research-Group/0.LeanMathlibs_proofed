import Foliation.Curves.GlobalStep.ValuationChartDataAndLocalProps

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section L1
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem logDeriv_mem_integralClosure_of_isUnitIn_off_preimageNonGoodLocus (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) (ch : KummerChart D X W V L) {x : K}
    (hx0 : x ≠ 0) (hxA : x ∈ ch.A) (hxU : ∀ R' ∈ spec ch.A, R' ∉ preimageNonGoodLocus D X W → IsUnitIn R' x) :
    ch.δ (algebraMap K L x) / algebraMap K L x ∈ ch.A' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hL := rootScaledDerivationPreservesKummerNormalisation k K D X W V hX.1 hX.2.2.1 hW hV ch.A ch.isChart ch.spec_subset ch.l ch.isGeneratorAt ch.m ch.G ch.m_pos ch.isDeltaLocalEquation
    ch.r ch.T ch.T_ne_zero ch.T_isUnit_off_nonGoodLocus L ch.g ch.t ch.g_pow ch.t_pow ch.adjoin_eq_top ch.δ ch.δ_eq ch.A' ch.A'_eq
  have hint : ∀ a : ch.A, algebraMap ch.A L a ∈ ch.A' := by
    intro a; rw [← SetLike.mem_coe, ch.A'_eq]; exact isIntegral_algebraMap
  have hintK : ∀ a ∈ ch.A, algebraMap K L a ∈ ch.A' := fun a ha => hint ⟨a, ha⟩
  let φ : ch.A →+* ch.A' := (algebraMap ch.A L).codRestrict ch.A' hint
  have hφ : ∀ a : ch.A, ((φ a : ch.A') : L) = algebraMap K L a := fun a => rfl
  refine hL.2 (algebraMap K L x) ((map_ne_zero _).2 hx0) ?_
  intro P hP _ hZ
  haveI := hP
  let q : Ideal ch.A := P.comap φ
  have hq : q.IsPrime := Ideal.comap_isPrime φ P
  have hR0 : localizationAt ch.A q ∈ spec ch.A := ⟨q, hq, rfl⟩
  have hcond : ∀ a : ch.A, (a : K) ∈ nonUnits (localizationAt ch.A q) ↔ ∃ b : ch.A', (b : L) = algebraMap K L a ∧ b ∈ P := by
    intro a
    rw [mem_nonUnits_localizationAt_iff hq a]
    constructor
    · intro ha; exact ⟨φ a, rfl, ha⟩
    · rintro ⟨b, hb, hbP⟩
      have : b = φ a := Subtype.ext hb
      show φ a ∈ P
      rw [← this]; exact hbP
  have hnZ := hZ _ hR0 hcond
  have hu := hxU _ hR0 hnZ
  have hfinv : x⁻¹ ∈ localizationAt ch.A q := hu.2.2
  rw [← SetLike.mem_coe, ← localizationSet_eq_localizationAt hq] at hfinv
  obtain ⟨a, s, hs, hxs⟩ := hfinv
  refine ⟨le_localizationAt ch.A' P (hintK x hxA), ?_⟩
  have hsP : φ s ∉ P := hs
  have e : (algebraMap K L x)⁻¹ = algebraMap K L a * ((φ s : ch.A') : L)⁻¹ := by
    rw [hφ, ← map_inv₀, hxs, map_div₀, div_eq_mul_inv]
  rw [e]
  exact Subalgebra.mul_mem _ (le_localizationAt ch.A' P (hintK a a.2))
    (Algebra.subset_adjoin (Or.inr ⟨φ s, hsP, rfl⟩))

theorem logDeriv_root_mem (ch : KummerChart D X W V L) {x : K} {y : L} {p : ℕ} (hp : 0 < p)
    (hy : y ^ p = algebraMap K L x) (hy0 : y ≠ 0)
    (h : ch.δ (algebraMap K L x) / algebraMap K L x ∈ ch.A') : ch.δ y / y ∈ ch.A' := by
  have hpk : (p : k) ≠ 0 := by exact_mod_cast hp.ne'
  have e : ch.δ y / y = algebraMap k L ((p : k)⁻¹) * (ch.δ (algebraMap K L x) / algebraMap K L x) := by
    rw [← hy]
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Derivation.leibniz_pow, map_inv₀, map_natCast]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one]
    have hpL : ((p' + 1 : ℕ) : L) ≠ 0 := by
      have : ((p' + 1 : ℕ) : L) = algebraMap k L ((p' + 1 : ℕ) : k) := by simp
      rw [this]; exact (map_ne_zero _).2 (by exact_mod_cast Nat.succ_ne_zero p')
    field_simp
    push_cast; rw [Nat.succ_eq_add_one, pow_succ]; ring
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) h

end L1

section Stab
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (A' : Subalgebra k L) (θ : Derivation k L L)

theorem derivation_stable_mul (hA : ∀ x ∈ A', θ x ∈ A') {P Q : Submodule A' L} (hP : ∀ x ∈ P, θ x ∈ P)
    (hQ : ∀ x ∈ Q, θ x ∈ Q) : ∀ x ∈ P * Q, θ x ∈ P * Q := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun p hp q hq => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul hp (hQ q hq))
      (by rw [show q * θ p = θ p * q from mul_comm _ _]; exact Submodule.mul_mem_mul (hP p hp) hq)
  · rw [θ.map_add]; exact Submodule.add_mem _ hx hy

theorem derivation_stable_one (hA : ∀ x ∈ A', θ x ∈ A') : ∀ x ∈ (1 : Submodule A' L), θ x ∈ (1 : Submodule A' L) := by
  intro x hx
  rw [Submodule.mem_one] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨⟨θ a, hA a a.2⟩, rfl⟩

theorem derivation_stable_pow (hA : ∀ x ∈ A', θ x ∈ A') {P : Submodule A' L} (hP : ∀ x ∈ P, θ x ∈ P) :
    ∀ n : ℕ, ∀ x ∈ P ^ n, θ x ∈ P ^ n := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact derivation_stable_one A' θ hA
  | succ n ih => rw [pow_succ]; exact derivation_stable_mul A' θ hA ih hP

theorem derivation_stable_sup {P Q : Submodule A' L} (hP : ∀ x ∈ P, θ x ∈ P) (hQ : ∀ x ∈ Q, θ x ∈ Q) :
    ∀ x ∈ P ⊔ Q, θ x ∈ P ⊔ Q := by
  intro x hx
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  rw [θ.map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hP p hp)) (Submodule.mem_sup_right (hQ q hq))

theorem derivation_stable_span_singleton (hA : ∀ x ∈ A', θ x ∈ A') {T c : L} (hc : c ∈ A') (hT : θ T = T * c) :
    ∀ x ∈ Submodule.span A' {T}, θ x ∈ Submodule.span A' {T} := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hT]
  rw [show (a : L) * (T * c) + T * θ (a : L) = ((a : L) * c + θ (a : L)) * T by ring]
  exact Submodule.mem_span_singleton.2 ⟨⟨_, Subalgebra.add_mem _ (Subalgebra.mul_mem _ a.2 hc) (hA a a.2)⟩,
    by rw [Subalgebra.smul_def, smul_eq_mul]⟩

end Stab

section Min
variable {L : Type u} [Field L]

theorem exists_least_valuation_mem (μ : AddValuation L (WithTop ℤ)) (S : Set L) (hS : ∀ x ∈ S, 0 ≤ μ x) (hne : ∃ x ∈ S, x ≠ 0) :
    ∃ e ∈ S, e ≠ 0 ∧ ∀ x ∈ S, μ e ≤ μ x := by
  classical
  have hvals : ∃ v : ℕ, ∃ x ∈ S, x ≠ 0 ∧ μ x = (((v : ℕ) : ℤ) : WithTop ℤ) := by
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨a, ha⟩ := exists_int_valuation_eq' μ hx0
    have h2 := hS x hx
    rw [ha] at h2
    have : (0 : ℤ) ≤ a := WithTop.coe_le_coe.1 h2
    exact ⟨a.toNat, x, hx, hx0, by rw [ha, Int.toNat_of_nonneg this]⟩
  obtain ⟨e, he, he0, hev⟩ := Nat.find_spec hvals
  refine ⟨e, he, he0, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, AddValuation.map_zero]; exact le_top
  obtain ⟨a, ha⟩ := exists_int_valuation_eq' μ hx0
  have h2 := hS x hx
  rw [ha] at h2
  have ha0 : (0 : ℤ) ≤ a := WithTop.coe_le_coe.1 h2
  have h3 := Nat.find_min' hvals ⟨x, hx, hx0, by rw [ha, Int.toNat_of_nonneg ha0]⟩
  rw [hev, ha, WithTop.coe_le_coe]
  have : ((Nat.find hvals : ℕ) : ℤ) ≤ (a.toNat : ℤ) := by exact_mod_cast h3
  rw [Int.toNat_of_nonneg ha0] at this
  exact this

end Min

end

end Foliation.Curves.GlobalStep
