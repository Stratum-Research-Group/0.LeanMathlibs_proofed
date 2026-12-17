import Mathlib
import Foliation.Statement.LogCanonicalModification
import Foliation.Curves.GlobalStep.RootExtensionIntegralClosure
import Foliation.Curves.GlobalStep.DerivationValuationBound
import Foliation.Compat.Torification.ToricLogRegularity

namespace Foliation.Curves.GlobalStep
open Statement.CompleteModels

universe u

theorem exists_intCast_eq_of_ne_top {x : WithTop ℤ} (h : x ≠ ⊤) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h; exact ⟨n, hn.symm⟩

section V
variable {K : Type*} [Field K]

theorem mem_iff_nonneg_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) (x : K) :
    x ∈ E ↔ 0 ≤ ν x := by
  rw [← hν.1]; rfl

theorem mem_and_inv_mem_of_val_eq_zero {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) {x : K}
    (h : ν x = 0) : x ∈ E ∧ x⁻¹ ∈ E := by
  refine ⟨(mem_iff_nonneg_of_isNormalizedValuationOf hν x).2 h.ge, (mem_iff_nonneg_of_isNormalizedValuationOf hν _).2 ?_⟩
  rw [AddValuation.map_inv, h, neg_zero]

theorem val_eq_zero_of_mem_of_inv_mem {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) {x : K}
    (hx0 : x ≠ 0) (h1 : x ∈ E) (h2 : x⁻¹ ∈ E) : ν x = 0 := by
  have a := (mem_iff_nonneg_of_isNormalizedValuationOf hν x).1 h1
  have b := (mem_iff_nonneg_of_isNormalizedValuationOf hν _).1 h2
  rw [AddValuation.map_inv] at b
  have hx : ν x ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  obtain ⟨n, hn⟩ := exists_intCast_eq_of_ne_top hx
  rw [hn] at a b ⊢
  have : (0 : ℤ) ≤ n := by exact_mod_cast a
  have : (0 : ℤ) ≤ -n := by
    have : ((-n : ℤ) : WithTop ℤ) = -(n : WithTop ℤ) := by simp
    rw [← this] at b; exact_mod_cast b
  have : n = 0 := by omega
  rw [this]; rfl

theorem valuationDominates_self_of_isNormalizedValuationOf {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) :
    ValuationDominates ν E := by
  intro x hx
  refine ⟨(mem_iff_nonneg_of_isNormalizedValuationOf hν x).1 hx, ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [IsNonunitIn]
  have hne : ν x ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
  obtain ⟨n, hn⟩ := exists_intCast_eq_of_ne_top hne
  unfold IsNonunitIn
  rw [mem_iff_nonneg_of_isNormalizedValuationOf hν, AddValuation.map_inv, hn]
  simp only [hx0, false_or]
  have e : -(n : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) := by simp
  rw [e]
  constructor
  · intro h h'; have : (0 : ℤ) < n := by exact_mod_cast h
    have : (0 : ℤ) ≤ -n := by exact_mod_cast h'
    omega
  · intro h
    have : ¬ (0 : ℤ) ≤ -n := fun h' => h (by exact_mod_cast h')
    exact_mod_cast (by omega : (0 : ℤ) < n)

end V

section Dom
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuationDominates_of_dominates {ν : AddValuation K (WithTop ℤ)} {E R₀ : Subalgebra k K}
    (hν : IsNormalizedValuationOf ν (E : Set K)) (hd : Desingularization.LogRegularModels.Dominates E R₀) : ValuationDominates ν (R₀ : Set K) := by
  intro x hx
  have hxE : x ∈ E := hd.1 hx
  have hE := valuationDominates_self_of_isNormalizedValuationOf hν x hxE
  refine ⟨hE.1, ?_⟩
  rw [hE.2]
  unfold IsNonunitIn
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right; intro hinv
        exact h (hd.1 hinv)
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hn : x ∈ Desingularization.LogRegularModels.nonUnits R₀ := ⟨hx, fun hu => h hu.2.2⟩
        have hn' := hd.2 hn
        intro hinv; exact hn'.2 ⟨hxE, hx0, hinv⟩

end Dom

theorem exists_val_eq_mul_of_orderOfDerivationEq {K : Type*} [Field K] (ν : AddValuation K (WithTop ℤ)) (θ : K → K) (m : ℕ) (hm : 0 < m)
    (G : K) (hG : G ≠ 0) (h : OrderOfDerivationEq ν θ m (ν G)) :
    ∃ a : ℤ, ν G = ((m * a : ℤ) : WithTop ℤ) ∧ ∀ f : K, f ≠ 0 → ν f + (a : WithTop ℤ) ≤ ν (θ f) := by
  obtain ⟨hlow, f₀, hf₀, heq⟩ := h
  obtain ⟨cG, hcG⟩ := exists_intCast_eq_of_ne_top ((ν.ne_top_iff).mpr hG)
  obtain ⟨c₀, hc₀⟩ := exists_intCast_eq_of_ne_top ((ν.ne_top_iff).mpr hf₀)
  have hθ0 : ν (θ f₀) ≠ ⊤ := by
    intro h; rw [h, hc₀, hcG] at heq
    have : (m • (⊤ : WithTop ℤ)) = ⊤ := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [succ_nsmul, WithTop.add_top]
    rw [this, ← WithTop.coe_nsmul, ← WithTop.coe_add] at heq
    exact WithTop.coe_ne_top heq.symm
  obtain ⟨c₁, hc₁⟩ := exists_intCast_eq_of_ne_top hθ0
  rw [hc₁, hc₀, hcG, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add] at heq
  have heq' : m • c₁ = m • c₀ + cG := WithTop.coe_injective heq
  simp only [nsmul_eq_mul] at heq'
  refine ⟨c₁ - c₀, by rw [hcG]; congr 1; linarith, fun f hf => ?_⟩
  have hl := hlow f hf
  obtain ⟨c, hc⟩ := exists_intCast_eq_of_ne_top ((ν.ne_top_iff).mpr hf)
  by_cases ht : ν (θ f) = ⊤
  · rw [ht]; exact le_top
  obtain ⟨d, hd⟩ := exists_intCast_eq_of_ne_top ht
  rw [hc, hd, hcG, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add] at hl
  have hl' : m • c + cG ≤ m • d := WithTop.coe_le_coe.1 hl
  simp only [nsmul_eq_mul] at hl'
  rw [hc, hd, ← WithTop.coe_add]
  apply WithTop.coe_le_coe.2
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith

theorem val_algebraMap_eq_mul_ramification {K L : Type*} [Field K] [Field L] [Algebra K L] {E : Set K} {E' : Set L}
    {ν : AddValuation K (WithTop ℤ)} {μ : AddValuation L (WithTop ℤ)} (hν : IsNormalizedValuationOf ν E)
    (hμ : IsNormalizedValuationOf μ E') (hEE' : ∀ x ∈ E, algebraMap K L x ∈ E') {s : K} (hs : ν s = 1) {e : ℤ}
    (he : μ (algebraMap K L s) = e) {x : K} {n : ℤ} (hx : ν x = n) :
    μ (algebraMap K L x) = ((n * e : ℤ) : WithTop ℤ) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, AddValuation.map_zero] at hs; exact WithTop.top_ne_coe hs
  set u := x * s ^ (-n) with hu
  have hνu : ν u = 0 := by
    rw [hu, AddValuation.map_mul, val_zpow_of_val_eq_one ν s hs, hx, ← WithTop.coe_add]; simp
  obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_val_eq_zero hν hνu
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at hνu; exact WithTop.top_ne_zero hνu
  have hμu : μ (algebraMap K L u) = 0 :=
    val_eq_zero_of_mem_of_inv_mem hμ ((map_ne_zero _).2 hu0) (hEE' _ h1) (by rw [← map_inv₀]; exact hEE' _ h2)
  have hxu : x = u * s ^ n := by rw [hu, mul_assoc, ← zpow_add₀ hs0]; simp
  have hμsz : μ (algebraMap K L s ^ n) = ((n * e : ℤ) : WithTop ℤ) := by
    obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [zpow_natCast, AddValuation.map_pow, he, ← WithTop.coe_nsmul]; simp
    · rw [zpow_neg, zpow_natCast, AddValuation.map_inv, AddValuation.map_pow, he, ← WithTop.coe_nsmul]
      simp [neg_mul]
  rw [hxu, map_mul, map_zpow₀, AddValuation.map_mul, hμu, zero_add, hμsz]

theorem derivation_apply_eq_mul_logDer_pow {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L] (θ : Derivation k L L)
    (m : ℕ) (hm : 0 < m) (y : L) :
    θ y = y * (θ (y ^ m) * (y ^ m)⁻¹ * algebraMap k L ((m : k)⁻¹)) := by
  rw [derivation_apply_eq_of_pow_charZero θ m hm y]; ring

end Foliation.Curves.GlobalStep
