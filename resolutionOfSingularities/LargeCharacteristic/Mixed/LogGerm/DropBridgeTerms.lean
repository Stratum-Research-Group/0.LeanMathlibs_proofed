import LargeCharacteristic.Mixed.LogGerm.DropBridgeCone
import LargeCharacteristic.Mixed.LogGerm.DropBridgeTermsAux
import LargeCharacteristic.Mixed.LogGerm.DropTermSpan
import LargeCharacteristic.Mixed.LogGerm.DropBridgeEquationG
import LargeCharacteristic.Mixed.LogGerm.DropBridgeRoots

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropBridgeTermsCuts

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logDropBridge_equationG (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {ε' : Fin s → ℝ} (hε'0 : ∀ j, 0 ≤ ε' j)
    (hlev : ∀ i, logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∈
      valuativeLevel (Fin.append (fun j => logDropConeMk x Y e N nY nE
          (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
        (logDropConeE x Y e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1)
    (i : Fin m) {K : ℕ} (hK : 0 < K) (kY : Fin a → ℕ) (kE : Fin s → ℕ)
    (hkY : ∀ j, (w j : ℝ) = (kY j : ℝ) / K) (hkE : ∀ j, ε' j ≤ (kE j : ℝ) / K) :
    ∃ (M : ℕ) (c : ℕ → logGrRed x Y e N nY nE), 1 ≤ M ∧
      (∀ l, c l ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ),
        l * K ≤ ∑ j, b j * kY j + ∑ j, γ j * kE j ∧
        z = (∏ j, logGrRedMk x Y e N nY nE
            (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ^ b j) *
          ∏ j, logGrRedE x Y e N nY nE j ^ γ j}) ∧
      logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ M +
        ∑ l ∈ Finset.Icc 1 M,
          c l * logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ (M - l) = 0 := by
  exact dropBridgeEquationG_exists hS hε'0 hlev i hK kY kE hkY hkE

theorem logDropBridge_coordinates (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE) :
    ∃ (κ : Type u) (_ : Field κ)
      (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE),
      (∀ k, Φ (MvPowerSeries.X (Sum.inl k)) = Ideal.Quotient.mk _ (u k)) ∧
      ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1) :=
  logDropBridgeAux_cohen hS

theorem logDropBridge_roots (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {κ : Type u} [Field κ]
    (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE)
    (hΦe : ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1))
    (i : Fin m) {K : ℕ} (hK : 0 < K) (kY : Fin a → ℕ) (kE : Fin s → ℕ)
    (hkY : ∀ j, (w j : ℝ) = (kY j : ℝ) / K) (M : ℕ) (c : ℕ → logGrRed x Y e N nY nE)
    (hM : 1 ≤ M)
    (hc : ∀ l, c l ∈ Ideal.span {z | ∃ (b : Fin a → ℕ) (γ : Fin s → ℕ),
      l * K ≤ ∑ j, b j * kY j + ∑ j, γ j * kE j ∧
      z = (∏ j, logGrRedMk x Y e N nY nE
          (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j)) ^ b j) *
        ∏ j, logGrRedE x Y e N nY nE j ^ γ j})
    (heq : logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ M +
      ∑ l ∈ Finset.Icc 1 M,
        c l * logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i) ^ (M - l) = 0)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (l : ℕ) (hlμ : l ≤ F.deg)
    (b : LogConeVar a nE →₀ ℕ) (hb : b ∈ ((F.f i).coeff (F.deg - l)).support)
    (γ : Fin f ⊕ {j : Fin s // nE j = 0} →₀ ℕ)
    (hγ : MvPowerSeries.coeff γ (Φ.symm (((F.f i).coeff (F.deg - l)).coeff b)) ≠ 0) :
    l * K ≤ ∑ j, b (Sum.inl j) * kY j + ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * kE j.1 +
      ∑ j : {j : Fin s // nE j = 0}, γ (Sum.inr j) * kE j.1 := by
  exact logDropRoots_weight hS Φ hΦe i hK kY kE hkY M c hM hc heq F hF l hlμ b hb γ hγ

theorem logDropBridge_termSpan (hN : 0 < N) (hw : ∀ j, w j = (nY j : ℚ) / N) {ε' : Fin s → ℝ}
    (hε'0 : ∀ j, 0 ≤ ε' j) {κ : Type u} [Field κ]
    (Φ : MvPowerSeries (Fin f ⊕ {j : Fin s // nE j = 0}) κ ≃+* logConeBase x Y e N nY nE)
    (hΦe : ∀ j, Φ (MvPowerSeries.X (Sum.inr j)) = Ideal.Quotient.mk _ (e j.1))
    (c : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (l : ℕ)
    (hhom : ∀ b ∈ c.support, ∑ j, b (Sum.inl j) * nY j +
      ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * nE j.1 = l * N)
    (hmono : ∀ b ∈ c.support, ∀ γ : Fin f ⊕ {j : Fin s // nE j = 0} →₀ ℕ,
      MvPowerSeries.coeff γ (Φ.symm (c.coeff b)) ≠ 0 →
        (l : ℝ) ≤ ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
          ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ε' j.1 +
          ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) * ε' j.1) :
    c ∈ logTermSpan x Y e w N nY nE ε' l := by
  refine logDropTermSpan_mem Φ hΦe ε' l c (fun d hd => ?_)
    (fun d n hd hn => hmono d (MvPolynomial.mem_support_iff.2 hd) n hn)
  have h := hhom d (MvPolynomial.mem_support_iff.2 hd)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h' : ((∑ j, d (Sum.inl j) * nY j +
      ∑ j : {j : Fin s // 0 < nE j}, d (Sum.inr j) * nE j.1 : ℕ) : ℝ) = ((l * N : ℕ) : ℝ) := by
    rw [h]
  push_cast at h'
  have hwj : ∀ j, (w j : ℝ) = (nY j : ℝ) / N := fun j => by
    rw [hw j]
    push_cast
    ring
  simp only [hwj]
  have e1 : ∑ j, (d (Sum.inl j) : ℝ) * ((nY j : ℝ) / N) +
      ∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * ((nE j.1 : ℝ) / N) =
      (∑ j, (d (Sum.inl j) : ℝ) * nY j +
        ∑ j : {j : Fin s // 0 < nE j}, (d (Sum.inr j) : ℝ) * nE j.1) / N := by
    rw [add_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, h', mul_div_assoc, div_self hNr.ne', mul_one]

end DropBridgeTermsCuts

section DropBridgeTerms

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {w : Fin a → ℚ}
  {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logDropBridge_terms (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)] {ε' : Fin s → ℝ} (hε'0 : ∀ j, 0 ≤ ε' j)
    (hlev : ∀ i, logDropConeMk x Y e N nY nE
        (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) ∈
      valuativeLevel (Fin.append (fun j => logDropConeMk x Y e N nY nE
          (logGrRedMk x Y e N nY nE (Ideal.Quotient.mk _ (logVertexY x Y e N nY nE j))))
        (logDropConeE x Y e N nY nE)) (Fin.append (fun j => (w j : ℝ)) ε') 1)
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) (i : Fin m) (l : ℕ) (hl : 1 ≤ l) (hlμ : l ≤ F.deg) :
    (F.f i).coeff (F.deg - l) ∈ logTermSpan x Y e w N nY nE ε' l := by
  classical
  obtain ⟨κ, _, Φ, -, hΦe⟩ := logDropBridge_coordinates hS.toIsLogConeData
  obtain ⟨F₀, hF₀, -, hhom₀, -⟩ := logCone_exists_system hS.toIsLogConeData
  have hFF : ∀ k, F.f k = F₀.f k := fun k => by
    apply Polynomial.map_injective _
      (IsFractionRing.injective (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))))
    rw [hF.map_eq k, hF₀.map_eq k]
  have hdeg : F.deg = F₀.deg := by rw [← F.natDegree_eq i, ← F₀.natDegree_eq i, hFF i]
  have hN := hS.N_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine logDropBridge_termSpan hN hS.w_eq hε'0 Φ hΦe _ l (fun b hb => ?_) (fun b hb γ hγ => ?_)
  · refine hhom₀ i l b (hdeg ▸ hlμ) ?_
    rw [← hdeg, ← hFF i]
    exact hb
  · by_contra hlt
    push Not at hlt
    set R : ℝ := ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) +
      ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ε' j.1 +
      ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) * ε' j.1 with hR
    set S : ℝ := ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) +
      ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) with hSdef
    have hlR : 0 < (l : ℝ) - R := by linarith
    obtain ⟨q, hq⟩ := exists_nat_gt (S / ((N : ℝ) * ((l : ℝ) - R)))
    set K : ℕ := N * (q + 1) with hKdef
    have hK : 0 < K := Nat.mul_pos hN (Nat.succ_pos q)
    have hKr : (K : ℝ) = (N : ℝ) * ((q : ℝ) + 1) := by
      rw [hKdef]
      push_cast
      ring
    set kY : Fin a → ℕ := fun j => nY j * (q + 1) with hkYdef
    set kE : Fin s → ℕ := fun j => ⌈ε' j * K⌉₊ with hkEdef
    have hkY : ∀ j, (w j : ℝ) = (kY j : ℝ) / K := fun j => by
      rw [hS.w_eq j, hkYdef, hKr]
      push_cast
      field_simp
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hkE : ∀ j, ε' j ≤ (kE j : ℝ) / K := fun j => by
      rw [le_div_iff₀ hKpos, hkEdef]
      exact Nat.le_ceil _
    have hkE' : ∀ j, (kE j : ℝ) ≤ ε' j * K + 1 := fun j => by
      rw [hkEdef]
      exact (Nat.ceil_lt_add_one (mul_nonneg (hε'0 j) hKpos.le)).le
    obtain ⟨M, cc, hM, hcc, heq⟩ :=
      logDropBridge_equationG hS hε'0 hlev i hK kY kE hkY hkE
    have hnat := logDropBridge_roots hS Φ hΦe i hK kY kE hkY M cc hM hcc heq F hF l hlμ b hb γ hγ
    have hreal : ((l * K : ℕ) : ℝ) ≤ ((∑ j, b (Sum.inl j) * kY j +
        ∑ j : {j : Fin s // 0 < nE j}, b (Sum.inr j) * kE j.1 +
        ∑ j : {j : Fin s // nE j = 0}, γ (Sum.inr j) * kE j.1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    have h1 : ∑ j, (b (Sum.inl j) : ℝ) * (kY j : ℝ) = (K : ℝ) * ∑ j, (b (Sum.inl j) : ℝ) * (w j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hkY j]
      field_simp
    have h2 : ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * (kE j.1 : ℝ) ≤
        (K : ℝ) * ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) * ε' j.1 +
          ∑ j : {j : Fin s // 0 < nE j}, (b (Sum.inr j) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := hkE' j.1
      have hb0 : (0 : ℝ) ≤ b (Sum.inr j) := Nat.cast_nonneg _
      nlinarith
    have h3 : ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) * (kE j.1 : ℝ) ≤
        (K : ℝ) * ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) * ε' j.1 +
          ∑ j : {j : Fin s // nE j = 0}, (γ (Sum.inr j) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := hkE' j.1
      have hg0 : (0 : ℝ) ≤ γ (Sum.inr j) := Nat.cast_nonneg _
      nlinarith
    have hmain : (l : ℝ) * K ≤ (K : ℝ) * R + S := by
      rw [hR, hSdef]
      nlinarith only [hreal, h1, h2, h3]
    have hq' : S < (N : ℝ) * ((l : ℝ) - R) * q := by
      rw [div_lt_iff₀ (mul_pos hNr hlR)] at hq
      linarith only [hq]
    have hKl : (K : ℝ) * ((l : ℝ) - R) ≤ S := by
      rwa [mul_sub, sub_le_iff_le_add, mul_comm (K : ℝ) (l : ℝ), add_comm S]
    rw [hKr] at hKl
    have e2 : (N : ℝ) * ((q : ℝ) + 1) * ((l : ℝ) - R) =
        (N : ℝ) * ((l : ℝ) - R) * q + (N : ℝ) * ((l : ℝ) - R) := by ring
    linarith only [hKl, hq', e2, mul_pos hNr hlR]

end DropBridgeTerms

end LargeCharacteristic.Mixed

end
