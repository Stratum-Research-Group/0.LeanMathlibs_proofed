import Foliation.Curves.LocalToGlobal.DecompositionCoefficients

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section LogDer

variable {L : Type*} [Field L] [Algebra k L] (D : Derivation k L L)

theorem derivation_pow_eq_mul_logDeriv {y : L} (hy : y ≠ 0) (m : ℕ) : D (y ^ m) = (m : L) * y ^ m * (D y / y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem derivation_zpow_eq_mul_logDeriv {y : L} (hy : y ≠ 0) (n : ℤ) : D (y ^ n) = (n : L) * y ^ n * (D y / y) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using derivation_pow_eq_mul_logDeriv D hy m
  · rw [zpow_neg, zpow_natCast, Derivation.leibniz_inv, derivation_pow_eq_mul_logDeriv D hy m, smul_eq_mul]
    push_cast
    have : y ^ m ≠ 0 := pow_ne_zero _ hy
    field_simp

theorem derivation_prod_zpow_eq_mul_sum_logDeriv {ι : Type*} (s : Finset ι) (x : ι → L) (hx : ∀ i, x i ≠ 0) (e : ι → ℤ) :
    D (∏ i ∈ s, x i ^ e i) = (∏ i ∈ s, x i ^ e i) * ∑ i ∈ s, (e i : L) * (D (x i) / x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, derivation_zpow_eq_mul_logDeriv D (hx a), Finset.sum_insert ha,
      smul_eq_mul, smul_eq_mul]
    ring

end LogDer

variable {S : StrictHenselianSetting k Ω E}

section Chart

variable (hS : S.IsStandard) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (h1 : CoefficientFieldLifts S)
include hS hL7 hc h1

theorem mem_L_J_of_mem_Ka {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks :=
  (SetLike.ext_iff.1 (L_J_eq_Ka hS) _).2 ha

theorem exists_derivationToFun_xpow_eq_xpow_mul_of_mem_Lam {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)} (hθ : θ ∈ c.logDerivations) {N : ℝ}
    (hN : N ∈ c.lattice) : ∃ g ∈ c.stageRing S.extendedTower.numBlocks, derivationToFun θ (S.frame.valuePow N) = S.frame.valuePow N * g := by
  classical
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat (Fr_isMonomialFrame hS) hc.isBaseChart hN
  have hxL : ∀ i, c.monomial i ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun i => mem_L_J_of_mem_Ka hS hL7 hc h1 (xp_mem_Ka hS hL7 hc h1 i)
  let x : Fin S.frame.valueRank → S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun i => ⟨c.monomial i, hxL i⟩
  have hxdef : ∀ i, ((x i : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) = c.monomial i := fun i => rfl
  have hx0 : ∀ i, x i ≠ 0 := fun i h => xp_ne_zero hS hL7 hc h1 i (congrArg Subtype.val h)
  choose g hg hgx using fun i => hθ.2 i (x i) rfl
  have hcz : ∀ i, ((x i ^ e i : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) = c.monomial i ^ e i := by
    intro i
    show (S.extendedTower.stageField S.frame S.extendedTower.numBlocks).val (x i ^ e i) = _
    rw [map_zpow₀]; rfl
  have hNL : S.frame.valuePow N ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := mem_L_J_of_mem_Ka hS hL7 hc h1 (xpow_mem_Ka hS (mem_divisibleValueGroup_of_mem_Lat hc hN))
  have hprod : (⟨S.frame.valuePow N, hNL⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) = ∏ i, x i ^ e i := by
    apply Subtype.ext
    show S.frame.valuePow N = ((∏ i, x i ^ e i : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω)
    rw [he]; push_cast; simp only [hcz]
  refine ⟨∑ i, (e i : Ω) * g i, (c.stageRing S.extendedTower.numBlocks).sum_mem fun i _ =>
    (c.stageRing S.extendedTower.numBlocks).mul_mem (by simpa using (c.stageRing S.extendedTower.numBlocks).algebraMap_mem (e i : k)) (hg i), ?_⟩
  rw [derivationToFun_eq_of_mem θ hNL, hprod, derivation_prod_zpow_eq_mul_sum_logDeriv θ _ x hx0 e]
  push_cast
  simp only [hcz, ← he]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [hgx i, hxdef]
  field_simp [xp_ne_zero hS hL7 hc h1 i]

theorem xpow_neg_mul_mem_R_J_of_monoUnit {h : Ω} {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) (hmu : c.IsMonomialTimesUnit j (addValReal h) h) {N : ℝ}
    (hN : N ∈ divisibleValueGroup S.residueField) (hreq : S.frame.valuePow (addValReal h - N) ∈ c.stageRing 0) :
    S.frame.valuePow (-N) * h ∈ c.stageRing S.extendedTower.numBlocks := by
  have hv := mem_divisibleValueGroup_of_mem_Lat hc hmu.2.1
  have e : S.frame.valuePow (-N) = S.frame.valuePow (addValReal h - N) * S.frame.valuePow (-addValReal h) := by
    rw [← xpow_add hS ((divisibleValueGroup S.residueField).sub_mem hv hN) ((divisibleValueGroup S.residueField).neg_mem hv)]; ring_nf
  rw [e, mul_assoc]
  exact (c.stageRing S.extendedTower.numBlocks).mul_mem (mem_R_J_of_mem_R hS hL7 hc (Nat.zero_le _) hreq) (mem_R_J_of_mem_R hS hL7 hc hj hmu.2.2.1)

end Chart

theorem norm_xpow_neg_addValReal_mul_eq_one (hS : S.IsStandard) {h : Ω} (h0 : h ≠ 0) (hv : addValReal h ∈ divisibleValueGroup S.residueField) :
    ‖S.frame.valuePow (-addValReal h) * h‖ = 1 := by
  rw [norm_mul, norm_xpow hS ((divisibleValueGroup S.residueField).neg_mem hv), neg_neg]
  unfold addValReal
  rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 h0)]
  field_simp [norm_ne_zero_iff.2 h0]

end Foliation.Curves.LocalToGlobal
