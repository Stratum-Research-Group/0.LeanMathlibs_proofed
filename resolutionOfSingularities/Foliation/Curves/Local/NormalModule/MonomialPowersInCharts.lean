import Foliation.Curves.Local.NormalModule.ChartFrameDecomposition

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem natCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) : (n : ℝ) * γ ∈ divisibleValueGroup K := by
  rw [← nsmul_eq_mul]; exact nsmul_mem hγ n

theorem intCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℤ) : (n : ℝ) * γ ∈ divisibleValueGroup K := by
  rw [← zsmul_eq_mul]; exact zsmul_mem hγ n

theorem abs_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : |γ| ∈ divisibleValueGroup K := by
  rcases abs_choice γ with h | h <;> rw [h]
  · exact hγ
  · exact neg_mem hγ

section Xpow

variable (hF : F.IsMonomialFrame)
include hF

theorem xpow_zero_eq_one : F.valuePow 0 = 1 := by
  have h0 : (0 : ℝ) ∈ divisibleValueGroup K := (divisibleValueGroup K).zero_mem
  have h := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at h
  have hne := hF.valuePow_ne_zero 0 h0
  have : F.valuePow 0 * 1 = F.valuePow 0 * F.valuePow 0 := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ hne this).symm

theorem xpow_add_of_mem_divisibleValueGroup {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    F.valuePow (γ + δ) = F.valuePow γ * F.valuePow δ := hF.valuePow_add γ hγ δ hδ

theorem xpow_neg_of_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) = (F.valuePow γ)⁻¹ := by
  have h := hF.valuePow_add γ hγ (-γ) (neg_mem hγ)
  rw [add_neg_cancel, xpow_zero_eq_one hF] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem xpow_sub_of_mem_divisibleValueGroup {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    F.valuePow (γ - δ) = F.valuePow γ * (F.valuePow δ)⁻¹ := by
  rw [sub_eq_add_neg, xpow_add_of_mem_divisibleValueGroup hF hγ (neg_mem hδ), xpow_neg_of_mem_divisibleValueGroup hF hδ]

theorem xpow_ne_zero_of_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ≠ 0 := hF.valuePow_ne_zero γ hγ

theorem xpow_natCast_mul {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) : F.valuePow (n * γ) = F.valuePow γ ^ n := by
  induction n with
  | zero => simp [xpow_zero_eq_one hF]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * γ = n * γ + γ := by push_cast; ring
    rw [e, xpow_add_of_mem_divisibleValueGroup hF (natCast_mul_mem_divisibleValueGroup hγ n) hγ, ih, pow_succ]

theorem xpow_mul_xpow_neg {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ * F.valuePow (-γ) = 1 := by
  rw [xpow_neg_of_mem_divisibleValueGroup hF hγ, mul_inv_cancel₀ (xpow_ne_zero_of_mem_divisibleValueGroup hF hγ)]

theorem xpow_neg_mul_xpow {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow (-γ) * F.valuePow γ = 1 := by
  rw [mul_comm]; exact xpow_mul_xpow_neg hF hγ

theorem xpow_mul_xpow_mul_assoc {a b : ℝ} (ha : a ∈ divisibleValueGroup K) (hb : b ∈ divisibleValueGroup K) (h : Ω) :
    F.valuePow a * (F.valuePow b * h) = F.valuePow (a + b) * h := by
  rw [xpow_add_of_mem_divisibleValueGroup hF ha hb, mul_assoc]

theorem xpow_add_mul_mul_mem {A : Subalgebra k Ω} {C D : ℝ} (hC : C ∈ divisibleValueGroup K) (hD : D ∈ divisibleValueGroup K) {a b : Ω}
    (ha : F.valuePow C * a ∈ A) (hb : F.valuePow D * b ∈ A) : F.valuePow (C + D) * (a * b) ∈ A := by
  rw [xpow_add_of_mem_divisibleValueGroup hF hC hD]
  have := A.mul_mem ha hb
  convert this using 1; ring

theorem xpow_add_mul_mem_of_xpow_mem {A : Subalgebra k Ω} {C D : ℝ} (hC : C ∈ divisibleValueGroup K) (hD : D ∈ divisibleValueGroup K) {a : Ω}
    (ha : F.valuePow C * a ∈ A) (hx : F.valuePow D ∈ A) : F.valuePow (C + D) * a ∈ A := by
  rw [xpow_add_of_mem_divisibleValueGroup hF hC hD]
  have := A.mul_mem ha hx
  convert this using 1; ring

theorem xpow_mul_mem_of_eq {A : Subalgebra k Ω} {C D : ℝ} (e : C = D) {a : Ω} (ha : F.valuePow C * a ∈ A) :
    F.valuePow D * a ∈ A := e ▸ ha

end Xpow

theorem subset_henselizationIn (C : Set Ω) : C ⊆ (henselizationIn k C : Set Ω) := by
  intro x hx
  show x ∈ sInf {H : Subalgebra k Ω | C ⊆ H ∧ IsDominatedHenselianSubring H}
  exact Algebra.mem_sInf.2 fun p hp => hp.1 hx

section

variable {T : BlockTower Ω} (c : TowerChart F T)

theorem chart_R_zero_eq_base : c.stageRing 0 = c.toBaseChart.baseRing := by rw [TowerChart.stageRing]

theorem chart_R_le_succ (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  intro x hx
  rw [TowerChart.stageRing]
  split_ifs
  · exact subset_henselizationIn _ (Or.inl hx)
  · exact hx

theorem chart_R_mono {j j' : ℕ} (h : j ≤ j') : c.stageRing j ≤ c.stageRing j' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (chart_R_le_succ c _)

theorem chart_xp_mem_R_zero (i : Fin F.valueRank) : c.monomial i ∈ c.stageRing 0 := by
  rw [chart_R_zero_eq_base]; exact subset_henselizationIn _ (Or.inr ⟨i, rfl⟩)

theorem chart_kap_subset_R_zero : (c.residueField : Set Ω) ⊆ c.stageRing 0 := by
  intro x hx; rw [chart_R_zero_eq_base]; exact subset_henselizationIn _ (Or.inl hx)

theorem chart_u_mem_R_succ (p : T.Index) : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
  rw [TowerChart.stageRing, dif_pos p.1.isLt]
  exact subset_henselizationIn _ (Or.inr ⟨p.2, rfl⟩)

theorem chart_algebraMap_mem_R (j : ℕ) (a : k) : algebraMap k Ω a ∈ c.stageRing j := (c.stageRing j).algebraMap_mem a

variable (hb : c.toBaseChart.IsBaseChart)
include hb

theorem chart_lat_le_divisibleValueGroup : c.lattice ≤ (divisibleValueGroup K).toAddSubgroup :=
  (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hb.exponent_mem i)

theorem chart_mem_divisibleValueGroup_of_mem_lat {γ : ℝ} (h : γ ∈ c.lattice) : γ ∈ divisibleValueGroup K := chart_lat_le_divisibleValueGroup c hb h

theorem chart_mem_divisibleValueGroup_of_mem_closure {γ : ℝ} (h : γ ∈ AddSubmonoid.closure (Set.range c.exponent)) : γ ∈ divisibleValueGroup K :=
  chart_mem_divisibleValueGroup_of_mem_lat c hb ((AddSubmonoid.closure_le (S := (c.lattice).toAddSubmonoid)).2
    (fun x hx => AddSubgroup.subset_closure hx) h)

end

section

variable {T : BlockTower Ω} (c : TowerChart F T)

theorem chart_exists_sub_of_mem_lat {γ : ℝ} (h : γ ∈ c.lattice) : ∃ a ∈ AddSubmonoid.closure (Set.range c.exponent),
    ∃ b ∈ AddSubmonoid.closure (Set.range c.exponent), γ = a - b := by
  have h' : γ ∈ AddSubgroup.closure (Set.range c.exponent) := h
  clear h
  induction h' using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, AddSubmonoid.subset_closure hx, 0, zero_mem _, by ring⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, b, hb', rfl⟩ := ihx
    obtain ⟨a', ha', b', hb'', rfl⟩ := ihy
    exact ⟨a + a', add_mem ha ha', b + b', add_mem hb' hb'', by ring⟩
  | neg x _ ihx =>
    obtain ⟨a, ha, b, hb', rfl⟩ := ihx
    exact ⟨b, hb', a, ha, by ring⟩

theorem chart_mem_lat_of_mem_closure {γ : ℝ} (h : γ ∈ AddSubmonoid.closure (Set.range c.exponent)) : γ ∈ c.lattice :=
  (AddSubmonoid.closure_le (S := (c.lattice).toAddSubmonoid)).2
    (fun _ hx => AddSubgroup.subset_closure hx) h

theorem chart_exists_nsmul_sum_sub_mem_closure {a : ℝ} (ha : a ∈ AddSubmonoid.closure (Set.range c.exponent)) :
    ∃ n : ℕ, (n : ℝ) * (∑ i, c.exponent i) - a ∈ AddSubmonoid.closure (Set.range c.exponent) := by
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, ?_⟩
    rw [Nat.cast_one, one_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    exact sum_mem (fun j _ => AddSubmonoid.subset_closure ⟨j, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    refine ⟨n + m, ?_⟩
    have e : ((n + m : ℕ) : ℝ) * (∑ i, c.exponent i) - (x + y) =
        ((n : ℝ) * (∑ i, c.exponent i) - x) + ((m : ℝ) * (∑ i, c.exponent i) - y) := by push_cast; ring
    rw [e]; exact add_mem hn hm

variable (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart)
include hF hb

theorem chart_xpow_mem_R_zero_of_mem_closure {γ : ℝ} (h : γ ∈ AddSubmonoid.closure (Set.range c.exponent)) :
    F.valuePow γ ∈ c.stageRing 0 := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact chart_xp_mem_R_zero c i
  | zero => rw [xpow_zero_eq_one hF]; exact (c.stageRing 0).one_mem
  | add x y hx hy ihx ihy =>
    rw [xpow_add_of_mem_divisibleValueGroup hF (chart_mem_divisibleValueGroup_of_mem_closure c hb hx) (chart_mem_divisibleValueGroup_of_mem_closure c hb hy)]; exact (c.stageRing 0).mul_mem ihx ihy

theorem chart_xpow_mem_R_of_mem_closure {γ : ℝ} (h : γ ∈ AddSubmonoid.closure (Set.range c.exponent)) (j : ℕ) :
    F.valuePow γ ∈ c.stageRing j := chart_R_mono c (Nat.zero_le j) (chart_xpow_mem_R_zero_of_mem_closure c hF hb h)

theorem chart_monomialProd_eq_xpow_sum : c.monomialProd = F.valuePow (∑ i, c.exponent i) := by
  unfold TowerChart.monomialProd
  have key : ∀ s : Finset (Fin F.valueRank), ∏ i ∈ s, c.monomial i = F.valuePow (∑ i ∈ s, c.exponent i) := by
    intro s
    refine Finset.induction_on s (by simp [xpow_zero_eq_one hF]) ?_
    intro i s hi ih
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
      xpow_add_of_mem_divisibleValueGroup hF (hb.exponent_mem i) (sum_mem fun j _ => hb.exponent_mem j)]
    rfl
  exact key _

theorem chart_sum_gam_mem_divisibleValueGroup : ∑ i, c.exponent i ∈ divisibleValueGroup K := sum_mem fun i _ => hb.exponent_mem i

theorem chart_mem_Rx_of_xpow_mul_mem {j : ℕ} {γ : ℝ} (hγ : γ ∈ c.lattice) {h : Ω} (hh : F.valuePow γ * h ∈ c.stageRing j) :
    h ∈ c.ringLocalizedMonomial j := by
  obtain ⟨a, ha, b, hb', rfl⟩ := chart_exists_sub_of_mem_lat c hγ
  obtain ⟨n, hn⟩ := chart_exists_nsmul_sum_sub_mem_closure c ha
  refine ⟨n, ?_⟩
  have hs := chart_sum_gam_mem_divisibleValueGroup c hF hb
  have hA := chart_mem_divisibleValueGroup_of_mem_closure c hb ha
  have hB := chart_mem_divisibleValueGroup_of_mem_closure c hb hb'
  have hN := chart_mem_divisibleValueGroup_of_mem_closure c hb hn
  have e : c.monomialProd ^ n * h =
      F.valuePow ((n : ℝ) * (∑ i, c.exponent i) - a) * (F.valuePow b * (F.valuePow (a - b) * h)) := by
    rw [xpow_mul_xpow_mul_assoc hF hB (sub_mem hA hB),
      xpow_mul_xpow_mul_assoc hF hN (add_mem hB (sub_mem hA hB)), chart_monomialProd_eq_xpow_sum c hF hb,
      ← xpow_natCast_mul hF hs]
    congr 2; ring
  rw [e]
  exact (c.stageRing j).mul_mem (chart_xpow_mem_R_of_mem_closure c hF hb hn j) ((c.stageRing j).mul_mem (chart_xpow_mem_R_of_mem_closure c hF hb hb' j) hh)

theorem chart_exists_common_upper_exponent {C1 C2 : ℝ} (h1 : C1 ∈ c.lattice) (h2 : C2 ∈ c.lattice) :
    ∃ C ∈ c.lattice, C - C1 ∈ AddSubmonoid.closure (Set.range c.exponent) ∧
      C - C2 ∈ AddSubmonoid.closure (Set.range c.exponent) := by
  obtain ⟨a, ha, b, hb', e⟩ := chart_exists_sub_of_mem_lat c (sub_mem h2 h1)
  refine ⟨C1 + a, add_mem h1 (chart_mem_lat_of_mem_closure c ha), by simpa using ha, ?_⟩
  have : C1 + a - C2 = b := by linarith
  rw [this]; exact hb'

end

section DerFn

variable {L : IntermediateField k Ω} (θ : Derivation k L L)

theorem derivationToFun_of_mem {a : Ω} (h : a ∈ L) : derivationToFun θ a = ((θ ⟨a, h⟩ : L) : Ω) := by
  unfold derivationToFun; rw [dif_pos h]

theorem derivationToFun_coe (a : L) : derivationToFun θ a = ((θ a : L) : Ω) := derivationToFun_of_mem θ a.2

theorem derivationToFun_mem (a : Ω) : derivationToFun θ a ∈ L := by
  unfold derivationToFun; split_ifs
  · exact (θ _).2
  · exact L.zero_mem

theorem derivationToFun_add {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a + b) = derivationToFun θ a + derivationToFun θ b := by
  rw [derivationToFun_of_mem θ (L.add_mem ha hb), derivationToFun_of_mem θ ha, derivationToFun_of_mem θ hb]
  have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [this, map_add]; rfl

theorem derivationToFun_neg {a : Ω} (ha : a ∈ L) : derivationToFun θ (-a) = -derivationToFun θ a := by
  rw [derivationToFun_of_mem θ (L.neg_mem ha), derivationToFun_of_mem θ ha]
  have : (⟨-a, L.neg_mem ha⟩ : L) = -⟨a, ha⟩ := rfl
  rw [this, map_neg]; rfl

theorem derivationToFun_sub {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a - b) = derivationToFun θ a - derivationToFun θ b := by
  rw [sub_eq_add_neg, derivationToFun_add θ ha (L.neg_mem hb), derivationToFun_neg θ hb, ← sub_eq_add_neg]

theorem derivationToFun_mul {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a * b) = a * derivationToFun θ b + b * derivationToFun θ a := by
  rw [derivationToFun_of_mem θ (L.mul_mem ha hb), derivationToFun_of_mem θ ha, derivationToFun_of_mem θ hb]
  have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, Derivation.leibniz]; rfl

theorem derivationToFun_zero : derivationToFun θ 0 = 0 := by
  rw [derivationToFun_of_mem θ L.zero_mem]
  have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
  rw [this, map_zero]; rfl

theorem derivationToFun_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, f i ∈ L) :
    derivationToFun θ (∑ i ∈ s, f i) = ∑ i ∈ s, derivationToFun θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, derivationToFun_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      derivationToFun_add θ (hf i (Finset.mem_insert_self i s)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem derivationToFun_mul_of_eq_zero {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) (h0 : derivationToFun θ a = 0) :
    derivationToFun θ (a * b) = a * derivationToFun θ b := by
  rw [derivationToFun_mul θ ha hb, h0, mul_zero, add_zero]

end DerFn

section

variable {T : BlockTower Ω} (c : TowerChart F T)

def IsLaurentMultiple (n : ℕ) (h : Ω) : Prop := ∃ C ∈ c.lattice, F.valuePow C * h ∈ c.stageRing n

variable (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart)
include hF hb

theorem IsLaurentMultiple.exists_common_exponent {n : ℕ} {h1 h2 : Ω} (H1 : IsLaurentMultiple c n h1) (H2 : IsLaurentMultiple c n h2) :
    ∃ C ∈ c.lattice, F.valuePow C * h1 ∈ c.stageRing n ∧ F.valuePow C * h2 ∈ c.stageRing n := by
  obtain ⟨C1, hC1, h1'⟩ := H1
  obtain ⟨C2, hC2, h2'⟩ := H2
  obtain ⟨C, hC, ha, hb'⟩ := chart_exists_common_upper_exponent c hF hb hC1 hC2
  refine ⟨C, hC, ?_, ?_⟩
  · have e : F.valuePow C * h1 = F.valuePow (C - C1) * (F.valuePow C1 * h1) := by
      rw [xpow_mul_xpow_mul_assoc hF (chart_mem_divisibleValueGroup_of_mem_closure c hb ha) (chart_mem_divisibleValueGroup_of_mem_lat c hb hC1)]; congr 2; ring
    rw [e]; exact (c.stageRing n).mul_mem (chart_xpow_mem_R_of_mem_closure c hF hb ha n) h1'
  · have e : F.valuePow C * h2 = F.valuePow (C - C2) * (F.valuePow C2 * h2) := by
      rw [xpow_mul_xpow_mul_assoc hF (chart_mem_divisibleValueGroup_of_mem_closure c hb hb') (chart_mem_divisibleValueGroup_of_mem_lat c hb hC2)]; congr 2; ring
    rw [e]; exact (c.stageRing n).mul_mem (chart_xpow_mem_R_of_mem_closure c hF hb hb' n) h2'

theorem IsLaurentMultiple.of_mem {n : ℕ} {h : Ω} (H : h ∈ c.stageRing n) : IsLaurentMultiple c n h :=
  ⟨0, zero_mem _, by rw [xpow_zero_eq_one hF, one_mul]; exact H⟩

theorem IsLaurentMultiple.add {n : ℕ} {h1 h2 : Ω} (H1 : IsLaurentMultiple c n h1) (H2 : IsLaurentMultiple c n h2) :
    IsLaurentMultiple c n (h1 + h2) := by
  obtain ⟨C, hC, a1, a2⟩ := exists_common_exponent c hF hb H1 H2
  exact ⟨C, hC, by rw [mul_add]; exact add_mem a1 a2⟩

theorem IsLaurentMultiple.neg {n : ℕ} {h : Ω} (H : IsLaurentMultiple c n h) : IsLaurentMultiple c n (-h) := by
  obtain ⟨C, hC, a⟩ := H
  exact ⟨C, hC, by rw [mul_neg]; exact neg_mem a⟩

theorem IsLaurentMultiple.sub {n : ℕ} {h1 h2 : Ω} (H1 : IsLaurentMultiple c n h1) (H2 : IsLaurentMultiple c n h2) :
    IsLaurentMultiple c n (h1 - h2) := by
  rw [sub_eq_add_neg]; exact add c hF hb H1 (neg c hF hb H2)

theorem IsLaurentMultiple.mul {n : ℕ} {h1 h2 : Ω} (H1 : IsLaurentMultiple c n h1) (H2 : IsLaurentMultiple c n h2) :
    IsLaurentMultiple c n (h1 * h2) := by
  obtain ⟨C1, hC1, a1⟩ := H1
  obtain ⟨C2, hC2, a2⟩ := H2
  refine ⟨C1 + C2, add_mem hC1 hC2, ?_⟩
  have e : F.valuePow (C1 + C2) * (h1 * h2) = (F.valuePow C1 * h1) * (F.valuePow C2 * h2) := by
    rw [xpow_add_of_mem_divisibleValueGroup hF (chart_mem_divisibleValueGroup_of_mem_lat c hb hC1) (chart_mem_divisibleValueGroup_of_mem_lat c hb hC2)]; ring
  rw [e]; exact mul_mem a1 a2

theorem IsLaurentMultiple.xpow_mul {n : ℕ} {l : ℝ} (hl : l ∈ c.lattice) {h : Ω} (H : IsLaurentMultiple c n h) :
    IsLaurentMultiple c n (F.valuePow l * h) := by
  obtain ⟨C, hC, a⟩ := H
  refine ⟨C - l, sub_mem hC hl, ?_⟩
  rw [xpow_mul_xpow_mul_assoc hF (chart_mem_divisibleValueGroup_of_mem_lat c hb (sub_mem hC hl)) (chart_mem_divisibleValueGroup_of_mem_lat c hb hl), sub_add_cancel]
  exact a

theorem IsLaurentMultiple.sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Ω) (H : ∀ i ∈ s, IsLaurentMultiple c n (f i)) :
    IsLaurentMultiple c n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact of_mem c hF hb (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add c hF hb (H i (Finset.mem_insert_self i s))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

theorem IsLaurentMultiple.mono {n n' : ℕ} (hn : n ≤ n') {h : Ω} (H : IsLaurentMultiple c n h) : IsLaurentMultiple c n' h := by
  obtain ⟨C, hC, a⟩ := H
  exact ⟨C, hC, chart_R_mono c hn a⟩

theorem IsLaurentMultiple.mem_Rx {n : ℕ} {h : Ω} (H : IsLaurentMultiple c n h) : h ∈ c.ringLocalizedMonomial n := by
  obtain ⟨C, hC, a⟩ := H
  exact chart_mem_Rx_of_xpow_mul_mem c hF hb hC a

end

section

variable {T : BlockTower Ω} (c : TowerChart F T)

section EvBase

variable (hEV : ChartEvaluationProperties K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) (j : Fin T.numBlocks)
include hEV hT hc

theorem chart_evalLevel_isLocalEvaluation : IsLocalEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) (c.evalLevel j) :=
  ((hEV.1 T hT c hc).1 j).1

theorem chart_evalLevel_eq_xpow_neg_mul {h : Ω} {C : ℝ} (hC : C ∈ c.lattice) (H : F.valuePow C * h ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j h = F.valuePow (-C) * c.evalLevel j (F.valuePow C * h) :=
  ((hEV.1 T hT c hc).1 j).2.2.1 h C hC H

theorem chart_evalLevel_eq_blockEvaluation {a : Ω} (H : a ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j a = blockEvaluation F (T.stageField F j) (T.generator j) (c.blockData j) a :=
  ((hEV.1 T hT c hc).1 j).2.1 a H

theorem chart_evalLevel_of_mem {b : Ω} (H : b ∈ c.stageRing j) : c.evalLevel j b = b :=
  (chart_evalLevel_isLocalEvaluation c hEV hT hc j).2.1 b H (chart_R_le_succ c _ H)

theorem chart_evalLevel_u (t : Fin (T.blockLen j)) : c.evalLevel j (c.normalizedCoord ⟨j, t⟩) = 0 :=
  (chart_evalLevel_isLocalEvaluation c hEV hT hc j).2.2.1 _ ⟨t, rfl⟩

theorem chart_evalLevel_mem_R {a : Ω} (H : a ∈ c.stageRing (j.val + 1)) : c.evalLevel j a ∈ c.stageRing j :=
  (chart_evalLevel_isLocalEvaluation c hEV hT hc j).1 a H

theorem chart_evalLevel_add_of_mem {a a' : Ω} (H : a ∈ c.stageRing (j.val + 1)) (H' : a' ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j (a + a') = c.evalLevel j a + c.evalLevel j a' :=
  ((chart_evalLevel_isLocalEvaluation c hEV hT hc j).2.2.2.1 a H a' H').1

theorem chart_evalLevel_mul_of_mem {a a' : Ω} (H : a ∈ c.stageRing (j.val + 1)) (H' : a' ∈ c.stageRing (j.val + 1)) :
    c.evalLevel j (a * a') = c.evalLevel j a * c.evalLevel j a' :=
  ((chart_evalLevel_isLocalEvaluation c hEV hT hc j).2.2.2.1 a H a' H').2

theorem chart_evalLevel_neg_of_mem {a : Ω} (H : a ∈ c.stageRing (j.val + 1)) : c.evalLevel j (-a) = -c.evalLevel j a := by
  have h0 : c.evalLevel j 0 = 0 := chart_evalLevel_of_mem c hEV hT hc j (zero_mem _)
  have := chart_evalLevel_add_of_mem c hEV hT hc j H (neg_mem H)
  rw [add_neg_cancel, h0] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

end EvBase

section Ev

variable (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart)
variable (hEV : ChartEvaluationProperties K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) (j : Fin T.numBlocks)
include hF hb hEV hT hc

theorem chart_evalLevel_add {h1 h2 : Ω} (H1 : IsLaurentMultiple c (j.val + 1) h1) (H2 : IsLaurentMultiple c (j.val + 1) h2) :
    c.evalLevel j (h1 + h2) = c.evalLevel j h1 + c.evalLevel j h2 := by
  obtain ⟨C, hC, a1, a2⟩ := IsLaurentMultiple.exists_common_exponent c hF hb H1 H2
  have a12 : F.valuePow C * (h1 + h2) ∈ c.stageRing (j.val + 1) := by rw [mul_add]; exact add_mem a1 a2
  rw [chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a12, chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a1, chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a2,
    mul_add, chart_evalLevel_add_of_mem c hEV hT hc j a1 a2, mul_add]

theorem chart_evalLevel_neg {h : Ω} (H : IsLaurentMultiple c (j.val + 1) h) : c.evalLevel j (-h) = -c.evalLevel j h := by
  obtain ⟨C, hC, a⟩ := H
  have a' : F.valuePow C * -h ∈ c.stageRing (j.val + 1) := by rw [mul_neg]; exact neg_mem a
  rw [chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a', chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a, mul_neg, chart_evalLevel_neg_of_mem c hEV hT hc j a,
    mul_neg]

theorem chart_evalLevel_sub {h1 h2 : Ω} (H1 : IsLaurentMultiple c (j.val + 1) h1) (H2 : IsLaurentMultiple c (j.val + 1) h2) :
    c.evalLevel j (h1 - h2) = c.evalLevel j h1 - c.evalLevel j h2 := by
  rw [sub_eq_add_neg, chart_evalLevel_add c hF hb hEV hT hc j H1 (IsLaurentMultiple.neg c hF hb H2),
    chart_evalLevel_neg c hF hb hEV hT hc j H2, ← sub_eq_add_neg]

theorem chart_evalLevel_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (H : ∀ i ∈ s, IsLaurentMultiple c (j.val + 1) (f i)) :
    c.evalLevel j (∑ i ∈ s, f i) = ∑ i ∈ s, c.evalLevel j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact chart_evalLevel_of_mem c hEV hT hc j (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      chart_evalLevel_add c hF hb hEV hT hc j (H i (Finset.mem_insert_self i s))
        (IsLaurentMultiple.sum c hF hb s f fun k hk => H k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => H k (Finset.mem_insert_of_mem hk)]

theorem chart_evalLevel_mul_left {b h : Ω} (hbR : b ∈ c.stageRing j) (H : IsLaurentMultiple c (j.val + 1) h) :
    c.evalLevel j (b * h) = b * c.evalLevel j h := by
  obtain ⟨C, hC, a⟩ := H
  have a' : F.valuePow C * (b * h) ∈ c.stageRing (j.val + 1) := by
    rw [mul_left_comm]; exact mul_mem (chart_R_le_succ c _ hbR) a
  rw [chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a', chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a, mul_left_comm,
    chart_evalLevel_mul_of_mem c hEV hT hc j (chart_R_le_succ c _ hbR) a, chart_evalLevel_of_mem c hEV hT hc j hbR]
  ring

theorem chart_evalLevel_xpow_mul {h : Ω} {l : ℝ} (hl : l ∈ c.lattice) (H : IsLaurentMultiple c (j.val + 1) h) :
    c.evalLevel j (F.valuePow l * h) = F.valuePow l * c.evalLevel j h := by
  obtain ⟨C, hC, a⟩ := H
  have hCl := sub_mem hC hl
  have a' : F.valuePow (C - l) * (F.valuePow l * h) ∈ c.stageRing (j.val + 1) := by
    rw [xpow_mul_xpow_mul_assoc hF (chart_mem_divisibleValueGroup_of_mem_lat c hb hCl) (chart_mem_divisibleValueGroup_of_mem_lat c hb hl), sub_add_cancel]; exact a
  rw [chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hCl a', chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a,
    xpow_mul_xpow_mul_assoc hF (chart_mem_divisibleValueGroup_of_mem_lat c hb hCl) (chart_mem_divisibleValueGroup_of_mem_lat c hb hl), sub_add_cancel, ← mul_assoc,
    ← xpow_add_of_mem_divisibleValueGroup hF (chart_mem_divisibleValueGroup_of_mem_lat c hb hl) (chart_mem_divisibleValueGroup_of_mem_lat c hb (neg_mem hC))]
  congr 2; ring

theorem chart_isLaurentMultiple_evalLevel {h : Ω} (H : IsLaurentMultiple c (j.val + 1) h) : IsLaurentMultiple c j (c.evalLevel j h) := by
  obtain ⟨C, hC, a⟩ := H
  refine ⟨C, hC, ?_⟩
  rw [chart_evalLevel_eq_xpow_neg_mul c hEV hT hc j hC a, ← mul_assoc, xpow_mul_xpow_neg hF (chart_mem_divisibleValueGroup_of_mem_lat c hb hC), one_mul]
  exact chart_evalLevel_mem_R c hEV hT hc j a

end Ev

end

end Foliation.Curves.Local.NormalModule
