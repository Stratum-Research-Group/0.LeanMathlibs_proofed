import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.FrameTowerBasics
import Foliation.Curves.Local.Derivations.MonomialIndependence

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat (hF : F.IsMonomialFrame) {b : BaseChart F} (hb : b.IsBaseChart) {γ : ℝ} (hγ : γ ∈ b.lattice) :
    ∃ e : Fin F.valueRank → ℤ, F.valuePow γ = ∏ i, b.monomial i ^ e i := by
  classical
  obtain ⟨e, rfl⟩ : ∃ e : Fin F.valueRank → ℤ, ∑ i, e i • b.exponent i = γ := by
    unfold lattice at hγ
    induction hγ using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨Pi.single i 1, ?_⟩
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨n', rfl⟩ := hy
      exact ⟨n + n', by rw [← Finset.sum_add_distrib]; simp [add_smul]⟩
    | neg x _ hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨-n, by rw [← Finset.sum_neg_distrib]; simp [neg_smul]⟩
  refine ⟨e, ?_⟩
  simp_rw [zsmul_eq_mul]
  rw [xpow_sum hF _ _ fun i _ => intCast_mul_mem_divisibleValueGroup (hb.exponent_mem i) (e i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [xpow_intCast_mul hF (hb.exponent_mem i)]; rfl

namespace TowerChart

variable (c : TowerChart F T)

theorem R_zero : c.stageRing 0 = c.toBaseChart.baseRing := rfl

theorem R_succ_of_lt {j : ℕ} (hj : j < T.numBlocks) :
    c.stageRing (j + 1) = henselizationIn k ((c.stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, hj⟩, t⟩)) := by
  rw [stageRing, dif_pos hj]

theorem R_succ_of_not_lt {j : ℕ} (hj : ¬ j < T.numBlocks) : c.stageRing (j + 1) = c.stageRing j := by
  rw [stageRing, dif_neg hj]

theorem R_fin_succ (j : Fin T.numBlocks) :
    c.stageRing (j.val + 1) = henselizationIn k ((c.stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨j, t⟩)) :=
  c.R_succ_of_lt j.isLt

theorem R_le_succ' (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  by_cases hj : j < T.numBlocks
  · rw [c.R_succ_of_lt hj]; exact fun x hx => subset_henselizationIn' _ (Or.inl hx)
  · rw [c.R_succ_of_not_lt hj]

theorem R_mono : Monotone c.stageRing := monotone_nat_of_le_succ c.R_le_succ'

theorem kap_subset_R (j : ℕ) : (c.residueField : Set Ω) ⊆ c.stageRing j := fun x hx =>
  c.R_mono (Nat.zero_le j) (subset_henselizationIn' ((c.residueField : Set Ω) ∪ Set.range c.toBaseChart.monomial) (Or.inl hx))

theorem xp_mem_R (i : Fin F.valueRank) (j : ℕ) : c.monomial i ∈ c.stageRing j :=
  c.R_mono (Nat.zero_le j) (subset_henselizationIn' ((c.residueField : Set Ω) ∪ Set.range c.toBaseChart.monomial)
    (Or.inr ⟨i, rfl⟩))

theorem u_mem_R (p : T.Index) {j : ℕ} (hj : p.1.val < j) : c.normalizedCoord p ∈ c.stageRing j := by
  refine c.R_mono hj ?_
  rw [c.R_fin_succ p.1]
  exact subset_henselizationIn' _ (Or.inr ⟨p.2, rfl⟩)

theorem monomialProd_mem_R (j : ℕ) : c.monomialProd ∈ c.stageRing j :=
  Subalgebra.prod_mem _ fun i _ => c.xp_mem_R i j

theorem xp_ne_zero (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) (i : Fin F.valueRank) : c.monomial i ≠ 0 :=
  hF.valuePow_ne_zero _ (hb.exponent_mem i)

theorem monomialProd_ne_zero (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) : c.monomialProd ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => c.xp_ne_zero hF hb i

theorem norm_xp_lt (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) (i : Fin F.valueRank) : ‖c.monomial i‖ < 1 := by
  have hv := hF.addValReal_valuePow _ (hb.exponent_mem i)
  have hpos := hb.exponent_pos i
  have hne := c.xp_ne_zero hF hb i
  unfold addValReal at hv
  change ‖F.valuePow (c.exponent i)‖ < 1
  have h0 : 0 < ‖F.valuePow (c.exponent i)‖ := norm_pos_iff.mpr hne
  have : Real.log ‖F.valuePow (c.exponent i)‖ < 0 := by linarith
  exact (Real.log_neg_iff h0).mp this

theorem exists_mul_xpow_eq_monomialProd_pow (hF : F.IsMonomialFrame) (hb : c.toBaseChart.IsBaseChart) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    ∃ (N : ℕ) (P : Ω), (∀ j, P ∈ c.stageRing j) ∧ P * F.valuePow γ = c.monomialProd ^ N := by
  obtain ⟨e, he⟩ := BaseChart.xpow_eq_prod_xp_zpow_of_mem_Lat hF hb hγ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, e i ≤ N := by
    refine ⟨(Finset.univ.sup fun i => (e i).toNat), fun i => ?_⟩
    have : (e i).toNat ≤ Finset.univ.sup fun i => (e i).toNat :=
      Finset.le_sup (f := fun i => (e i).toNat) (Finset.mem_univ i)
    omega
  refine ⟨N, ∏ i, c.monomial i ^ (N - e i).toNat, fun j => Subalgebra.prod_mem _ fun i _ =>
    Subalgebra.pow_mem _ (c.xp_mem_R i j) _, ?_⟩
  rw [he, ← Finset.prod_mul_distrib, monomialProd, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne := c.xp_ne_zero hF hb i
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hne]
  congr 1
  have := hN i
  omega

section L7
variable {c} (hL7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ T.numBlocks)
include hL7 hT hc hj

theorem R_subset_normLeOneIn : (c.stageRing j : Set Ω) ⊆ normLeOneIn (T.stageField F j) := by
  obtain ⟨h1, -⟩ := (hL7 T hT c hc).2 j hj; exact h1

theorem R_isDominatedHenselianSubring : IsDominatedHenselianSubring (c.stageRing j) := by
  obtain ⟨-, h2, -⟩ := (hL7 T hT c hc).2 j hj; exact h2

theorem R_isHenselizationOf_adjoin : IsHenselizationOf (Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
    {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v})) (c.stageRing j) := by
  obtain ⟨-, -, h3, -⟩ := (hL7 T hT c hc).2 j hj; exact h3

theorem R_isNoetherianRing : IsNoetherianRing (c.stageRing j) := by
  obtain ⟨-, -, -, h4, -⟩ := (hL7 T hT c hc).2 j hj; exact h4

theorem R_isLocalRing : IsLocalRing (c.stageRing j) := by
  obtain ⟨-, -, -, -, h5, -⟩ := (hL7 T hT c hc).2 j hj; exact h5

theorem R_isIntegrallyClosed : IsIntegrallyClosed (c.stageRing j) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := (hL7 T hT c hc).2 j hj; exact h7

theorem R_norm_lt_one_iff_mem_span : ∀ s : c.stageRing j, ‖(s : Ω)‖ < 1 ↔ s ∈ Ideal.span {s' : c.stageRing j | (∃ i, (s' : Ω) = c.monomial i) ∨
    ∃ p : T.Index, p.1.val < j ∧ (s' : Ω) = c.normalizedCoord p} := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := (hL7 T hT c hc).2 j hj; exact h8

theorem R_exists_kap_norm_sub_lt_one : ∀ h ∈ c.stageRing j, ∃ κ ∈ c.residueField, ‖h - κ‖ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := (hL7 T hT c hc).2 j hj; exact h11

theorem L_isAlgebraic_R : ∀ a ∈ T.stageField F j, IsAlgebraic (c.stageRing j) a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := (hL7 T hT c hc).2 j hj; exact h12

end L7

end TowerChart

end Foliation.Curves.Local.Derivations
