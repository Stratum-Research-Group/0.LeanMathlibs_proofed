import Foliation.AllRanks.Local.Statement.ValuativeDerivations
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.Derivations.BoundedDerivationsThickTower
import Foliation.Curves.Local.Derivations.ChartRingTowerBasics
import Foliation.Curves.Local.Derivations.ChartRingDependence
namespace Foliation.AllRanks.Local.Recentring end Foliation.AllRanks.Local.Recentring

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem _root_.Foliation.AllRanks.Local.Recentring.recentre_a_self (c : TowerChart F T) (p : T.Index) (a₁ : Ω) : (Statement.recentre c p a₁).center p = a₁ := by
  simp [Statement.recentre]

theorem _root_.Foliation.AllRanks.Local.Recentring.recentre_a_ne (c : TowerChart F T) {p q : T.Index} (a₁ : Ω) (hq : q ≠ p) :
    (Statement.recentre c p a₁).center q = c.center q := by
  simp [Statement.recentre, hq]

theorem _root_.Foliation.AllRanks.Local.Recentring.recentre_u_self (c : TowerChart F T) (p : T.Index) (a₁ : Ω) :
    (Statement.recentre c p a₁).normalizedCoord p = c.normalizedCoord p + (c.center p - a₁) / F.valuePow (c.radius p) := by
  unfold TowerChart.normalizedCoord
  rw [Recentring.recentre_a_self]
  show (T.elemAt p - a₁) / F.valuePow (c.radius p) = (T.elemAt p - c.center p) / F.valuePow (c.radius p) + (c.center p - a₁) / F.valuePow (c.radius p)
  rw [← add_div]; ring_nf

theorem _root_.Foliation.AllRanks.Local.Recentring.recentre_u_ne (c : TowerChart F T) {p q : T.Index} (a₁ : Ω) (hq : q ≠ p) :
    (Statement.recentre c p a₁).normalizedCoord q = c.normalizedCoord q := by
  unfold TowerChart.normalizedCoord
  rw [Recentring.recentre_a_ne c a₁ hq]
  rfl

theorem _root_.Foliation.AllRanks.Local.Recentring.R_eq_of_u_sub_mem_R (c c' : TowerChart F T) (hb : c'.toBaseChart = c.toBaseChart)
    (hd : ∀ q : T.Index, c'.normalizedCoord q - c.normalizedCoord q ∈ c.stageRing q.1.val) : ∀ j, c'.stageRing j = c.stageRing j
  | 0 => by
    show c'.toBaseChart.baseRing = c.toBaseChart.baseRing
    rw [hb]
  | j + 1 => by
    have ih := R_eq_of_u_sub_mem_R c c' hb hd j
    by_cases hj : j < T.numBlocks
    · rw [c'.R_succ_of_lt hj, c.R_succ_of_lt hj, ih]
      unfold henselizationIn
      congr 1
      ext H
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hC, hH⟩
        refine ⟨?_, hH⟩
        rintro x (hx | ⟨t, rfl⟩)
        · exact hC (Or.inl hx)
        · have h1 : c'.normalizedCoord ⟨⟨j, hj⟩, t⟩ - c.normalizedCoord ⟨⟨j, hj⟩, t⟩ ∈ c.stageRing j := hd ⟨⟨j, hj⟩, t⟩
          have h2 : c'.normalizedCoord ⟨⟨j, hj⟩, t⟩ ∈ H := hC (Or.inr ⟨t, rfl⟩)
          have h3 := H.sub_mem h2 (hC (Or.inl h1))
          simpa using h3
      · rintro ⟨hC, hH⟩
        refine ⟨?_, hH⟩
        rintro x (hx | ⟨t, rfl⟩)
        · exact hC (Or.inl hx)
        · have h1 : c'.normalizedCoord ⟨⟨j, hj⟩, t⟩ - c.normalizedCoord ⟨⟨j, hj⟩, t⟩ ∈ c.stageRing j := hd ⟨⟨j, hj⟩, t⟩
          have h2 : c.normalizedCoord ⟨⟨j, hj⟩, t⟩ ∈ H := hC (Or.inr ⟨t, rfl⟩)
          have h3 := H.add_mem h2 (hC (Or.inl h1))
          simpa using h3
    · rw [c'.R_succ_of_not_lt hj, c.R_succ_of_not_lt hj, ih]

theorem _root_.Foliation.AllRanks.Local.Recentring.recentre_isChart_same_rings (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.RecentringPreservesChart K F := by
  intro h T hT c hc p a₁ ha₁ hdisc hcase
  have hF : F.IsMonomialFrame := h.2
  have hL7 : ChartRingsRegularHenselisation K F := (allStatements_of_std K F h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpJ : p.1.val ≤ T.numBlocks := p.1.isLt.le
  have hρQ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1

  have hcel1 : ‖(c.center p - a₁) / F.valuePow (c.radius p)‖ < 1 := by
    have h1 : ‖T.elemAt p - c.center p‖ < Real.exp (-c.radius p) := by
      have := (hc.isBlockData p.1 p.2).2.2
      exact (coe_lt_nu_iff' _ _).1 this
    have h2 : ‖T.elemAt p - a₁‖ < Real.exp (-c.radius p) := (coe_lt_nu_iff' _ _).1 hdisc
    have h3 : ‖c.center p - a₁‖ < Real.exp (-c.radius p) := by
      have e : c.center p - a₁ = (T.elemAt p - a₁) + -(T.elemAt p - c.center p) := by ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 ?_)
      rw [norm_neg]; exact h1
    rw [norm_div, norm_xpow_eq_exp_neg hF hρQ]
    exact (div_lt_one (Real.exp_pos _)).2 h3

  have hcelR : (c.center p - a₁) / F.valuePow (c.radius p) ∈ c.stageRing p.1.val := by
    rcases hcase with h0 | hmu
    · rw [h0, sub_self, zero_div]; exact zero_mem _
    · obtain ⟨hne, hγ, he, -, habs⟩ := hmu
      have hγQ := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hγ
      have hγpos : 0 < addValReal ((c.center p - a₁) / F.valuePow (c.radius p)) := by
        unfold addValReal
        have := Real.log_neg (norm_pos_iff.2 hne) hcel1
        linarith
      have hx : F.valuePow (addValReal ((c.center p - a₁) / F.valuePow (c.radius p))) ∈ c.stageRing p.1.val := by
        have := c.R_mono (Nat.zero_le p.1.val) habs
        rwa [abs_of_pos hγpos] at this
      have e : (c.center p - a₁) / F.valuePow (c.radius p) =
          F.valuePow (addValReal ((c.center p - a₁) / F.valuePow (c.radius p))) *
            (F.valuePow (-addValReal ((c.center p - a₁) / F.valuePow (c.radius p))) * ((c.center p - a₁) / F.valuePow (c.radius p))) := by
        rw [← mul_assoc, mul_comm (F.valuePow _) (F.valuePow _), xpow_neg_mul hF hγQ, one_mul]
      rw [e]
      exact Subalgebra.mul_mem _ hx he

  have hd : ∀ q : T.Index, (Statement.recentre c p a₁).normalizedCoord q - c.normalizedCoord q ∈ c.stageRing q.1.val := by
    intro q
    by_cases hq : q = p
    · subst hq
      rw [Recentring.recentre_u_self, add_sub_cancel_left]
      exact hcelR
    · rw [Recentring.recentre_u_ne c a₁ hq, sub_self]
      exact zero_mem _
  have hR : ∀ j, (Statement.recentre c p a₁).stageRing j = c.stageRing j := Recentring.R_eq_of_u_sub_mem_R c (Statement.recentre c p a₁) rfl hd
  have hLam : (Statement.recentre c p a₁).logDerivations = c.logDerivations := by
    unfold TowerChart.logDerivations
    rw [hR]
    rfl
  refine ⟨?_, hR, hLam, rfl, ?_⟩
  ·
    refine ⟨hc.isBaseChart, fun j t => ?_, hc.radius_mem_lattice, fun q => ?_⟩
    · by_cases hq : (⟨j, t⟩ : T.Index) = p
      · subst hq
        have hh := (hc.isBlockData j t).2.1
        refine ⟨?_, hh, ?_⟩
        · have := Recentring.recentre_a_self c ⟨j, t⟩ a₁
          simp only [TowerChart.blockData]
          rw [this]; exact ha₁
        · have := Recentring.recentre_a_self c ⟨j, t⟩ a₁
          simp only [TowerChart.blockData]
          rw [this]; exact hdisc
      · have h1 := hc.isBlockData j t
        have := Recentring.recentre_a_ne c a₁ hq
        simp only [TowerChart.blockData] at h1 ⊢
        rw [this]; exact h1
    · have hRx : ∀ z : Ω, z ∈ c.ringLocalizedMonomial q.1.val → z ∈ (Statement.recentre c p a₁).ringLocalizedMonomial q.1.val := by
        rintro z ⟨n, hn⟩
        refine ⟨n, ?_⟩
        rw [hR]
        exact hn
      apply hRx
      by_cases hq : q = p
      · subst hq
        rw [Recentring.recentre_a_self]

        have hsub : c.center q - a₁ ∈ c.ringLocalizedMonomial q.1.val := by
          have hx0 : F.valuePow (c.radius q) ≠ 0 := hF.valuePow_ne_zero _ hρQ
          have e : F.valuePow (-c.radius q) * (c.center q - a₁) = (c.center q - a₁) / F.valuePow (c.radius q) := by
            rw [xpow_neg hF hρQ, div_eq_mul_inv, mul_comm]
          exact TowerChart.mem_Rx_of_xpow_mul_mem_R hF c hc.isBaseChart (neg_mem (hc.radius_mem_lattice q)) (by rw [e]; exact hcelR)
        obtain ⟨n, hn⟩ := hc.center_mem q
        obtain ⟨m, hm⟩ := hsub
        refine ⟨n + m, ?_⟩
        have e : c.monomialProd ^ (n + m) * a₁ =
            c.monomialProd ^ m * (c.monomialProd ^ n * c.center q) - c.monomialProd ^ n * (c.monomialProd ^ m * (c.center q - a₁)) := by ring
        rw [e]
        exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R _) _) hn)
          (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (c.monomialProd_mem_R _) _) hm)
      · rw [Recentring.recentre_a_ne c a₁ hq]
        exact hc.center_mem q
  ·
    intro V hV s s' hs hs'
    have hdiff : ((s' - s : T.stageField F T.numBlocks) : Ω) = (c.center p - a₁) / F.valuePow (c.radius p) := by
      have hc' : ((s' - s : T.stageField F T.numBlocks) : Ω) = (s' : Ω) - (s : Ω) := rfl
      rw [hc', hs, hs', Recentring.recentre_u_self]
      ring
    have hVs : ((V s' : T.stageField F T.numBlocks) : Ω) - ((V s : T.stageField F T.numBlocks) : Ω) = ((V (s' - s) : T.stageField F T.numBlocks) : Ω) := by
      rw [map_sub]; rfl
    rw [hVs]
    rcases hcase with h0 | hmu
    · have h00 : s' - s = 0 := by
        apply Subtype.ext
        rw [hdiff, h0, sub_self, zero_div]
        rfl
      rw [h00, map_zero]
      exact ⟨zero_mem _, by simp⟩
    · obtain ⟨hne, hγ, he, hei, habs⟩ := hmu
      have hmuJ : c.IsMonomialTimesUnit T.numBlocks (addValReal ((s' - s : T.stageField F T.numBlocks) : Ω)) ((s' - s : T.stageField F T.numBlocks) : Ω) := by
        rw [hdiff]
        exact ⟨hne, hγ, c.R_mono hpJ he, c.R_mono hpJ hei, habs⟩
      obtain ⟨g, hg, hVg⟩ := derivation_apply_eq_mul_of_monoUnit h hc (s' - s) hmuJ V hV
      rw [hVg, hdiff]
      refine ⟨Subalgebra.mul_mem _ (c.R_mono hpJ hcelR) hg, ?_⟩
      have hg1 : ‖g‖ ≤ 1 := (TowerChart.R_subset_normLeOneIn hL7 hT hc le_rfl hg).2
      rw [norm_mul]
      calc ‖(c.center p - a₁) / F.valuePow (c.radius p)‖ * ‖g‖ ≤ ‖(c.center p - a₁) / F.valuePow (c.radius p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hg1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hcel1

end Foliation.AllRanks.Local.GoodLocus
