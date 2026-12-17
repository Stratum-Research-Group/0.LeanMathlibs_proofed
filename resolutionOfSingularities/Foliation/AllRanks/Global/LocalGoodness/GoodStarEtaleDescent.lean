import Foliation.AllRanks.Global.LocalGoodness.TsharpLocallyFreeOfEtale
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionStatement
import Foliation.AllRanks.Global.LocalGoodness.LogTangentGenericRank
import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens
import Foliation.AllRanks.Global.LocalGoodness.GoodStarLocal
import Foliation.AllRanks.Global.InvariantIdeals.LatticeUnderFiniteExtension
import Foliation.AllRanks.Global.InvariantIdeals.EtaleBaseChangeGoodCoverProof

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.LocalGoodness

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

attribute [local instance] algebraAway

theorem derivationSpan_eq_span (R : Subalgebra k E) (S : Set (Derivation k E E)) :
    derivationSpan (R : Set E) S = (Submodule.span R S : Set (Derivation k E E)) := by
  ext θ
  constructor
  · rintro ⟨n, c, δ, hc, hδ, rfl⟩
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have : c i • δ i = (⟨c i, hc i⟩ : R) • δ i := by rw [Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hδ i))
  · intro hθ
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hθ
    refine ⟨n, fun i => (f i : E), fun i => (g i : Derivation k E E), fun i => (f i).2, fun i => (g i).2, ?_⟩
    rw [← hfg]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Subalgebra.smul_def]

theorem span_subset_span_of_le {R R' : Subalgebra k E} (hR : R ≤ R') (S : Set (Derivation k E E)) :
    (Submodule.span R S : Set (Derivation k E E)) ⊆ Submodule.span R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have : r • x = (⟨r, hR r.2⟩ : R') • x := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ hx

theorem span_subset_span_field (R : Subalgebra k E) (S : Set (Derivation k E E)) :
    (Submodule.span R S : Set (Derivation k E E)) ⊆ Submodule.span E S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def]
    exact Submodule.smul_mem _ _ hx

def valuationSubalgebra (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → μ (algebraMap k K' c) = 0) : Subalgebra k E where
  carrier := valuationRingIn K' μ
  mul_mem' := fun ha hb => valuationRingIn_mul K' μ ha hb
  add_mem' := fun ha hb => valuationRingIn_add K' μ ha hb
  algebraMap_mem' c := by
    refine ⟨K'.algebraMap_mem c, ?_⟩
    by_cases hc : c = 0
    · have e : (⟨algebraMap k E c, K'.algebraMap_mem c⟩ : K') = 0 := Subtype.ext (by simp [hc])
      rw [e, AddValuation.map_zero]
      exact le_top
    · have e : (⟨algebraMap k E c, K'.algebraMap_mem c⟩ : K') = algebraMap k K' c := rfl
      rw [e, hk c hc]

theorem nsmul_pos_withTop {n : ℕ} (hn : 0 < n) {t : WithTop ℤ} (ht : 0 < t) : 0 < n • t := by
  induction t using WithTop.recTopCoe with
  | top =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [succ_nsmul, WithTop.add_top]
    exact ht
  | coe z =>
    rw [← WithTop.coe_nsmul]
    exact WithTop.coe_lt_coe.2 (nsmul_pos (WithTop.coe_lt_coe.1 ht) hn.ne')

theorem nonneg_of_nsmul_nonneg_withTop {n : ℕ} (hn : 0 < n) {t : WithTop ℤ} (ht : 0 ≤ n • t) : 0 ≤ t := by
  induction t using WithTop.recTopCoe with
  | top => exact le_top
  | coe z =>
    rw [← WithTop.coe_nsmul] at ht
    have h1 : (0 : ℤ) ≤ n • z := WithTop.coe_le_coe.1 ht
    refine WithTop.coe_le_coe.2 ?_
    by_contra hz
    push Not at hz
    have : n • z < 0 := by
      rw [nsmul_eq_mul]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) hz
    exact absurd h1 (not_le.2 this)

theorem valuativeCondition_of_etaleCover_of_extendsAlongEtale [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (hEV : DivisorialValuationExtendsAlongEtale k E)
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    [Module.Finite K F] (C Cc : Subalgebra k E) (P : Set E) (hC : C.FG) (hKC : K ≤ fractionFieldIn C) (hP : P ⊆ C)
    (hCc : IsIntegrallyClosed Cc) (het : IsEtaleOver C Cc)
    (hproj : Module.Projective Cc (foliationLogDerivations K F Cc P)) (hpg2 : LatticesInValuationSpans K F Cc P)
    (μ : AddValuation (fractionFieldIn C) (WithTop ℤ)) (hμ : IsDivisorialCenteredOver (fractionFieldIn C) C P μ)
    (hQ : ∃ Q : Ideal Cc, Q.IsPrime ∧
      ∀ a ∈ C, ((∃ ha : a ∈ Cc, (⟨a, ha⟩ : Cc) ∈ Q) ↔ a ∈ valuationMaximalIdealIn (fractionFieldIn C) μ)) :
    foliationValuationLattice K F (fractionFieldIn C) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (foliationLogDerivationExtensions K F C P) := by
  classical
  obtain ⟨Q, hQp, hQ⟩ := hQ
  obtain ⟨h, he⟩ := het
  obtain ⟨g, hgQ, hfree, hfin⟩ := tsharp_free_away_of_isEtaleOver K hK F C Cc P hC hKC hP ⟨h, he⟩ hproj Q hQp
  have hgC : (g : E) ∈ C := g.2
  have hgM : (g : E) ∉ valuationMaximalIdealIn (fractionFieldIn C) μ := fun hm => by
    obtain ⟨ha, hq⟩ := (hQ _ hgC).2 hm
    exact hgQ ha hq
  obtain ⟨hgK1, hμg0⟩ := hμ.2.1 _ hgC
  have hμg : μ ⟨g, hgK1⟩ = 0 := le_antisymm (not_lt.1 fun hlt => hgM ⟨hgK1, hlt⟩) hμg0
  have hg0 : (g : E) ≠ 0 := by
    intro h0
    have : (⟨(g : E), hgK1⟩ : fractionFieldIn C) = 0 := Subtype.ext h0
    rw [this, AddValuation.map_zero] at hμg
    exact WithTop.top_ne_zero hμg
  obtain ⟨ν, hνdiv, hνCc, e, he0, hνμ⟩ := hEV inferInstance inferInstance inferInstance C Cc hC hCc h he
    (fun x => (isIntegral_of_isAlgebraic_of_le K (fractionFieldIn C) hK hKC x).isAlgebraic) μ hμ.1
    hμ.2.1 Q hQp hQ
  have h12 : fractionFieldIn C ≤ fractionFieldIn Cc := fractionFieldIn_le_of_le h
  have hνval : ∀ (x : E) (hx1 : x ∈ fractionFieldIn C), ν ⟨x, h12 hx1⟩ = e • μ ⟨x, hx1⟩ := fun x hx1 => hνμ ⟨x, hx1⟩
  have hνg : ν ⟨g, h12 hgK1⟩ = 0 := by rw [hνval (g : E) hgK1, hμg, smul_zero]
  have hL0 := (lmu_finiteExtension k E K hK F (fractionFieldIn C) (fractionFieldIn Cc) hKC h12 μ ν hμ.1 hνdiv ⟨e, he0, hνμ⟩).2
  have hνc : IsDivisorialCenteredOver (fractionFieldIn Cc) Cc P ν := by
    refine ⟨hνdiv, hνCc, fun x hx => ?_⟩
    obtain ⟨hx1, hpos⟩ := hμ.2.2 x hx
    refine ⟨h12 hx1, ?_⟩
    rw [hνval x hx1]
    exact nsmul_pos_withTop he0 hpos

  set D := awayIn C (g : E) with hD
  have hDfg : D.FG := awayIn_fg C hC _
  have hKD : K ≤ fractionFieldIn D := le_fractionFieldIn_awayIn K hKC hgC
  have hfrD : fractionFieldIn D = fractionFieldIn C := fractionFieldIn_awayIn C hgC
  have hPD : P ⊆ D := fun x hx => KummerCharts.le_awayIn C (g : E) (hP hx)
  haveI := hfree
  haveI := hfin
  let eD := restrictLinearEquiv K hK F D P hKD
  let b := (Module.Free.chooseBasis D (foliationLogDerivations K F D P)).map eD.symm
  let bE : Module.Free.ChooseBasisIndex D (foliationLogDerivations K F D P) → Derivation k E E := fun j => (b j : Derivation k E E)
  have hbT : ∀ j, bE j ∈ foliationLogDerivationExtensions K F D P := fun j => (b j).2
  have hTD : ∀ δ ∈ foliationLogDerivationExtensions K F D P, δ ∈ Submodule.span D (Set.range bE) := by
    intro δ hδ
    have h1 := b.mem_span (⟨δ, hδ⟩ : logDerivationExtensionSubmodule K F D P)
    have h2 := Submodule.mem_map_of_mem (f := (logDerivationExtensionSubmodule K F D P).subtype) h1
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact h2

  let Oν := valuationSubalgebra (fractionFieldIn Cc) ν hνdiv.1
  let Oμ := valuationSubalgebra (fractionFieldIn C) μ hμ.1.1
  have hgiν : (g : E)⁻¹ ∈ Oν := by
    refine ⟨(fractionFieldIn Cc).inv_mem (h12 hgK1), ?_⟩
    have : (⟨(g : E)⁻¹, (fractionFieldIn Cc).inv_mem (h12 hgK1)⟩ : fractionFieldIn Cc) = (⟨g, h12 hgK1⟩ : fractionFieldIn Cc)⁻¹ := rfl
    rw [this, AddValuation.map_inv, hνg, neg_zero]
  have hCcO : Cc ≤ Oν := fun x hx => hνCc x hx
  have hDO : D ≤ Oν := Algebra.adjoin_le (Set.union_subset (fun x hx => hνCc x (h hx))
    (Set.singleton_subset_iff.2 hgiν))

  obtain ⟨φ, hφli, hφ⟩ := extendedFoliation_inter_derivationsPreserving K (fractionFieldIn C) hK hKC F
  have hVLD : ∀ η : Derivation k E E, η ∈ extendedFoliation K F → η ∈ derivationsPreserving (fractionFieldIn C) → η ∈ fracPreservingSubmodule K F D := by
    intro η h1 h2
    refine ⟨h1, ?_⟩
    rw [hfrD]; exact h2
  have hbVL : ∀ j, bE j ∈ extendedFoliation K F ∧ bE j ∈ derivationsPreserving (fractionFieldIn C) := by
    intro j
    obtain ⟨h1, h2, -⟩ := (mem_foliationLogDerivationExtensions_iff K F D P (bE j)).1 (hbT j)
    refine ⟨h1, fun x hx => ?_⟩
    rw [← hfrD] at hx ⊢
    exact der_mem_fractionFieldIn D (bE j) h2 hx
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex D (foliationLogDerivations K F D P)) = Module.finrank K F := by
    rw [← Module.finrank_eq_card_basis b, eD.finrank_eq, finrank_tsharp K F hK D hDfg hKD hPD]
  have hspan : Submodule.span E (Set.range bE) = Submodule.span E (Set.range φ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, -, hc⟩ := (hφ (bE j)).1 (hbVL j)
      rw [hc]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hφi : φ i ∈ extendedFoliation K F ∧ φ i ∈ derivationsPreserving (fractionFieldIn C) := (hφ (φ i)).2
        ⟨fun j => if j = i then 1 else 0, fun j => by by_cases hj : j = i <;> simp [hj], by simp⟩
      obtain ⟨s, -, hs0, hsφ⟩ := exists_smul_mem_foliationLogDerivationExtensions K F D hDfg hPD (hVLD _ hφi.1 hφi.2)
      have h1 : s • φ i ∈ Submodule.span E (Set.range bE) := span_subset_span_field D _ (hTD _ hsφ)
      have h2 := Submodule.smul_mem _ s⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hs0, one_smul] at h2
  have hli : LinearIndependent E bE := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, finrank_span_eq_card hφli, Fintype.card_fin, hcard]

  intro θ hθ
  have hθ2 : θ ∈ foliationValuationLattice K F (fractionFieldIn Cc) ν := by
    rw [← hL0] at hθ; exact hθ.1
  have hθO : θ ∈ derivationSpan (valuationRingIn (fractionFieldIn Cc) ν) (foliationLogDerivationExtensions K F Cc P) := hpg2 ν hνc hθ2
  have hstep := foliationLogDerivationExtensions_etale_eq_span K hK F C Cc P hC hKC hP ⟨h, he⟩
  have hTC : foliationLogDerivationExtensions K F C P ⊆ Submodule.span Oν (Set.range bE) := fun δ hδ =>
    span_subset_span_of_le hDO _ (hTD δ (foliationLogDerivationExtensions_subset_awayIn K F C hgC hg0 hP hδ))
  have hTCc : foliationLogDerivationExtensions K F Cc P ⊆ Submodule.span Oν (Set.range bE) := by
    intro δ hδ
    rw [hstep, derivationSpan_eq_span Cc] at hδ
    have h1 := span_subset_span_of_le hCcO _ hδ
    exact (Submodule.span_le.2 hTC) h1
  have hθspan : θ ∈ Submodule.span Oν (Set.range bE) := by
    have h1 : θ ∈ (Submodule.span Oν (foliationLogDerivationExtensions K F Cc P) : Set (Derivation k E E)) := by
      rw [← derivationSpan_eq_span]; exact hθO
    exact (Submodule.span_le.2 hTCc) h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Oν).1 hθspan

  have hθVL : θ ∈ fracPreservingSubmodule K F D := hVLD θ hθ.1 hθ.2.1
  obtain ⟨s, hsD, hs0, hsθ⟩ := exists_smul_mem_foliationLogDerivationExtensions K F D hDfg hPD hθVL
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 (hTD _ hsθ)
  have hcoef : ∀ j, (c j : E) = (t j : E) / s := by
    have hsum : ∑ j, ((c j : E) - (t j : E) / s) • bE j = 0 := by
      have e1 : ∑ j, (c j : E) • bE j = θ := by
        rw [← hc]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [Subalgebra.smul_def]
      have e2 : ∑ j, ((t j : E) / s) • bE j = θ := by
        have : ∑ j, (t j : E) • bE j = s • θ := by
          rw [← ht]; refine Finset.sum_congr rfl (fun j _ => ?_); rw [Subalgebra.smul_def]
        have h3 := congrArg (fun x => s⁻¹ • x) this
        simp only [Finset.smul_sum, smul_smul] at h3
        rw [inv_mul_cancel₀ hs0, one_smul] at h3
        rw [← h3]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [div_eq_inv_mul]
      simp only [sub_smul, Finset.sum_sub_distrib, e1, e2, sub_self]
    intro j
    have := (Fintype.linearIndependent_iff.1 hli) _ hsum j
    exact sub_eq_zero.1 this
  have hcK1 : ∀ j, (c j : E) ∈ fractionFieldIn C := by
    intro j
    rw [hcoef j, ← hfrD]
    exact div_mem (IntermediateField.subset_adjoin k _ (t j).2) (IntermediateField.subset_adjoin k _ hsD)
  have hcμ : ∀ j, (c j : E) ∈ Oμ := by
    intro j
    refine ⟨hcK1 j, ?_⟩
    obtain ⟨hK2, hν0⟩ := (c j).2
    have e1 : ν ⟨(c j : E), hK2⟩ = e • μ ⟨(c j : E), hcK1 j⟩ := hνval _ (hcK1 j)
    rw [e1] at hν0
    exact nonneg_of_nsmul_nonneg_withTop he0 hν0
  have hθD : θ ∈ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (foliationLogDerivationExtensions K F D P) := by
    show θ ∈ derivationSpan (Oμ : Set E) (foliationLogDerivationExtensions K F D P)
    rw [derivationSpan_eq_span]
    rw [← hc]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    have : c j • bE j = (⟨(c j : E), hcμ j⟩ : Oμ) • bE j := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hbT j))

  have hgiμ : (g : E)⁻¹ ∈ Oμ := by
    refine ⟨(fractionFieldIn C).inv_mem hgK1, ?_⟩
    have : (⟨(g : E)⁻¹, (fractionFieldIn C).inv_mem hgK1⟩ : fractionFieldIn C) = (⟨g, hgK1⟩ : fractionFieldIn C)⁻¹ := rfl
    rw [this, AddValuation.map_inv, hμg, neg_zero]
  refine derivationSpan_subset_of_mul (fun x hx y hy => valuationRingIn_mul _ μ hx hy) (fun δ hδ => ?_) hθD
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_foliationLogDerivationExtensions K F C hC hgC hg0 hP hδ
  refine ⟨((g : E)⁻¹) ^ N, Oμ.pow_mem hgiμ N, (g : E) ^ N • δ, hN, ?_⟩
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hg0, one_pow, one_smul]

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem goodStarEtaleDescent_of_divisorialValuationExtendsAlongEtale (hEV : DivisorialValuationExtendsAlongEtale k E) : GoodStarEtaleDescent K F X π := by
  intro hS V _ N C' Cc hadm hCc het
  obtain ⟨hc, hK, hfg, hle, hKC, hPA⟩ := admissibleCover_properties hS N hadm
  haveI : IsAlgClosed k := hS.1
  haveI : IsAlgClosed E := hS.2.2.1
  have hPC := hPA.trans hle
  haveI : Module.Finite K F := Module.Finite.iff_fg.2 hS.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨foliationLogDerivationExtensions_etale_eq_span K hK F C' Cc _ hfg hKC hPC het, fun hproj hpg2 => ⟨fun Q hQ => ?_, fun μ hμ hQ => ?_⟩⟩
  · exact tsharp_free_away_of_isEtaleOver K hK F C' Cc _ hfg hKC hPC het hproj Q hQ
  · exact valuativeCondition_of_etaleCover_of_extendsAlongEtale hEV K hK F C' Cc _ hfg hKC hPC hCc het hproj hpg2 μ hμ hQ

end Foliation.AllRanks.Global.LocalGoodness
