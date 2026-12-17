import Mathlib
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.CodimOne.Local.SlicingStatements
import Foliation.CodimOne.Local.DerivationIterateContraction

universe u

namespace Foliation.CodimOne.Local

open Curves.Local.Derivations

section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def derivationRestrict (R : Subalgebra k Ω) (L : IntermediateField k Ω) (hRL : ∀ s ∈ R, s ∈ L)
    (θ : Derivation k L L) (hθ : ∀ s : L, (s : Ω) ∈ R → ((θ s : L) : Ω) ∈ R) : Derivation k R R where
  toFun s := ⟨θ ⟨s, hRL _ s.2⟩, hθ _ s.2⟩
  map_add' a b := by
    apply Subtype.ext
    have e : (⟨((a + b : R) : Ω), hRL _ (a + b).2⟩ : L) = ⟨a, hRL _ a.2⟩ + ⟨b, hRL _ b.2⟩ := Subtype.ext rfl
    show ((θ _ : L) : Ω) = ((θ _ : L) : Ω) + ((θ _ : L) : Ω)
    rw [e, map_add]; rfl
  map_smul' c a := by
    apply Subtype.ext
    have e : (⟨((c • a : R) : Ω), hRL _ (c • a).2⟩ : L) = c • (⟨a, hRL _ a.2⟩ : L) := Subtype.ext rfl
    show ((θ _ : L) : Ω) = ((c • (⟨((θ _ : L) : Ω), _⟩ : R) : R) : Ω)
    rw [e, θ.map_smul]; rfl
  map_one_eq_zero' := by
    apply Subtype.ext
    have e : (⟨((1 : R) : Ω), hRL _ (1 : R).2⟩ : L) = 1 := Subtype.ext rfl
    show ((θ _ : L) : Ω) = 0
    rw [e, θ.map_one_eq_zero]; rfl
  leibniz' a b := by
    apply Subtype.ext
    have e : (⟨((a * b : R) : Ω), hRL _ (a * b).2⟩ : L) = ⟨a, hRL _ a.2⟩ * ⟨b, hRL _ b.2⟩ := Subtype.ext rfl
    show ((θ _ : L) : Ω) = _
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; rfl

theorem derivationRestrict_coe (R : Subalgebra k Ω) (L : IntermediateField k Ω) (hRL : ∀ s ∈ R, s ∈ L)
    (θ : Derivation k L L) (hθ : ∀ s : L, (s : Ω) ∈ R → ((θ s : L) : Ω) ∈ R) (s : R) :
    ((derivationRestrict R L hRL θ hθ s : R) : Ω) = ((θ ⟨s, hRL _ s.2⟩ : L) : Ω) := rfl

theorem derivationRestrict_iterate (R : Subalgebra k Ω) (L : IntermediateField k Ω) (hRL : ∀ s ∈ R, s ∈ L)
    (θ : Derivation k L L) (hθ : ∀ s : L, (s : Ω) ∈ R → ((θ s : L) : Ω) ∈ R) (n : ℕ) :
    ∀ (s : L) (hs : (s : Ω) ∈ R),
      (((⇑(derivationRestrict R L hRL θ hθ))^[n] ⟨s, hs⟩ : R) : Ω) = (((⇑θ)^[n] s : L) : Ω) := by
  induction n with
  | zero => intro s hs; rfl
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivationRestrict_coe]
    congr 2
    exact Subtype.ext (ih s hs)

end

section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

theorem value_lt_value_derivation (hStd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (hD1 : ValueGroupAndRankBounds K F) (hL1 : MonomialExpansionFacts K F)
    (hB : TowerFieldsBasicFacts K F) (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hv1 : ∀ a : T.stageField F T.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → V a = 0)
    (hv2 : 0 ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => ((V h : T.stageField F T.numBlocks) : Ω))) :
    ∀ h : T.stageField F T.numBlocks, h ≠ 0 → ‖((V h : T.stageField F T.numBlocks) : Ω)‖ < ‖(h : Ω)‖ := by
  intro h hne
  have hne' : (h : Ω) ≠ 0 := fun e => hne (Subtype.ext e)
  obtain ⟨⟨c0, h'⟩, ⟨hc0, hc0ne, hnu, heq⟩, -⟩ := hL1.2.2.2.2.1 (h : Ω) hne'
  simp only at hc0 hc0ne hnu heq
  have hγ : addValReal (h : Ω) ∈ divisibleValueGroup K := hD1.1 _ hne'
  generalize addValReal (h : Ω) = γ at hγ heq
  have hxL0 : F.valuePow γ ∈ frameFieldAlgClosure F := hB.1 _ hγ
  have hc0L0 : c0 ∈ frameFieldAlgClosure F := hB.2.1 hc0
  have hL0L : ∀ a ∈ frameFieldAlgClosure F, a ∈ T.stageField F T.numBlocks := fun a ha =>
    (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1 ha
  have hmono0 : c0 * F.valuePow γ ≠ 0 := mul_ne_zero hc0ne (hStd.2.valuePow_ne_zero _ hγ)
  have hmonoL0 : c0 * F.valuePow γ ∈ frameFieldAlgClosure F := mul_mem hc0L0 hxL0
  have hh' : h' = (h : Ω) / (c0 * F.valuePow γ) - 1 := by
    rw [eq_sub_iff_add_eq, eq_div_iff hmono0]
    rw [heq]; ring
  have hh'L : h' ∈ T.stageField F T.numBlocks := by
    rw [hh']; exact sub_mem (div_mem h.2 (hL0L _ hmonoL0)) (one_mem _)
  set mL : T.stageField F T.numBlocks := ⟨c0 * F.valuePow γ, hL0L _ hmonoL0⟩ with hmL
  set hL' : T.stageField F T.numBlocks := ⟨h', hh'L⟩ with hhL'
  have hsplit : h = mL * (1 + hL') := Subtype.ext (by
    rw [IntermediateField.coe_mul, IntermediateField.coe_add, IntermediateField.coe_one]
    exact heq)
  have hVm : V mL = 0 := hv1 mL hmonoL0
  have hVh : ((V h : T.stageField F T.numBlocks) : Ω) = (c0 * F.valuePow γ) * ((V hL' : T.stageField F T.numBlocks) : Ω) := by
    rw [hsplit, Derivation.leibniz, hVm, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero, zero_add,
      smul_eq_mul, IntermediateField.coe_mul]
  have hh'1 : ‖h'‖ < 1 := by
    have h1 := (coe_lt_nu_iff' h' 0).1 (by rw [EReal.coe_zero]; exact hnu)
    simpa using h1
  have hVh' : ‖((V hL' : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
    by_cases h0 : hL' = 0
    · rw [h0, map_zero]; simp
    · have hne0 : (hL' : Ω) ≠ 0 := fun e => h0 (Subtype.ext e)
      have h2 := (le_derivationOrderOn_iff' _ _ 0).1 hv2 hL' h0
      rw [zero_add, nu_of_ne hne0, coe_le_nu_iff'] at h2
      have e : Real.exp (-addValReal (hL' : Ω)) = ‖(hL' : Ω)‖ := by
        unfold addValReal; rw [neg_neg, Real.exp_log (norm_pos_iff.2 hne0)]
      rw [e] at h2
      exact h2.trans_lt hh'1
  have hn1 : ‖(1 : Ω) + h'‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hh'1.ne'), norm_one,
      max_eq_left hh'1.le]
  have hhn : ‖(h : Ω)‖ = ‖c0 * F.valuePow γ‖ := by
    conv_lhs => rw [heq]
    rw [norm_mul (c0 * _), hn1, mul_one]
  rw [hVh, norm_mul, hhn]
  calc ‖c0 * F.valuePow γ‖ * ‖((V hL' : T.stageField F T.numBlocks) : Ω)‖ < ‖c0 * F.valuePow γ‖ * 1 :=
        mul_lt_mul_of_pos_left hVh' (norm_pos_iff.2 hmono0)
    _ = ‖c0 * F.valuePow γ‖ := mul_one _

theorem basisDerivation_bounded_of_thickTower (hStd : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) (hThick : T.IsThick F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (hL14 : ChartDerivationsMonomialAndBounded K F) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    ∃ C : ℝ, ∀ s : T.stageField F T.numBlocks, ‖((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω)‖ ≤ C * ‖(s : Ω)‖ := by
  obtain ⟨η0, hη⟩ := exists_real_eta_of_thick hStd hT hThick hc
  have h2 := hL14.2.1 T hT hThick c hc e
  rw [hη] at h2
  refine ⟨Real.exp η0, fun s => ?_⟩
  by_cases hs : s = 0
  · subst hs; simp
  have hs' : (s : Ω) ≠ 0 := fun e => hs (Subtype.ext e)
  have h3 := (le_derivationOrderOn_iff' _ _ _).1 h2 s hs
  rw [nu_of_ne hs', ← EReal.coe_neg, ← EReal.coe_add, coe_le_nu_iff'] at h3
  have e : Real.exp (-(-η0 + addValReal (s : Ω))) = Real.exp η0 * ‖(s : Ω)‖ := by
    unfold addValReal
    rw [show -(-η0 + -Real.log ‖(s : Ω)‖) = η0 + Real.log ‖(s : Ω)‖ by ring, Real.exp_add,
      Real.exp_log (norm_pos_iff.2 hs')]
  rw [e] at h3
  exact h3

theorem basisDerivation_isBasisDerivation (hL10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := ((hL10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem derivationLinearPart_nilpotent : LogDerivationLinearPartNilpotent.{u} := by
  intro k Ω _ _ _ _ K F hStd T hT hThick c hc V hV hv1 hv2 hv3
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, hL1, -, -, -, -, -, -, hL7, -, -, -, -, -, hL10, -, -, -, hL14,
    -, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hStd
  obtain ⟨hOL, -, -, -, -, -, -, hspan, -, hkapR, hres0, -, -⟩ := (hL7 T hT c hc).2 T.numBlocks le_rfl
  have hRL : ∀ s ∈ c.stageRing T.numBlocks, s ∈ T.stageField F T.numBlocks := fun s hs => (hOL hs).1
  have hR1 : ∀ s : c.stageRing T.numBlocks, ‖(s : Ω)‖ ≤ 1 := fun s => (hOL s.2).2
  set D := derivationRestrict (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL V hV.1 with hDdef
  let ι' : c.residueField →+* c.stageRing T.numBlocks :=
    { toFun := fun a => ⟨a, hkapR a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι' : ∀ a : c.residueField, ((ι' a : c.stageRing T.numBlocks) : Ω) = a := fun _ => rfl
  have hκ1 : ∀ a : c.residueField, a ≠ 0 → ‖((ι' a : c.stageRing T.numBlocks) : Ω)‖ = 1 := by
    intro a ha
    rw [hι']
    exact hL1.1 a (hc.isBaseChart.residueField_le a.2) (fun e => ha (Subtype.ext e))
  have hm : ∀ s : c.stageRing T.numBlocks, s ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) ↔ ‖(s : Ω)‖ < 1 := by
    intro s
    constructor
    · intro hs
      exact (hspan s).2 ((Ideal.span_le.2 fun a ha => (hspan a).1 ha) hs)
    · intro hs
      exact Ideal.subset_span hs
  have hres : ∀ h : c.stageRing T.numBlocks, ∃ a : c.residueField, h - ι' a ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := by
    intro h
    obtain ⟨a, ha, hlt⟩ := hres0 h h.2
    exact ⟨⟨a, ha⟩, (hm _).2 hlt⟩
  let X : Fin F.valueRank → c.stageRing T.numBlocks := fun i => ⟨c.monomial i, c.xp_mem_R i T.numBlocks⟩
  let U : T.Index → c.stageRing T.numBlocks := fun p => ⟨c.normalizedCoord p, TowerChart.u_mem_R_length c p⟩
  have hXm : ∀ i, X i ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := fun i =>
    (hm _).2 ((hspan _).2 (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  have hUm : ∀ p, U p ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := fun p =>
    (hm _).2 ((hspan _).2 (Ideal.subset_span (Or.inr ⟨p, p.1.2, rfl⟩)))
  have hG : idealSpanNormLtOne (c.stageRing T.numBlocks) ≤ Ideal.span (Set.range (Sum.elim X U)) := by
    intro s hs
    refine Ideal.span_mono ?_ ((hspan s).1 ((hm s).1 hs))
    rintro s' (⟨i, hi⟩ | ⟨p, -, hp⟩)
    · exact ⟨Sum.inl i, Subtype.ext hi.symm⟩
    · exact ⟨Sum.inr p, Subtype.ext hp.symm⟩
  have hDκ : ∀ a : c.residueField, D (ι' a) = 0 := by
    intro a
    apply Subtype.ext
    rw [hDdef, derivationRestrict_coe, hv1 _ (hB.2.1 (hc.isBaseChart.residueField_le a.2))]
    rfl
  have hDm : ∀ s, D s ∈ idealSpanNormLtOne (c.stageRing T.numBlocks) := fun s => (hm _).2 (hv3 _ s.2)
  have hstr := value_lt_value_derivation hStd hT hD1 hL1 hB V hv1 hv2
  have hstrict : ∀ s : c.stageRing T.numBlocks, s ≠ 0 → ‖((D s : c.stageRing T.numBlocks) : Ω)‖ < ‖(s : Ω)‖ := by
    intro s hs
    rw [hDdef, derivationRestrict_coe]
    exact hstr _ (fun e => hs (Subtype.ext (by simpa using congrArg Subtype.val e)))
  have hDX : ∀ i, D (X i) = 0 := by
    intro i
    apply Subtype.ext
    rw [hDdef, derivationRestrict_coe, hv1 _ (hB.1 _ (hc.isBaseChart.exponent_mem i))]
    rfl
  let θ : T.Index → Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks) := fun p =>
    derivationRestrict (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL (c.basisDerivation (.inr (.inr p))) ((hL10 T hT c hc).2.1 _).1
  have hθX : ∀ p i, θ p (X i) = 0 := by
    intro p i
    apply Subtype.ext
    rw [derivationRestrict_coe, basisDerivation_isBasisDerivation hL10 hT hc _ (.inl i) _ rfl]
    simp
  have hθUs : ∀ p, θ p (U p) = 1 := by
    intro p
    apply Subtype.ext
    rw [derivationRestrict_coe, basisDerivation_isBasisDerivation hL10 hT hc _ (.inr (.inr p)) _ rfl]
    simp
  have hθUo : ∀ p q, p ≠ q → θ p (U q) = 0 := by
    intro p q hpq
    apply Subtype.ext
    rw [derivationRestrict_coe, basisDerivation_isBasisDerivation hL10 hT hc _ (.inr (.inr q)) _ rfl]
    simp [hpq]
  have hθb : ∀ p, ∃ C : ℝ, ∀ s : c.stageRing T.numBlocks, ‖((θ p s : c.stageRing T.numBlocks) : Ω)‖ ≤ C * ‖(s : Ω)‖ := by
    intro p
    obtain ⟨C, hC⟩ := basisDerivation_bounded_of_thickTower hStd hT hThick hc hL14 (.inr (.inr p))
    exact ⟨C, fun s => by rw [derivationRestrict_coe]; exact hC _⟩
  obtain ⟨n, hn⟩ := exists_derivation_iterate_maps_into_sq ι' hκ1 hR1 (idealSpanNormLtOne (c.stageRing T.numBlocks)) hm hres X U hXm hUm hG D hDκ hDm hstrict
    hDX θ hθX hθUs hθUo hθb
  refine ⟨n, fun s hs => ⟨(⇑D)^[n] ⟨s, hs.1⟩, ?_, hn _⟩⟩
  rw [hDdef, derivationRestrict_iterate]

end

end Foliation.CodimOne.Local
