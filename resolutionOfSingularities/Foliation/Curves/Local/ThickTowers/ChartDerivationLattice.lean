import Foliation.Curves.Local.ThickTowers.ChartFacts
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.NegLogNormBasic
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
import Foliation.Curves.Local.ThickTowers.CompanionMatrix

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

section Basic
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F)
include hT hc hCF

theorem mem_L_and_norm_le_one_of_mem_R {j : ℕ} (hj : j ≤ T.numBlocks) {z : Ω} (hz : z ∈ c.stageRing j) : z ∈ T.stageField F j ∧ ‖z‖ ≤ 1 :=
  ((hCF.truncations_regularLocal T hT c hc).2 j hj).1 hz

theorem mem_R_top_of_mem_R_of_le {j : ℕ} (hj : j ≤ T.numBlocks) {z : Ω} (hz : z ∈ c.stageRing j) : z ∈ c.stageRing T.numBlocks := by
  have h := (hCF.eval_dynamic.1 T hT c hc).2 j hj
  have : z ∈ (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j := by rw [h]; exact hz
  exact this.1

theorem mem_R_of_mem_adjoin_generators {j : ℕ} (hj : j ≤ T.numBlocks) {z : Ω}
    (hz : z ∈ Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
          {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v})) : z ∈ c.stageRing j :=
  ((hCF.truncations_regularLocal T hT c hc).2 j hj).2.2.1.1 hz

theorem mem_R_of_mem_kap {j : ℕ} (hj : j ≤ T.numBlocks) {z : Ω} (hz : z ∈ c.residueField) : z ∈ c.stageRing j :=
  mem_R_of_mem_adjoin_generators hT hc hCF hj (Algebra.subset_adjoin (Or.inl (Or.inl hz)))

theorem xp_mem_R_of_le {j : ℕ} (hj : j ≤ T.numBlocks) (i : Fin F.valueRank) : c.monomial i ∈ c.stageRing j :=
  mem_R_of_mem_adjoin_generators hT hc hCF hj (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))

theorem u_mem_R_top (p : T.Index) : c.normalizedCoord p ∈ c.stageRing T.numBlocks :=
  mem_R_of_mem_adjoin_generators hT hc hCF le_rfl (Algebra.subset_adjoin (Or.inr ⟨p, p.1.isLt, rfl⟩))

theorem mem_L_top_of_mem_R_top {z : Ω} (hz : z ∈ c.stageRing T.numBlocks) : z ∈ T.stageField F T.numBlocks := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl hz).1

theorem inv_mem_R_top_of_norm_eq_one {z : Ω} (hz : z ∈ c.stageRing T.numBlocks) (h1 : ‖z‖ = 1) : z⁻¹ ∈ c.stageRing T.numBlocks :=
  ((hCF.truncations_regularLocal T hT c hc).2 T.numBlocks le_rfl).2.1.1.2 z hz h1

theorem mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero {z : Ω} (hz : z ∈ normLtOneInSubalgebra (c.stageRing 0)) : z ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) :=
  ⟨mem_R_top_of_mem_R_of_le hT hc hCF (Nat.zero_le _) hz.1, hz.2⟩

end Basic

section Norms
variable {c : TowerChart F T} (hc : c.IsTowerChart) (hF : F.IsMonomialFrame)
include hc hF

theorem norm_xp_lt_one (i : Fin F.valueRank) : ‖c.monomial i‖ < 1 := by
  have hv := hF.addValReal_valuePow _ (hc.isBaseChart.exponent_mem i)
  have hne := hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)
  have hpos := hc.isBaseChart.exponent_pos i
  unfold addValReal at hv
  have hp : 0 < ‖F.valuePow (c.exponent i)‖ := norm_pos_iff.mpr hne
  have hl : Real.log ‖F.valuePow (c.exponent i)‖ < 0 := by linarith
  exact (Real.log_neg_iff hp).mp hl

theorem norm_u_lt_one_of_isChart (p : T.Index) : ‖c.normalizedCoord p‖ < 1 := by
  obtain ⟨-, hrho, hlt⟩ := hc.isBlockData p.1 p.2
  have h1 : ‖T.generator p.1 p.2 - c.center p‖ < Real.exp (-c.radius p) := (coe_lt_nu_iff' _ _).mp hlt
  have hrho' : c.radius p ∈ divisibleValueGroup K := hrho
  have hx : ‖F.valuePow (c.radius p)‖ = Real.exp (-c.radius p) := by
    have hv := hF.addValReal_valuePow _ hrho'
    have hne := hF.valuePow_ne_zero _ hrho'
    unfold addValReal at hv
    have hl : Real.log ‖F.valuePow (c.radius p)‖ = -c.radius p := by linarith
    rw [← hl, Real.exp_log (norm_pos_iff.mpr hne)]
  rw [TowerChart.normalizedCoord, norm_div, hx, div_lt_one (Real.exp_pos _)]
  exact h1

end Norms

section Coeff
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
include hT hc hCF hB hB

theorem coord_mem_L_top (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField F T.numBlocks := by
  have h0J : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := ((hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1)
  rcases e with i | j | p
  · exact h0J (hB.1 _ (hc.isBaseChart.exponent_mem i))
  · apply h0J
    apply Derivations.le_relAlgClosure
    exact IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  · exact (hB.2.2.2.2 T hT c hc p).2.2

noncomputable def coordInLTop (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : T.stageField F T.numBlocks := ⟨c.coord e, coord_mem_L_top hT hc hCF hB e⟩

noncomputable def basisNormalizer (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : T.stageField F T.numBlocks :=
  if e.isLeft then coordInLTop hT hc hCF hB e else 1

noncomputable def basisCoeff (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    T.stageField F T.numBlocks :=
  θ (coordInLTop hT hc hCF hB e) / basisNormalizer hT hc hCF hB e

theorem add_mem_lam {V W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ c.logDerivations) (hW : W ∈ c.logDerivations) :
    V + W ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · simp only [Derivation.add_apply, IntermediateField.coe_add]
    exact add_mem (hV.1 s hs) (hW.1 s hs)
  · obtain ⟨g1, hg1, e1⟩ := hV.2 i s hs
    obtain ⟨g2, hg2, e2⟩ := hW.2 i s hs
    refine ⟨g1 + g2, add_mem hg1 hg2, ?_⟩
    simp only [Derivation.add_apply, IntermediateField.coe_add, e1, e2]; ring

theorem smul_mem_lam {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ c.logDerivations) (z : T.stageField F T.numBlocks)
    (hz : (z : Ω) ∈ c.stageRing T.numBlocks) : z • V ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
    exact mul_mem hz (hV.1 s hs)
  · obtain ⟨g1, hg1, e1⟩ := hV.2 i s hs
    refine ⟨z * g1, mul_mem hz hg1, ?_⟩
    simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, e1]; ring

theorem zero_mem_lam : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ c.logDerivations := by
  refine ⟨fun s _ => ?_, fun i s _ => ⟨0, zero_mem _, ?_⟩⟩
  · simp
  · simp

variable (hF : F.IsMonomialFrame)
include hF

theorem basisNormalizer_ne_zero (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : basisNormalizer hT hc hCF hB e ≠ 0 := by
  rcases e with i | j | p
  · intro h
    have h' : ((basisNormalizer hT hc hCF hB (.inl i) : T.stageField F T.numBlocks) : Ω) = 0 := by rw [h]; rfl
    simp only [basisNormalizer, Sum.isLeft_inl, if_true, coordInLTop, TowerChart.coord] at h'
    exact hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i) h'
  · simp [basisNormalizer]
  · simp [basisNormalizer]

theorem basisDerivation_apply_coordInLTop (hL10 : ChartDerivationLatticeBasis K F) (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    c.basisDerivation e (coordInLTop hT hc hCF hB e') = if e = e' then basisNormalizer hT hc hCF hB e else 0 := by
  have hex := ((hL10 T hT c hc).1 e).exists
  have hb : c.IsBasisDerivation e (c.basisDerivation e) := by
    unfold TowerChart.basisDerivation
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hex h
  have h := hb e' (coordInLTop hT hc hCF hB e') rfl
  apply Subtype.ext
  rw [h]
  split_ifs with h1 h2
  · subst h1; simp [basisNormalizer, h2, coordInLTop]
  · subst h1; simp [basisNormalizer, h2]
  · rfl

theorem derivation_finset_sum_smul_apply {ι : Type*} (s : Finset ι) (g : ι → T.stageField F T.numBlocks)
    (θ : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (z : T.stageField F T.numBlocks) :
    (∑ e ∈ s, g e • θ e) z = ∑ e ∈ s, g e * θ e z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Derivation.add_apply, ih]; rfl

theorem eq_sum_basisCoeff_smul_basisDerivation (hL10 : ChartDerivationLatticeBasis K F) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    θ = ∑ e, basisCoeff hT hc hCF hB θ e • c.basisDerivation e := by
  classical
  have hspan := (hL10 T hT c hc).2.2.2.2.2.1
  have hmem : θ ∈ Submodule.span (T.stageField F T.numBlocks) (Set.range c.basisDerivation) := by rw [hspan]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun (T.stageField F T.numBlocks)).mp hmem
  have hcoef : ∀ e', g e' = basisCoeff hT hc hCF hB θ e' := by
    intro e'
    have h1 : θ (coordInLTop hT hc hCF hB e') = g e' * basisNormalizer hT hc hCF hB e' := by
      rw [← hg, derivation_finset_sum_smul_apply hT hc hCF hB hF, sum_eq_single e']
      · rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_pos rfl]
      · intro b _ hb; rw [basisDerivation_apply_coordInLTop hT hc hCF hB hF hL10, if_neg hb, mul_zero]
      · intro h; exact absurd (mem_univ e') h
    simp only [basisCoeff, h1]
    field_simp [basisNormalizer_ne_zero hT hc hCF hB hF e']
  calc θ = ∑ i, g i • c.basisDerivation i := hg.symm
    _ = _ := sum_congr rfl fun e _ => by rw [hcoef e]

theorem mem_lam_of_basisCoeff_mem (hL10 : ChartDerivationLatticeBasis K F) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ e, ((basisCoeff hT hc hCF hB θ e : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) : θ ∈ c.logDerivations := by
  rw [eq_sum_basisCoeff_smul_basisDerivation hT hc hCF hB hF hL10 θ]
  exact (hL10 T hT c hc).2.2.2.1 _ h

theorem mem_lam_of_values_mem (hL10 : ChartDerivationLatticeBasis K F) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hx : ∀ i, ∃ g ∈ c.stageRing T.numBlocks, ((θ (coordInLTop hT hc hCF hB (.inl i)) : T.stageField F T.numBlocks) : Ω) = c.monomial i * g)
    (ht : ∀ j, ((θ (coordInLTop hT hc hCF hB (.inr (.inl j))) : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)
    (hu : ∀ p, ((θ (coordInLTop hT hc hCF hB (.inr (.inr p))) : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) : θ ∈ c.logDerivations := by
  refine mem_lam_of_basisCoeff_mem hT hc hCF hB hF hL10 θ fun e => ?_
  rcases e with i | j | p
  · obtain ⟨g, hg, e⟩ := hx i
    have hne : c.monomial i ≠ 0 := hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)
    simp only [basisCoeff, basisNormalizer, Sum.isLeft_inl, if_true, IntermediateField.coe_div, e]
    have : c.monomial i * g / ((coordInLTop hT hc hCF hB (.inl i) : T.stageField F T.numBlocks) : Ω) = g := by
      simp only [coordInLTop, TowerChart.coord]; field_simp
    rw [this]; exact hg
  · simpa [basisCoeff, basisNormalizer] using ht j
  · simpa [basisCoeff, basisNormalizer] using hu p

end Coeff

def smallMonomialSpan (c : TowerChart F T) : AddSubmonoid Ω :=
  AddSubmonoid.closure {z | ∃ γ ∈ c.lattice, F.valuePow γ ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) ∧ ∃ r ∈ c.stageRing T.numBlocks, z = F.valuePow γ * r}

section Pert
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
include hT hc hCF hB

theorem mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan {z : Ω} (hz : z ∈ smallMonomialSpan c) : z ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨γ, -, hm, r, hr, rfl⟩ := hz
    refine ⟨mul_mem hm.1 hr, ?_⟩
    rw [norm_mul]
    have h1 := (mem_L_and_norm_le_one_of_mem_R hT hc hCF le_rfl hr).2
    calc ‖F.valuePow γ‖ * ‖r‖ ≤ ‖F.valuePow γ‖ * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hm.2
  | zero => exact ⟨zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    refine ⟨add_mem hx.1 hy.1, ?_⟩
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx.2 hy.2)

theorem add_xpow_smul_mem_lam_and_good_iff (hL12 : ChartGoodPerturbationInvariance K F) {V W : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ c.logDerivations)
    (hW : W ∈ c.logDerivations) {γ : ℝ} (hγ : γ ∈ c.lattice) (hm : F.valuePow γ ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) (xg : T.stageField F T.numBlocks)
    (hxg : (xg : Ω) = F.valuePow γ) :
    V + xg • W ∈ c.logDerivations ∧ (c.IsGoodDerivation V ↔ c.IsGoodDerivation (V + xg • W)) := by
  refine ⟨add_mem_lam hT hc hCF hB hV (smul_mem_lam hT hc hCF hB hW xg (by rw [hxg]; exact hm.1)), ?_⟩
  have h := (hL12 T hT c hc V hV).1 1 (fun _ => xg) (fun _ => W)
    (fun _ => ⟨hW, γ, hγ, hxg, by rw [hxg]; exact hm⟩)
  simpa using h

theorem add_smul_mem_lam_and_good_iff_of_mem_smallMonomialSpan (hL12 : ChartGoodPerturbationInvariance K F) {δ : Ω} (hδ : δ ∈ smallMonomialSpan c) :
    ∀ (δL : T.stageField F T.numBlocks), (δL : Ω) = δ → ∀ V ∈ c.logDerivations, ∀ W ∈ c.logDerivations,
      V + δL • W ∈ c.logDerivations ∧ (c.IsGoodDerivation V ↔ c.IsGoodDerivation (V + δL • W)) := by
  induction hδ using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨γ, hγ, hm, r, hr, rfl⟩ := hz
    intro δL hδL V hV W hW
    let xL : T.stageField F T.numBlocks := ⟨F.valuePow γ, mem_L_top_of_mem_R_top hT hc hCF hm.1⟩
    let rL : T.stageField F T.numBlocks := ⟨r, mem_L_top_of_mem_R_top hT hc hCF hr⟩
    have e : δL • W = xL • (rL • W) := by
      rw [smul_smul]; congr 1; exact Subtype.ext hδL
    rw [e]
    exact add_xpow_smul_mem_lam_and_good_iff hT hc hCF hB hL12 hV (smul_mem_lam hT hc hCF hB hW rL hr) hγ hm xL rfl
  | zero =>
    intro δL hδL V hV W _
    have : δL = 0 := Subtype.ext hδL
    subst this; simpa using hV
  | add x y hx hy ihx ihy =>
    intro δL hδL V hV W hW
    let xL : T.stageField F T.numBlocks := ⟨x, mem_L_top_of_mem_R_top hT hc hCF (mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hCF hB hx).1⟩
    let yL : T.stageField F T.numBlocks := ⟨y, mem_L_top_of_mem_R_top hT hc hCF (mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hCF hB hy).1⟩
    have e : V + δL • W = (V + xL • W) + yL • W := by
      have : δL = xL + yL := Subtype.ext (by rw [hδL]; rfl)
      rw [this, add_smul, add_assoc]
    obtain ⟨h1, i1⟩ := ihx xL rfl V hV W hW
    obtain ⟨h2, i2⟩ := ihy yL rfl _ h1 W hW
    rw [e]; exact ⟨h2, i1.trans i2⟩

variable (hF : F.IsMonomialFrame)
include hF

theorem mem_lam_and_good_iff_of_basisCoeff_sub_mem_smallMonomialSpan (hL10 : ChartDerivationLatticeBasis K F) (hL12 : ChartGoodPerturbationInvariance K F) {V W' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    (hV : V ∈ c.logDerivations)
    (h : ∀ e, ((basisCoeff hT hc hCF hB W' e : T.stageField F T.numBlocks) : Ω) - ((basisCoeff hT hc hCF hB V e : T.stageField F T.numBlocks) : Ω) ∈ smallMonomialSpan c) :
    W' ∈ c.logDerivations ∧ (c.IsGoodDerivation V ↔ c.IsGoodDerivation W') := by
  classical
  set δ : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index → T.stageField F T.numBlocks := fun e => basisCoeff hT hc hCF hB W' e - basisCoeff hT hc hCF hB V e
  have hW : W' = V + ∑ e, δ e • c.basisDerivation e := by
    conv_lhs => rw [eq_sum_basisCoeff_smul_basisDerivation hT hc hCF hB hF hL10 W']
    conv_rhs => rw [eq_sum_basisCoeff_smul_basisDerivation hT hc hCF hB hF hL10 V]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [δ, sub_smul]; abel
  have key : ∀ s : Finset (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index),
      V + ∑ e ∈ s, δ e • c.basisDerivation e ∈ c.logDerivations ∧ (c.IsGoodDerivation V ↔ c.IsGoodDerivation (V + ∑ e ∈ s, δ e • c.basisDerivation e)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hV
    | insert a s ha ih =>
      rw [sum_insert ha, add_comm (δ a • c.basisDerivation a), ← add_assoc]
      obtain ⟨h1, i1⟩ := ih
      have hd : ((δ a : T.stageField F T.numBlocks) : Ω) ∈ smallMonomialSpan c := by
        exact h a
      obtain ⟨h2, i2⟩ := add_smul_mem_lam_and_good_iff_of_mem_smallMonomialSpan hT hc hCF hB hL12 hd (δ a) rfl _ h1 _ ((hL10 T hT c hc).2.1 a)
      exact ⟨h2, i1.trans i2⟩
  rw [hW]; exact key univ

end Pert

theorem matrix_pow_apply_mem_of_forall_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Ω) (L : IntermediateField k Ω)
    (hM : ∀ i j, M i j ∈ L) (n : ℕ) : ∀ i j, (M ^ n) i j ∈ L := by
  induction n with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (ih i l) (hM l j)

section Good
variable (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F) (hB : TowerFieldsBasicFacts K F)
include hT hc hCF hB

theorem good_of_norm_apply_eq_one (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (s : T.stageField F T.numBlocks)
    (hs : (s : Ω) ∈ c.stageRing T.numBlocks) (h : ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ = 1) : c.IsGoodDerivation θ :=
  Or.inl ⟨s, hs, by rw [h]; exact lt_irrefl 1⟩

theorem linear_combination_not_mem_msq (hCD : ChartDerivedFacts K F) (g : Fin F.valueRank ⊕ T.Index → Ω) (hg : ∀ e, g e ∈ c.stageRing T.numBlocks)
    (hnot : (∃ i, g (.inl i) ∉ normLtOneInSubalgebra (c.stageRing T.numBlocks)) ∨ ∃ p, g (.inr p) ∉ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    (∑ i, g (.inl i) * c.monomial i + ∑ p, g (.inr p) * c.normalizedCoord p) ∉ idealSpanNormLtOneSq (c.stageRing T.numBlocks) := by
  intro hm
  have hf : (univ.filter (fun p : T.Index => p.1.val < T.numBlocks)) = univ :=
    filter_true_of_mem fun p _ => p.1.isLt
  have h := hCD.params_linearIndependent_mod_sq T hT c hc T.numBlocks le_rfl g hg (by rw [hf]; exact hm)
  rcases hnot with ⟨i, hi⟩ | ⟨p, hp⟩
  · exact hi (h.1 i)
  · exact hp (h.2 p p.1.isLt)

theorem not_mem_normLtOneInSubalgebra_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ∉ normLtOneInSubalgebra (c.stageRing T.numBlocks) := fun hz => by
  have := hz.2; rw [h] at this; exact lt_irrefl 1 this

variable (hF : F.IsMonomialFrame)
include hF

theorem good_of_xp_eigenvector (hCD : ChartDerivedFacts K F) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (l : Fin F.valueRank) (α : T.stageField F T.numBlocks) (hαR : (α : Ω) ∈ c.stageRing T.numBlocks) (hα1 : ‖(α : Ω)‖ = 1)
    (hθx : θ (coordInLTop hT hc hCF hB (.inl l)) = α * coordInLTop hT hc hCF hB (.inl l)) (hθα : θ α = 0) :
    c.IsGoodDerivation θ := by
  classical
  right
  intro n
  refine ⟨coordInLTop hT hc hCF hB (.inl l), ⟨xp_mem_R_of_le hT hc hCF le_rfl l, norm_xp_lt_one hc hF l⟩, ?_⟩
  have hit : ∀ n : ℕ, (θ^[n]) (coordInLTop hT hc hCF hB (.inl l)) = α ^ n * coordInLTop hT hc hCF hB (.inl l) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.leibniz_pow, hθα, hθx]
      simp only [smul_eq_mul, pow_succ]; ring
  rw [hit n]
  let g : Fin F.valueRank ⊕ T.Index → Ω := Sum.elim (fun i => if i = l then (α : Ω) ^ n else 0) (fun _ => 0)
  have e : (((α ^ n * coordInLTop hT hc hCF hB (.inl l) : T.stageField F T.numBlocks)) : Ω) =
      ∑ i, g (.inl i) * c.monomial i + ∑ p, g (.inr p) * c.normalizedCoord p := by
    simp only [g, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
      sum_const_zero, add_zero]
    simp [coordInLTop, TowerChart.coord]
  rw [e]
  refine linear_combination_not_mem_msq hT hc hCF hB hCD g (fun e => ?_) (Or.inl ⟨l, ?_⟩)
  · rcases e with i | p
    · simp only [g, Sum.elim_inl]; split_ifs
      · exact pow_mem hαR n
      · exact zero_mem _
    · exact zero_mem _
  · simp only [g, Sum.elim_inl, if_true]
    exact not_mem_normLtOneInSubalgebra_of_norm_eq_one hT hc hCF hB (by rw [norm_pow, hα1, one_pow])

theorem good_of_nonnilpotent_linear_block (hCD : ChartDerivedFacts K F) (hL1 : ∀ z ∈ c.residueField, z ≠ 0 → ‖z‖ = 1)
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (emb : ι → T.Index) (hemb : Function.Injective emb) (M : Matrix ι ι Ω) (hMk : ∀ i j, M i j ∈ c.residueField)
    (hkill : ∀ z : T.stageField F T.numBlocks, (z : Ω) ∈ c.residueField → θ z = 0)
    (hθu : ∀ i, ((θ (coordInLTop hT hc hCF hB (.inr (.inr (emb i)))) : T.stageField F T.numBlocks) : Ω) =
      ∑ j, M i j * c.normalizedCoord (emb j))
    (hnil : ¬ IsNilpotent M) : c.IsGoodDerivation θ := by
  classical
  right
  intro n
  have hkJ : ∀ z ∈ c.residueField, z ∈ T.stageField F T.numBlocks := fun z hz => mem_L_top_of_mem_R_top hT hc hCF (mem_R_of_mem_kap hT hc hCF le_rfl hz)
  let mL : ℕ → ι → ι → T.stageField F T.numBlocks := fun n i j => ⟨(M ^ n) i j, hkJ _ (matrix_pow_apply_mem_of_forall_mem M c.residueField hMk n i j)⟩
  let uL : ι → T.stageField F T.numBlocks := fun i => coordInLTop hT hc hCF hB (.inr (.inr (emb i)))
  have hit : ∀ n i, (θ^[n]) (uL i) = ∑ j, mL n i j * uL j := by
    intro n
    induction n with
    | zero =>
      intro i
      apply Subtype.ext
      simp only [Function.iterate_zero, id_eq, IntermediateField.coe_sum, IntermediateField.coe_mul, mL,
        pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, map_sum]
      have hterm : ∀ j, θ (mL n i j * uL j) = mL n i j * θ (uL j) := by
        intro j
        rw [Derivation.leibniz, hkill (mL n i j) (matrix_pow_apply_mem_of_forall_mem M c.residueField hMk n i j), smul_zero, add_zero, smul_eq_mul]
      simp only [hterm]
      apply Subtype.ext
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
      have hu : ∀ j, ((θ (uL j) : T.stageField F T.numBlocks) : Ω) = ∑ l, M j l * c.normalizedCoord (emb l) := fun j => hθu j
      simp only [hu, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      have hp : (M ^ (n + 1)) i l = ∑ j, (M ^ n) i j * M j l := by rw [pow_succ, Matrix.mul_apply]
      have hl : ((uL l : T.stageField F T.numBlocks) : Ω) = c.normalizedCoord (emb l) := rfl
      simp only [mL, hl, hp, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      ring
  have hne : M ^ n ≠ 0 := fun h0 => hnil ⟨n, h0⟩
  obtain ⟨i0, j0, hij⟩ : ∃ i j, (M ^ n) i j ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (Matrix.ext fun i j => hno i j)
  refine ⟨uL i0, ⟨u_mem_R_top hT hc hCF _, norm_u_lt_one_of_isChart hc hF _⟩, ?_⟩
  rw [hit n i0]
  let g : Fin F.valueRank ⊕ T.Index → Ω := fun e => match e with
    | .inl _ => 0
    | .inr p => ∑ j, if emb j = p then (M ^ n) i0 j else 0
  have hgemb : ∀ j, g (.inr (emb j)) = (M ^ n) i0 j := by
    intro j
    simp only [g]
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (hemb h))]
    · intro h; exact absurd (mem_univ j) h
  have e : ((∑ j, mL n i0 j * uL j : T.stageField F T.numBlocks) : Ω) =
      ∑ i, g (.inl i) * c.monomial i + ∑ p, g (.inr p) * c.normalizedCoord p := by
    simp only [g, zero_mul, sum_const_zero, zero_add, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, if_true, IntermediateField.coe_sum, IntermediateField.coe_mul, mL, uL,
      coordInLTop, TowerChart.coord]
  rw [e]
  refine linear_combination_not_mem_msq hT hc hCF hB hCD g (fun e => ?_) (Or.inr ⟨emb j0, ?_⟩)
  · rcases e with i | p
    · exact zero_mem _
    · exact sum_mem fun j _ => by
        split_ifs
        · exact mem_R_of_mem_kap hT hc hCF le_rfl (matrix_pow_apply_mem_of_forall_mem M c.residueField hMk n i0 j)
        · exact zero_mem _
  · rw [hgemb]
    exact not_mem_normLtOneInSubalgebra_of_norm_eq_one hT hc hCF hB (hL1 _ (matrix_pow_apply_mem_of_forall_mem M c.residueField hMk n i0 j0) hij)

end Good

end Foliation.Curves.Local.ThickTowers
