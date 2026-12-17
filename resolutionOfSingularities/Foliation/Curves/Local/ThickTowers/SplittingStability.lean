import Foliation.Curves.Local.ThickTowers.PhiBounds
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
import Foliation.Curves.Local.Derivations.LocalDerivationStatements

namespace Foliation.Curves.Local.ThickTowers

open Derivations

universe u

structure DualDerivationFrame (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (ι : Type*) where
  ξ : ι → Ω
  normalizer : ι → Ω
  θ : ι → Derivation k Ω Ω
  η : ℝ
  normalizer_ne_zero : ∀ p, normalizer p ≠ 0
  nu_normalizer_le : ∀ p, addVal (normalizer p) ≤ addVal (ξ p)
  θ_phi : ∀ p, ((-η : ℝ) : EReal) ≤ derivationOrder (θ p)
  apply_coord_self : ∀ p, θ p (ξ p) = normalizer p
  apply_coord_of_ne : ∀ p q, p ≠ q → θ p (ξ q) = 0

structure AlgebraicSplitFrame (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (ι : Type*) (B : IntermediateField k Ω) extends DualDerivationFrame k Ω ι where
  lowIndices : Finset ι
  coord_mem_of_mem_lowIndices : ∀ p ∈ lowIndices, ξ p ∈ B
  isAlgebraic_adjoin_lowCoords : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin k (ξ '' (lowIndices : Set ι))) a

structure SplittingChartWithDerivationBasis (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] (ι : Type*) [Fintype ι] (Lm : IntermediateField k Ω) (w : Ω) (xp : ℝ → Ω)
    extends AlgebraicSplitFrame k Ω ι Lm where
  expand_eq_sum : ∀ θ' ∈ Derivations.boundedDerivations k Ω, θ' = ∑ p, (θ' (ξ p) / normalizer p) • θ p
  tieIndex : ι
  tieIndex_not_mem_lowIndices : tieIndex ∉ lowIndices
  exists_tie_eq : ∃ a ∈ Lm, ∃ ρ : ℝ, w = a + xp ρ * ξ tieIndex

structure BaseDualFrame {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} (Fr : MonomialFrame K) extends DualDerivationFrame k Ω (Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg) where
  ξ_eq : ξ = Sum.elim Fr.valueCoord Fr.residueCoord
  normalizer_eq : normalizer = Sum.elim Fr.valueCoord (fun _ => 1)

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable def frameCombination {ι : Type*} (F : DualDerivationFrame k Ω ι) (s : Finset ι) (co : ι → Ω) :
    Derivation k Ω Ω :=
  ∑ p ∈ s, co p • F.θ p

noncomputable def lowComponent {ι : Type*} {B : IntermediateField k Ω} (F : AlgebraicSplitFrame k Ω ι B)
    (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  frameCombination F.toDualDerivationFrame F.lowIndices fun p => E (F.ξ p) / F.normalizer p

noncomputable def splitFactor {ι : Type*} {B : IntermediateField k Ω} (F : AlgebraicSplitFrame k Ω ι B)
    (E : Derivation k Ω Ω) (w : Ω) : Ω :=
  (E - lowComponent F E) w

noncomputable def splitDerivation {ι : Type*} {B : IntermediateField k Ω} (F : AlgebraicSplitFrame k Ω ι B)
    (E : Derivation k Ω Ω) (w : Ω) : Derivation k Ω Ω :=
  (splitFactor F E w)⁻¹ • (E - lowComponent F E)

noncomputable def lowComponentBase {K : IntermediateField k Ω} {Fr : MonomialFrame K} (F : BaseDualFrame Fr)
    (abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  frameCombination F.toDualDerivationFrame Finset.univ fun p => E (F.ξ p) / F.normalizer p - abar p

noncomputable def splitDerivationBase {K : IntermediateField k Ω} {Fr : MonomialFrame K} (F : BaseDualFrame Fr)
    (abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω) (E : Derivation k Ω Ω) : Derivation k Ω Ω :=
  E - lowComponentBase F abar E

section General
variable {ι : Type*}

theorem frameCombination_apply (F : DualDerivationFrame k Ω ι) (s : Finset ι) (co : ι → Ω) (x : Ω) :
    frameCombination F s co x = ∑ p ∈ s, co p * F.θ p x := by
  classical
  unfold frameCombination
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem frameCombination_coord (F : DualDerivationFrame k Ω ι) (s : Finset ι) (co : ι → Ω) {q : ι} (hq : q ∈ s) :
    frameCombination F s co (F.ξ q) = co q * F.normalizer q := by
  classical
  rw [frameCombination_apply, Finset.sum_eq_single q]
  · rw [F.apply_coord_self]
  · intro p _ hpq; rw [F.apply_coord_of_ne p q hpq, mul_zero]
  · intro h; exact absurd hq h

theorem nu_le_nu_iff_norm_le {a b : Ω} (ha : a ≠ 0) : addVal a ≤ addVal b ↔ ‖b‖ ≤ ‖a‖ := by
  have hr : ‖a‖ = Real.exp (-(-Real.log ‖a‖)) := by
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr ha)]
  rw [nu_eq_neg_log_norm ha, coe_le_nu_iff_norm_le, ← hr]

theorem DualDerivationFrame.norm_coord_le_norm_normalizer (F : DualDerivationFrame k Ω ι) (p : ι) : ‖F.ξ p‖ ≤ ‖F.normalizer p‖ :=
  (nu_le_nu_iff_norm_le (F.normalizer_ne_zero p)).mp (F.nu_normalizer_le p)

theorem derivationOrderGeOn_frameCombination (F : DualDerivationFrame k Ω ι) (s : Finset ι) (co : ι → Ω) {a : ℝ}
    (hco : ∀ p ∈ s, ‖co p‖ ≤ Real.exp (-a)) : DerivationOrderGeOn (frameCombination F s co) Set.univ (a - F.η) := by
  have h := DerivationOrderGeOn.sum_mul_left (Ω := Ω) s (θ := fun p => ⇑(F.θ p)) (co := co) (S := Set.univ)
    (a := a) (b := -F.η) hco (fun p _ => coe_le_phi_iff_derivationOrderGeOn.mp (F.θ_phi p))
  rw [← sub_eq_add_neg] at h
  exact h.congr fun x _ => by rw [frameCombination_apply]; simp [Finset.sum_apply]

theorem norm_div_normalizer_le_exp {c : ℝ} {y n ξ : Ω} (hn : n ≠ 0) (hle : ‖ξ‖ ≤ ‖n‖)
    (hy : ‖y‖ ≤ Real.exp (-c) * ‖ξ‖) : ‖y / n‖ ≤ Real.exp (-c) := by
  have hnp : 0 < ‖n‖ := norm_pos_iff.mpr hn
  rw [norm_div, div_le_iff₀ hnp]
  exact hy.trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le)

theorem derivation_vanishes_on_relAlgClosureAdjoin [CharZero Ω] (θ : Derivation k Ω Ω) (Lm : IntermediateField k Ω) (w : Ω)
    (hL : ∀ a ∈ Lm, θ a = 0) (hw : θ w = 0) : ∀ z ∈ relAlgClosureAdjoin Lm {w}, θ z = 0 := by
  intro z hz
  have hle : IntermediateField.adjoin k ((Lm : Set Ω) ∪ {w}) ≤ fieldOfConstants θ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hL x hx
    · rw [Set.mem_singleton_iff.mp hx]; exact hw
  have hz' : z ∈ algebraicClosure (IntermediateField.adjoin k ((Lm : Set Ω) ∪ {w})) Ω :=
    (IntermediateField.mem_restrictScalars _).mp hz
  exact derivation_eq_zero_on_algebraicClosure_of_killed_subfield θ _ (fun a ha => hle ha) z hz'

theorem AlgebraicSplitFrame.vanishes_on_base_of_vanishes_on_lowCoords [CharZero Ω] {B : IntermediateField k Ω} (F : AlgebraicSplitFrame k Ω ι B)
    (θ : Derivation k Ω Ω) (h : ∀ p ∈ F.lowIndices, θ (F.ξ p) = 0) : ∀ a ∈ B, θ a = 0 := by
  intro a ha
  have hle : IntermediateField.adjoin k (F.ξ '' (F.lowIndices : Set ι)) ≤ fieldOfConstants θ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, hp, rfl⟩; exact h p hp
  exact derivation_eq_zero_of_isAlgebraic_over_killed_subfield θ _ (fun b hb => hle hb) (F.isAlgebraic_adjoin_lowCoords a ha)

theorem derivation_vanishes_on_frameFieldAlgClosure [CharZero Ω] {K : IntermediateField k Ω} (Fr : MonomialFrame K) (θ : Derivation k Ω Ω)
    (hx : ∀ l, θ (Fr.valueCoord l) = 0) (ht : ∀ j, θ (Fr.residueCoord j) = 0) : ∀ z ∈ frameFieldAlgClosure Fr, θ z = 0 := by
  intro z hz
  have hle : frameField Fr ≤ fieldOfConstants θ := by
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
    · exact hx l
    · exact ht j
  have hz' : z ∈ algebraicClosure (frameField Fr) Ω := (IntermediateField.mem_restrictScalars _).mp hz
  exact derivation_eq_zero_on_algebraicClosure_of_killed_subfield θ _ (fun a ha => hle ha) z hz'

theorem norm_apply_lt_of_norm_div_sub_one_lt {θ : Derivation k Ω Ω} {c : ℝ} (hθ : DerivationOrderGeOn θ Set.univ c) {h m : Ω}
    (hm : m ≠ 0) (hθm : θ m = 0) (hh' : ‖h / m - 1‖ < 1) : ‖θ h‖ < Real.exp (-c) * ‖h‖ := by
  set h' := h / m - 1 with hh'def
  have hh : h = m * (1 + h') := by rw [hh'def]; field_simp; ring
  have hθh : θ h = m * θ h' := by
    rw [hh, Derivation.leibniz, hθm, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
  have hn1 : ‖1 + h'‖ = 1 := by
    have hne : ‖(1 : Ω)‖ ≠ ‖h'‖ := by rw [norm_one]; exact (ne_of_lt hh').symm
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one]
    exact max_eq_left hh'.le
  have hnh : ‖h‖ = ‖m‖ := by rw [hh, norm_mul, hn1, mul_one]
  have hmp : 0 < ‖m‖ := norm_pos_iff.mpr hm
  rw [hθh, norm_mul, hnh]
  calc ‖m‖ * ‖θ h'‖ ≤ ‖m‖ * (Real.exp (-c) * ‖h'‖) :=
        mul_le_mul_of_nonneg_left (hθ h' trivial) hmp.le
    _ < ‖m‖ * (Real.exp (-c) * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hh' (Real.exp_pos _)) hmp
    _ = Real.exp (-c) * ‖m‖ := by ring

theorem add_nu_lt_nu_iff_norm_lt {x h : Ω} (hh : h ≠ 0) {c : ℝ} :
    (c : EReal) + addVal h < addVal x ↔ ‖x‖ < Real.exp (-c) * ‖h‖ := by
  have hp : 0 < ‖h‖ := norm_pos_iff.mpr hh
  rw [nu_eq_neg_log_norm hh, ← EReal.coe_add, coe_lt_nu_iff_norm_lt, show -(c + -Real.log ‖h‖) = -c + Real.log ‖h‖ by ring,
    Real.exp_add, Real.exp_log hp]

end General

section Case1
variable [CharZero Ω] {ι ι' : Type*}

structure SplittingHypothesesAdjoin (D : Derivation k Ω Ω) (Lm : IntermediateField k Ω) (w : Ω) (φ φ' τ : ℝ) :
    Prop where
  phi_eq : derivationOrder D = (φ : EReal)
  derivationOrderOn_relAlgClosureAdjoin_eq : derivationOrderOn (relAlgClosureAdjoin Lm {w}) (fun h => D h) = (φ : EReal)
  le_derivationOrderOn_base : ((φ + τ : ℝ) : EReal) ≤ derivationOrderOn Lm (fun h => D h)
  hτ : 0 < τ
  br_eq : breadth Lm w = ((-φ' : ℝ) : EReal)
  derivationOrderOn_relAlgClosureAdjoin_eq_of_vanishes_on_base : ∀ θ : Derivation k Ω Ω, (∀ a ∈ Lm, θ a = 0) → θ w = 1 →
    derivationOrderOn (relAlgClosureAdjoin Lm {w}) (fun h => θ h) = (φ' : EReal)
  mapsTo_relAlgClosureAdjoin_of_vanishes_on_base : ∀ θ : Derivation k Ω Ω, (∀ a ∈ Lm, θ a = 0) → θ w = 1 →
    ∀ h ∈ relAlgClosureAdjoin Lm {w}, θ h ∈ relAlgClosureAdjoin Lm {w}

variable {D : Derivation k Ω Ω} {Lm : IntermediateField k Ω} {w : Ω} {φ φ' τ : ℝ}

theorem derivationOrderEqOn_of_le_phi_sub_adjoin (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) {E : Derivation k Ω Ω}
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    DerivationOrderEqOn E Set.univ φ ∧ DerivationOrderEqOn E (relAlgClosureAdjoin Lm {w} : Set Ω) φ ∧ DerivationOrderGeOn E (Lm : Set Ω) (φ + τ) := by
  have hDE := coe_le_phi_iff_derivationOrderGeOn.mp hE
  have hD := phi_eq_coe_iff_derivationOrderEqOn.mp H.phi_eq
  have hDL := (derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero D)).mp H.derivationOrderOn_relAlgClosureAdjoin_eq
  have hDLm := (coe_le_derivationOrderOn_iff_derivationOrderGeOn (map_zero D)).mp H.le_derivationOrderOn_base
  have hlt : φ < φ + τ := by linarith [H.hτ]
  refine ⟨(hD.sub_of_lt hDE hlt).congr fun x _ => by simp,
    (hDL.sub_of_lt (hDE.subset (Set.subset_univ _)) hlt).congr fun x _ => by simp,
    (hDLm.sub_of_same_bound (hDE.subset (Set.subset_univ _))).congr fun x _ => by simp⟩

theorem lowComponent_coeff_bound (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p ∈ F.lowIndices, ‖E (F.ξ p) / F.normalizer p‖ ≤ Real.exp (-(φ + τ))) ∧
    DerivationOrderGeOn (lowComponent F E) Set.univ (φ + 3 * τ / 4) := by
  have hEm := (derivationOrderEqOn_of_le_phi_sub_adjoin H hE).2.2
  have hco : ∀ p ∈ F.lowIndices, ‖E (F.ξ p) / F.normalizer p‖ ≤ Real.exp (-(φ + τ)) := fun p hp =>
    norm_div_normalizer_le_exp (F.normalizer_ne_zero p) (F.toDualDerivationFrame.norm_coord_le_norm_normalizer p) (hEm _ (F.coord_mem_of_mem_lowIndices p hp))
  exact ⟨hco, (derivationOrderGeOn_frameCombination F.toDualDerivationFrame F.lowIndices _ hco).mono (by linarith)⟩

theorem derivationOrderEqOn_sub_lowComponent (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    DerivationOrderEqOn (E - lowComponent F E) Set.univ φ ∧ DerivationOrderEqOn (E - lowComponent F E) (relAlgClosureAdjoin Lm {w} : Set Ω) φ := by
  obtain ⟨h0, h0L, -⟩ := derivationOrderEqOn_of_le_phi_sub_adjoin H hE
  have hlow := (lowComponent_coeff_bound H F hη hE).2
  have hlt : φ < φ + 3 * τ / 4 := by linarith [H.hτ]
  exact ⟨(h0.sub_of_lt hlow hlt).congr fun x _ => by simp,
    (h0L.sub_of_lt (hlow.subset (Set.subset_univ _)) hlt).congr fun x _ => by simp⟩

theorem sub_lowComponent_lowCoord_eq_zero {B : IntermediateField k Ω} (F : AlgebraicSplitFrame k Ω ι B) (E : Derivation k Ω Ω)
    {q : ι} (hq : q ∈ F.lowIndices) : (E - lowComponent F E) (F.ξ q) = 0 := by
  rw [Derivation.sub_apply, lowComponent, frameCombination_coord _ _ _ hq, div_mul_cancel₀ _ (F.normalizer_ne_zero q), sub_self]

theorem sub_lowComponent_eq_splitFactor_mul (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ a ∈ Lm, (E - lowComponent F E) a = 0) ∧ splitFactor F E w ≠ 0 ∧
    ‖splitFactor F E w‖ = Real.exp (-(φ - φ')) ∧
    (∀ x, (E - lowComponent F E) x = splitFactor F E w * splitDerivation F E w x) := by
  have hkill : ∀ a ∈ Lm, (E - lowComponent F E) a = 0 := F.vanishes_on_base_of_vanishes_on_lowCoords _ fun p hp => sub_lowComponent_lowCoord_eq_zero F E hp
  have hL := (derivationOrderEqOn_sub_lowComponent H F hη hE).2
  have hg : splitFactor F E w ≠ 0 := by
    intro hg0
    obtain ⟨x, hx, hne⟩ := hL.exists_mem_ne_zero
    exact hne (derivation_vanishes_on_relAlgClosureAdjoin _ Lm w hkill hg0 x hx)
  have hmul : ∀ x, (E - lowComponent F E) x = splitFactor F E w * splitDerivation F E w x := fun x => by
    rw [splitDerivation, Derivation.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  have hD'k : ∀ a ∈ Lm, splitDerivation F E w a = 0 := fun a ha => by
    rw [splitDerivation, Derivation.smul_apply, hkill a ha, smul_zero]
  have hD'w : splitDerivation F E w w = 1 := by
    rw [splitDerivation, Derivation.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hg
  have h5 := (derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero _)).mp (H.derivationOrderOn_relAlgClosureAdjoin_eq_of_vanishes_on_base _ hD'k hD'w)
  obtain ⟨-, hn⟩ := hL.norm_eq_of_eq_mul h5 fun x _ => hmul x
  exact ⟨hkill, hg, hn, hmul⟩

theorem splitDerivation_spec (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ a ∈ Lm, splitDerivation F E w a = 0) ∧ splitDerivation F E w w = 1 ∧
    (∀ h ∈ relAlgClosureAdjoin Lm {w}, splitDerivation F E w h ∈ relAlgClosureAdjoin Lm {w}) ∧ DerivationOrderEqOn (splitDerivation F E w) Set.univ φ' := by
  obtain ⟨hkill, hg, hn, -⟩ := sub_lowComponent_eq_splitFactor_mul H F hη hE
  have hD'k : ∀ a ∈ Lm, splitDerivation F E w a = 0 := fun a ha => by
    rw [splitDerivation, Derivation.smul_apply, hkill a ha, smul_zero]
  have hD'w : splitDerivation F E w w = 1 := by
    rw [splitDerivation, Derivation.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hg
  have hb := (derivationOrderEqOn_sub_lowComponent H F hη hE).1
  have hginv : ‖(splitFactor F E w)⁻¹‖ = Real.exp (-(φ' - φ)) := by
    rw [norm_inv, hn, ← Real.exp_neg]; congr 1; ring
  have := hb.mul_left hginv
  refine ⟨hD'k, hD'w, H.mapsTo_relAlgClosureAdjoin_of_vanishes_on_base _ hD'k hD'w, ?_⟩
  have e : φ' - φ + φ = φ' := by ring
  rw [e] at this
  exact this.congr fun x _ => by simp [splitDerivation]

theorem exists_monomial_norm_div_sub_one_lt {K : IntermediateField k Ω} (Fr : MonomialFrame K) (hL1 : MonomialExpansionFacts K Fr) (hD1 : ValueGroupAndRankBounds K Fr)
    {h : Ω} (hh : h ≠ 0) : ∃ c ∈ residueCoordAlgClosure Fr, ∃ γ ∈ divisibleValueGroup K, c * Fr.valuePow γ ≠ 0 ∧
      ‖h / (c * Fr.valuePow γ) - 1‖ < 1 := by
  obtain ⟨⟨c, h'⟩, ⟨hc, -, hpos, he⟩, -⟩ := hL1.2.2.2.2.1 h hh
  have hm : c * Fr.valuePow (addValReal h) ≠ 0 := by
    intro h0; apply hh; rw [he, h0, zero_mul]
  refine ⟨c, hc, addValReal h, hD1.1 h hh, hm, ?_⟩
  have he' : h = c * Fr.valuePow (addValReal h) * (1 + h') := he
  have : h / (c * Fr.valuePow (addValReal h)) - 1 = h' := by
    rw [sub_eq_iff_eq_add, div_eq_iff hm]; linear_combination he'
  rw [this]
  have := coe_lt_nu_iff_norm_lt.mp (show ((0 : ℝ) : EReal) < addVal h' from hpos); simpa using this

theorem splitDerivation_vanishes_residueCoordAlgClosure_xpow_and_nu_lt {K : IntermediateField k Ω} (Fr : MonomialFrame K) (H : SplittingHypothesesAdjoin D Lm w φ φ' τ)
    (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E))
    (hL1 : MonomialExpansionFacts K Fr) (hD1 : ValueGroupAndRankBounds K Fr) (hB : TowerFieldsBasicFacts K Fr)
    (hL0 : frameFieldAlgClosure Fr ≤ Lm) :
    (∀ c ∈ residueCoordAlgClosure Fr, splitDerivation F E w c = 0) ∧ (∀ γ ∈ divisibleValueGroup K, splitDerivation F E w (Fr.valuePow γ) = 0) ∧
    ∀ h : Ω, h ≠ 0 → (φ' : EReal) + addVal h < addVal (splitDerivation F E w h) := by
  obtain ⟨hk, -, -, hphi⟩ := splitDerivation_spec H F hη hE
  have hκ : residueCoordAlgClosure Fr ≤ Lm := hB.2.1.trans hL0
  have hxp : ∀ γ ∈ divisibleValueGroup K, Fr.valuePow γ ∈ Lm := fun γ hγ => hL0 (hB.1 γ hγ)
  refine ⟨fun c hc => hk c (hκ hc), fun γ hγ => hk _ (hxp γ hγ), fun h hh => ?_⟩
  obtain ⟨c, hc, γ, hγ, hm, h1⟩ := exists_monomial_norm_div_sub_one_lt Fr hL1 hD1 hh
  have hm' : splitDerivation F E w (c * Fr.valuePow γ) = 0 := hk _ (Lm.mul_mem (hκ hc) (hxp γ hγ))
  exact (add_nu_lt_nu_iff_norm_lt hh).mpr (norm_apply_lt_of_norm_div_sub_one_lt hphi.1 hm hm' h1)

theorem lowComponent_and_splitDerivation_adjoin (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (hη : F.η < τ / 4)
    (E : Derivation k Ω Ω) (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :

    (∀ p ∈ F.lowIndices, ((φ + τ : ℝ) : EReal) ≤ addVal (E (F.ξ p) / F.normalizer p)) ∧
    ((φ + 3 * τ / 4 : ℝ) : EReal) ≤ derivationOrder (lowComponent F E) ∧

    derivationOrder (E - lowComponent F E) = (φ : EReal) ∧
    derivationOrderOn (relAlgClosureAdjoin Lm {w}) (fun h => (E - lowComponent F E) h) = (φ : EReal) ∧

    (∀ a ∈ Lm, (E - lowComponent F E) a = 0) ∧
    (∀ x, (E - lowComponent F E) x = splitFactor F E w * splitDerivation F E w x) ∧
    splitFactor F E w ≠ 0 ∧ addVal (splitFactor F E w) = ((φ - φ' : ℝ) : EReal) ∧

    (∀ a ∈ Lm, splitDerivation F E w a = 0) ∧ splitDerivation F E w w = 1 ∧
    (∀ h ∈ relAlgClosureAdjoin Lm {w}, splitDerivation F E w h ∈ relAlgClosureAdjoin Lm {w}) ∧
    derivationOrder (splitDerivation F E w) = (φ' : EReal) := by
  obtain ⟨ha1, ha2⟩ := lowComponent_coeff_bound H F hη hE
  obtain ⟨hb1, hb2⟩ := derivationOrderEqOn_sub_lowComponent H F hη hE
  obtain ⟨hc1, hc2, hc3, hc4⟩ := sub_lowComponent_eq_splitFactor_mul H F hη hE
  obtain ⟨hd1, hd2, hd3, hd4⟩ := splitDerivation_spec H F hη hE
  exact ⟨fun p hp => coe_le_nu_iff_norm_le.mpr (ha1 p hp), coe_le_phi_iff_derivationOrderGeOn.mpr ha2, phi_eq_coe_iff_derivationOrderEqOn.mpr hb1,
    (derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero _)).mpr hb2, hc1, hc4, hc2, nu_eq_coe_iff_norm_eq.mpr hc3, hd1, hd2, hd3,
    phi_eq_coe_iff_derivationOrderEqOn.mpr hd4⟩

end Case1

section Stab1
variable [CharZero Ω] {ι ι' : Type*}
variable {D : Derivation k Ω Ω} {Lm : IntermediateField k Ω} {w : Ω} {φ φ' τ : ℝ}

theorem sub_lowComponent_change_bounds (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (F' : AlgebraicSplitFrame k Ω ι' Lm)
    (hη : F.η < τ / 4) (hη' : F'.η < τ / 4) {E E' : Derivation k Ω Ω}
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    (∀ a ∈ Lm, ((E' - lowComponent F' E') - (E - lowComponent F E)) a = 0) ∧
    DerivationOrderGeOn ((E' - lowComponent F' E') - (E - lowComponent F E)) Set.univ (φ + 3 * τ / 4) ∧
    ‖((E' - lowComponent F' E') - (E - lowComponent F E)) w‖ ≤ Real.exp (-((φ - φ') + 3 * τ / 4)) ∧
    ∃ ε : Ω, splitFactor F' E' w = splitFactor F E w * (1 + ε) ∧ ((3 * τ / 4 : ℝ) : EReal) ≤ addVal ε := by
  set e := (E' - lowComponent F' E') - (E - lowComponent F E) with he
  obtain ⟨hk, hg, hn, -⟩ := sub_lowComponent_eq_splitFactor_mul H F hη hE
  obtain ⟨hk', -, -, -⟩ := sub_lowComponent_eq_splitFactor_mul H F' hη' hE'
  have ek : ∀ a ∈ Lm, e a = 0 := fun a ha => by
    rw [he, Derivation.sub_apply, hk a ha, hk' a ha, sub_zero]
  have hτ := H.hτ
  have b1 : DerivationOrderGeOn (D - E) Set.univ (φ + 3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE).mono (by linarith)
  have b2 : DerivationOrderGeOn (D - E') Set.univ (φ + 3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE').mono (by linarith)
  have b3 := (lowComponent_coeff_bound H F hη hE).2
  have b4 := (lowComponent_coeff_bound H F' hη' hE').2
  have eb : DerivationOrderGeOn e Set.univ (φ + 3 * τ / 4) :=
    (((b1.sub_of_same_bound b2).sub_of_same_bound b4).add_of_same_bound b3).congr fun x _ => by simp [he]; ring
  have ew := eb.norm_apply_le_of_le_br ek (le_of_eq H.br_eq.symm)
  have ew' : ‖e w‖ ≤ Real.exp (-((φ - φ') + 3 * τ / 4)) := by
    have : φ + 3 * τ / 4 + -φ' = (φ - φ') + 3 * τ / 4 := by ring
    rwa [this] at ew
  refine ⟨ek, eb, ew', e w / splitFactor F E w, ?_, ?_⟩
  · have : splitFactor F' E' w = splitFactor F E w + e w := by
      simp only [splitFactor, he, Derivation.sub_apply]; ring
    rw [this]; field_simp
  · rw [coe_le_nu_iff_norm_le, norm_div, hn, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine ew'.trans (le_of_eq ?_); congr 1; ring

theorem splitDerivation_stable_adjoin (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm) (F' : AlgebraicSplitFrame k Ω ι' Lm)
    (hη : F.η < τ / 4) (hη' : F'.η < τ / 4) (E E' : Derivation k Ω Ω)
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    splitDerivation F E w - splitDerivation F' E' w ∈ boundedDerivationsKilling (relAlgClosureAdjoin Lm {w}) ∧
    ((φ' + 3 * τ / 4 : ℝ) : EReal) ≤ derivationOrder (splitDerivation F E w - splitDerivation F' E' w) := by
  obtain ⟨hk, hg, hn, -⟩ := sub_lowComponent_eq_splitFactor_mul H F hη hE
  obtain ⟨hk', hg', hn', -⟩ := sub_lowComponent_eq_splitFactor_mul H F' hη' hE'
  obtain ⟨-, eb, ew, -⟩ := sub_lowComponent_change_bounds H F F' hη hη' hE hE'
  obtain ⟨hd1, hd2, -, -⟩ := splitDerivation_spec H F hη hE
  obtain ⟨hd1', hd2', -, -⟩ := splitDerivation_spec H F' hη' hE'
  have hθ := (derivationOrderEqOn_sub_lowComponent H F hη hE).1.1
  set g := splitFactor F E w with hgdef
  set g' := splitFactor F' E' w with hg'def
  set Θ := E - lowComponent F E with hΘ
  set Θ' := E' - lowComponent F' E' with hΘ'
  set e := Θ' - Θ with he
  have hgg : g' = g + e w := by simp only [hg'def, hgdef, splitFactor, he, hΘ, hΘ', Derivation.sub_apply]; ring

  set κ := g⁻¹ - g'⁻¹ with hκ
  have hκ' : κ = e w * (g⁻¹ * g'⁻¹) := by
    rw [hκ, inv_sub_inv hg hg', hgg]; field_simp; ring
  have hτ := H.hτ
  have nκ : ‖κ‖ ≤ Real.exp (-((3 * τ / 4 - φ) + φ')) := by
    rw [hκ', norm_mul, norm_mul, norm_inv, norm_inv, hn, hn', ← Real.exp_neg, ← Real.exp_add]
    calc ‖e w‖ * Real.exp (-(-(φ - φ')) + -(-(φ - φ'))) ≤
          Real.exp (-((φ - φ') + 3 * τ / 4)) * Real.exp (-(-(φ - φ')) + -(-(φ - φ'))) :=
          mul_le_mul_of_nonneg_right ew (Real.exp_pos _).le
      _ = Real.exp (-((3 * τ / 4 - φ) + φ')) := by rw [← Real.exp_add]; congr 1; ring
  have t1 := hθ.mul_left κ nκ
  have t2 := eb.inv_mul_left hn'
  have hβ : DerivationOrderGeOn (splitDerivation F E w - splitDerivation F' E' w) Set.univ (φ' + 3 * τ / 4) := by
    have e1 : 3 * τ / 4 - φ + φ' + φ = φ' + 3 * τ / 4 := by ring
    have e2 : φ + 3 * τ / 4 - (φ - φ') = φ' + 3 * τ / 4 := by ring
    rw [e1] at t1; rw [e2] at t2
    refine (t1.sub_of_same_bound t2).congr fun x _ => ?_
    simp only [Pi.sub_apply, splitDerivation, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
      ← hgdef, ← hg'def, ← hΘ, ← hΘ', hκ]
    have : Θ' x = Θ x + e x := by simp [he]
    rw [this]; ring
  refine ⟨mem_boundedDerivationsKilling_of_derivationOrderGeOn_of_forall_eq_zero hβ ?_, coe_le_phi_iff_derivationOrderGeOn.mpr hβ⟩
  refine derivation_vanishes_on_relAlgClosureAdjoin _ Lm w (fun a ha => ?_) ?_
  · rw [Derivation.sub_apply, hd1 a ha, hd1' a ha, sub_zero]
  · rw [Derivation.sub_apply, hd2, hd2', sub_self]

theorem splitDerivation_stable_half_adjoin (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm)
    (F' : AlgebraicSplitFrame k Ω ι' Lm) (hη : F.η < τ / 4) (hη' : F'.η < τ / 4) (E E' : Derivation k Ω Ω)
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    splitDerivation F E w - splitDerivation F' E' w ∈ boundedDerivationsKilling (relAlgClosureAdjoin Lm {w}) ∧
    ((φ' + τ / 2 : ℝ) : EReal) ≤ derivationOrder (splitDerivation F E w - splitDerivation F' E' w) := by
  obtain ⟨h1, h2⟩ := splitDerivation_stable_adjoin H F F' hη hη' E E' hE hE'
  exact ⟨h1, le_trans (EReal.coe_le_coe_iff.mpr (by linarith [H.hτ])) h2⟩

end Stab1

section Case0
variable [CharZero Ω] {K : IntermediateField k Ω}

structure SplittingHypothesesBase (D : Derivation k Ω Ω) (Fr : MonomialFrame K) (abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω) (φ τ : ℝ) :
    Prop where
  isFrame : Fr.IsMonomialFrame
  phi_eq : derivationOrder D = (φ : EReal)
  hφ : φ = 0
  derivationOrderOn_frameFieldAlgClosure_eq : derivationOrderOn (frameFieldAlgClosure Fr) (fun h => D h) = (φ : EReal)
  hτ : 0 < τ
  le_nu_coeff_sub : ∀ p, (τ : EReal) ≤ addVal (D (Sum.elim Fr.valueCoord Fr.residueCoord p) / Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p - abar p)
  mapsTo_frameFieldAlgClosure_of_apply_coords : ∀ θ : Derivation k Ω Ω,
    (∀ p, θ (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p) →
    ∀ h ∈ frameFieldAlgClosure Fr, θ h ∈ frameFieldAlgClosure Fr

variable {D : Derivation k Ω Ω} {Fr : MonomialFrame K} {abar : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg → Ω} {φ τ : ℝ}

theorem lowComponentBase_coeff_bound (H : SplittingHypothesesBase D Fr abar φ τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p, ‖E (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-(φ + τ))) ∧
    DerivationOrderGeOn (lowComponentBase F abar E) Set.univ (φ + 3 * τ / 4) := by
  have hDE := coe_le_phi_iff_derivationOrderGeOn.mp hE
  have hco : ∀ p, ‖E (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-(φ + τ)) := by
    intro p
    have h1 : ‖D (F.ξ p) / F.normalizer p - abar p‖ ≤ Real.exp (-(φ + τ)) := by
      have := coe_le_nu_iff_norm_le.mp (H.le_nu_coeff_sub p)
      rw [F.ξ_eq, F.normalizer_eq, H.hφ, zero_add]; exact this
    have h2 : ‖(D - E) (F.ξ p) / F.normalizer p‖ ≤ Real.exp (-(φ + τ)) :=
      norm_div_normalizer_le_exp (F.normalizer_ne_zero p) (F.toDualDerivationFrame.norm_coord_le_norm_normalizer p) (hDE _ trivial)
    have : E (F.ξ p) / F.normalizer p - abar p = (D (F.ξ p) / F.normalizer p - abar p) - (D - E) (F.ξ p) / F.normalizer p := by
      rw [Derivation.sub_apply]; ring
    rw [this, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
  exact ⟨hco, (derivationOrderGeOn_frameCombination F.toDualDerivationFrame Finset.univ _ fun p _ => hco p).mono (by linarith)⟩

theorem derivationOrderEqOn_splitDerivationBase (H : SplittingHypothesesBase D Fr abar φ τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    DerivationOrderEqOn (splitDerivationBase F abar E) Set.univ φ ∧ DerivationOrderEqOn (splitDerivationBase F abar E) (frameFieldAlgClosure Fr : Set Ω) φ := by
  have hDE := coe_le_phi_iff_derivationOrderGeOn.mp hE
  have hD := phi_eq_coe_iff_derivationOrderEqOn.mp H.phi_eq
  have hDL := (derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero D)).mp H.derivationOrderOn_frameFieldAlgClosure_eq
  have hτ := H.hτ
  have hlt : φ < φ + τ := by linarith
  have h0 : DerivationOrderEqOn E Set.univ φ := (hD.sub_of_lt hDE hlt).congr fun x _ => by simp
  have h0L : DerivationOrderEqOn E (frameFieldAlgClosure Fr : Set Ω) φ :=
    (hDL.sub_of_lt (hDE.subset (Set.subset_univ _)) hlt).congr fun x _ => by simp
  have hlow := (lowComponentBase_coeff_bound H F hη hE).2
  have hlt' : φ < φ + 3 * τ / 4 := by linarith
  exact ⟨(h0.sub_of_lt hlow hlt').congr fun x _ => by simp [splitDerivationBase],
    (h0L.sub_of_lt (hlow.subset (Set.subset_univ _)) hlt').congr fun x _ => by simp [splitDerivationBase]⟩

theorem splitDerivationBase_coord (F : BaseDualFrame Fr) (E : Derivation k Ω Ω) (p : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg) :
    splitDerivationBase F abar E (F.ξ p) = abar p * F.normalizer p := by
  rw [splitDerivationBase, Derivation.sub_apply, lowComponentBase, frameCombination_coord _ _ _ (Finset.mem_univ p), sub_mul,
    div_mul_cancel₀ _ (F.normalizer_ne_zero p)]; ring

theorem splitDerivationBase_spec (H : SplittingHypothesesBase D Fr abar φ τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    {E : Derivation k Ω Ω} (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p, splitDerivationBase F abar E (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p) ∧
    (∀ h ∈ frameFieldAlgClosure Fr, splitDerivationBase F abar E h ∈ frameFieldAlgClosure Fr) ∧ DerivationOrderEqOn (splitDerivationBase F abar E) Set.univ 0 := by
  have hxi : ∀ p, splitDerivationBase F abar E (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p :=
    fun p => by have := splitDerivationBase_coord (abar := abar) F E p; rwa [F.ξ_eq, F.normalizer_eq] at this
  have hb := (derivationOrderEqOn_splitDerivationBase H F hη hE).1
  rw [H.hφ] at hb
  exact ⟨hxi, H.mapsTo_frameFieldAlgClosure_of_apply_coords _ hxi, hb⟩

theorem lowComponentBase_and_splitDerivationBase (H : SplittingHypothesesBase D Fr abar φ τ) (F : BaseDualFrame Fr) (hη : F.η < τ / 4)
    (E : Derivation k Ω Ω) (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) :
    (∀ p, ((φ + τ : ℝ) : EReal) ≤ addVal (E (F.ξ p) / F.normalizer p - abar p)) ∧
    ((φ + 3 * τ / 4 : ℝ) : EReal) ≤ derivationOrder (lowComponentBase F abar E) ∧
    derivationOrder (splitDerivationBase F abar E) = (φ : EReal) ∧
    derivationOrderOn (frameFieldAlgClosure Fr) (fun h => splitDerivationBase F abar E h) = (φ : EReal) ∧
    (∀ p, splitDerivationBase F abar E (Sum.elim Fr.valueCoord Fr.residueCoord p) = abar p * Sum.elim Fr.valueCoord (fun _ => (1 : Ω)) p) ∧
    (∀ h ∈ frameFieldAlgClosure Fr, splitDerivationBase F abar E h ∈ frameFieldAlgClosure Fr) ∧ derivationOrder (splitDerivationBase F abar E) = ((0 : ℝ) : EReal) := by
  obtain ⟨ha1, ha2⟩ := lowComponentBase_coeff_bound H F hη hE
  obtain ⟨hb1, hb2⟩ := derivationOrderEqOn_splitDerivationBase H F hη hE
  obtain ⟨hd1, hd2, hd3⟩ := splitDerivationBase_spec H F hη hE
  exact ⟨fun p => coe_le_nu_iff_norm_le.mpr (ha1 p), coe_le_phi_iff_derivationOrderGeOn.mpr ha2, phi_eq_coe_iff_derivationOrderEqOn.mpr hb1,
    (derivationOrderOn_eq_coe_iff_derivationOrderEqOn (map_zero _)).mpr hb2, hd1, hd2, phi_eq_coe_iff_derivationOrderEqOn.mpr hd3⟩

theorem splitDerivationBase_stable (H : SplittingHypothesesBase D Fr abar φ τ) (F F' : BaseDualFrame Fr) (hη : F.η < τ / 4)
    (hη' : F'.η < τ / 4) (E E' : Derivation k Ω Ω)
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    splitDerivationBase F abar E - splitDerivationBase F' abar E' ∈ boundedDerivationsKilling (frameFieldAlgClosure Fr) ∧
    ((0 + 3 * τ / 4 : ℝ) : EReal) ≤ derivationOrder (splitDerivationBase F abar E - splitDerivationBase F' abar E') := by
  have hτ := H.hτ
  have b1 : DerivationOrderGeOn (D - E) Set.univ (φ + 3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE).mono (by linarith)
  have b2 : DerivationOrderGeOn (D - E') Set.univ (φ + 3 * τ / 4) := (coe_le_phi_iff_derivationOrderGeOn.mp hE').mono (by linarith)
  have b3 := (lowComponentBase_coeff_bound H F hη hE).2
  have b4 := (lowComponentBase_coeff_bound H F' hη' hE').2
  have hβ : DerivationOrderGeOn (splitDerivationBase F abar E - splitDerivationBase F' abar E') Set.univ (0 + 3 * τ / 4) := by
    rw [← H.hφ]
    exact (((b2.sub_of_same_bound b1).sub_of_same_bound b3).add_of_same_bound b4).congr fun x _ => by simp [splitDerivationBase]; ring
  obtain ⟨hx, -, -⟩ := splitDerivationBase_spec H F hη hE
  obtain ⟨hx', -, -⟩ := splitDerivationBase_spec H F' hη' hE'
  refine ⟨mem_boundedDerivationsKilling_of_derivationOrderGeOn_of_forall_eq_zero hβ ?_, coe_le_phi_iff_derivationOrderGeOn.mpr hβ⟩
  refine derivation_vanishes_on_frameFieldAlgClosure Fr _ (fun l => ?_) (fun j => ?_)
  · have := hx (Sum.inl l); have := hx' (Sum.inl l)
    simp_all [Derivation.sub_apply]
  · have := hx (Sum.inr j); have := hx' (Sum.inr j)
    simp_all [Derivation.sub_apply]

end Case0

section OfChart
variable {K : IntermediateField k Ω} {Fr : MonomialFrame K} {T : BlockTower Ω}

noncomputable def chartBasisDerivation (c : TowerChart Fr T) (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) :
    Derivation k (T.stageField Fr T.numBlocks) Ω :=
  (Algebra.linearMap (T.stageField Fr T.numBlocks) Ω).compDer (c.basisDerivation e)

theorem chartBasisDerivation_apply (c : TowerChart Fr T) (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) (a : T.stageField Fr T.numBlocks) :
    chartBasisDerivation c e a = ((c.basisDerivation e a : T.stageField Fr T.numBlocks) : Ω) := rfl

noncomputable def chartNormalizer (c : TowerChart Fr T) (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) : Ω :=
  if e.isLeft then c.coord e else 1

noncomputable def chartBasisExtension (c : TowerChart Fr T) (hL15 : MaxThickTowerDerivationStructure K Fr) (hT : T.IsMaximalThick Fr)
    (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) : Derivation k Ω Ω :=
  Classical.choose ((hL15.2.2.1 T hT).1 (chartBasisDerivation c e)).exists

theorem chartBasisExtension_spec (c : TowerChart Fr T) (hL15 : MaxThickTowerDerivationStructure K Fr) (hT : T.IsMaximalThick Fr)
    (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) :
    chartBasisExtension c hL15 hT e ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : T.stageField Fr T.numBlocks, chartBasisExtension c hL15 hT e a = chartBasisDerivation c e a :=
  Classical.choose_spec ((hL15.2.2.1 T hT).1 (chartBasisDerivation c e)).exists

theorem basisDerivation_isBasisDerivation (c : TowerChart Fr T) (hc : c.IsTowerChart) (hL10 : ChartDerivationLatticeBasis K Fr) (hT : T.IsBlockTower Fr)
    (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex := ((hL10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

theorem le_relAlgClosure (F : IntermediateField k Ω) : F ≤ relAlgClosure F := by
  intro z hz
  show z ∈ (algebraicClosure F Ω).restrictScalars k
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : F)

theorem chart_coord_mem_L (c : TowerChart Fr T) (hT : T.IsBlockTower Fr) (hc : c.IsTowerChart) (hB : TowerFieldsBasicFacts K Fr) (e : Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField Fr T.numBlocks := by
  have h0J : frameFieldAlgClosure Fr ≤ T.stageField Fr T.numBlocks := ((hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1)
  rcases e with i | j | p
  · exact h0J (hB.1 _ (hc.isBaseChart.exponent_mem i))
  · apply h0J
    apply le_relAlgClosure
    exact IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  · exact (hB.2.2.2.2 T hT c hc p).2.2

noncomputable def DualDerivationFrame.ofChart (c : TowerChart Fr T) (hT : T.IsMaximalThick Fr) (hc : c.IsTowerChart)
    (hFr : Fr.IsMonomialFrame) (hL10 : ChartDerivationLatticeBasis K Fr) (hL14 : ChartDerivationsMonomialAndBounded K Fr) (hL15 : MaxThickTowerDerivationStructure K Fr) (η : ℝ)
    (hη : c.totalGap = (η : EReal)) (hB : TowerFieldsBasicFacts K Fr) :
    DualDerivationFrame k Ω (Fin Fr.valueRank ⊕ Fin Fr.residueTrdeg ⊕ T.Index) where
  ξ := c.coord
  normalizer := chartNormalizer c
  θ := chartBasisExtension c hL15 hT
  η := η
  normalizer_ne_zero := by
    intro e
    rcases e with i | j | p
    · simp only [chartNormalizer, Sum.isLeft_inl, if_true, TowerChart.coord]
      exact hFr.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)
    · simp [chartNormalizer]
    · simp [chartNormalizer]
  nu_normalizer_le := by
    intro e
    rcases e with i | j | p
    · simp [chartNormalizer]
    · simp only [chartNormalizer, Sum.isLeft_inr, Bool.false_eq_true, if_false, TowerChart.coord]
      rw [nu_eq_neg_log_norm one_ne_zero, norm_one, Real.log_one, neg_zero, coe_le_nu_iff_norm_le, neg_zero, Real.exp_zero]
      exact hFr.norm_residueCoord_le_one j
    · simp only [chartNormalizer, Sum.isLeft_inr, Bool.false_eq_true, if_false, TowerChart.coord]
      rw [nu_eq_neg_log_norm one_ne_zero, norm_one, Real.log_one, neg_zero, coe_le_nu_iff_norm_le, neg_zero, Real.exp_zero]
      obtain ⟨-, hrho, hlt⟩ := hc.isBlockData p.1 p.2
      have h1 : ‖T.generator p.1 p.2 - c.center p‖ < Real.exp (-c.radius p) := coe_lt_nu_iff_norm_lt.mp hlt
      have hrho' : c.radius p ∈ divisibleValueGroup K := hrho
      have hx : ‖Fr.valuePow (c.radius p)‖ = Real.exp (-c.radius p) := by
        have hv := hFr.addValReal_valuePow _ hrho'
        have hne := hFr.valuePow_ne_zero _ hrho'
        unfold addValReal at hv
        have hl : Real.log ‖Fr.valuePow (c.radius p)‖ = -c.radius p := by linarith
        rw [← hl, Real.exp_log (norm_pos_iff.mpr hne)]
      rw [TowerChart.normalizedCoord, norm_div, hx, div_le_one (Real.exp_pos _)]
      exact h1.le
  θ_phi := by
    intro e
    obtain ⟨hmem, hspec⟩ := chartBasisExtension_spec c hL15 hT e
    rw [(hL15.2.2.1 T hT).2 _ hmem]
    have h14 := hL14.2.1 T hT.1 hT.2.1 c hc e
    rw [hη] at h14
    have : derivationOrderOn (T.stageField Fr T.numBlocks) (fun a => chartBasisExtension c hL15 hT e a) =
        derivationOrderOn (T.stageField Fr T.numBlocks) (fun h => ((c.basisDerivation e h : T.stageField Fr T.numBlocks) : Ω)) := by
      congr 1; funext a; rw [hspec a, chartBasisDerivation_apply]
    rw [this]; simpa using h14
  apply_coord_self := by
    intro e
    have h := basisDerivation_isBasisDerivation c hc hL10 hT.1 e e ⟨c.coord e, chart_coord_mem_L c hT.1 hc hB e⟩ rfl
    rw [(chartBasisExtension_spec c hL15 hT e).2 ⟨c.coord e, chart_coord_mem_L c hT.1 hc hB e⟩, chartBasisDerivation_apply, h, if_pos rfl]
    rfl
  apply_coord_of_ne := by
    intro e e' hne
    have h := basisDerivation_isBasisDerivation c hc hL10 hT.1 e e' ⟨c.coord e', chart_coord_mem_L c hT.1 hc hB e'⟩ rfl
    rw [(chartBasisExtension_spec c hL15 hT e).2 ⟨c.coord e', chart_coord_mem_L c hT.1 hc hB e'⟩, chartBasisDerivation_apply, h, if_neg hne]

end OfChart

section Extra
variable [CharZero Ω] {ι ι' : Type*}
variable {D : Derivation k Ω Ω} {Lm : IntermediateField k Ω} {w : Ω} {φ φ' τ : ℝ}

theorem le_phi_sub_self (D : Derivation k Ω Ω) (c : ℝ) : (c : EReal) ≤ derivationOrder (D - D) := by
  rw [sub_self]
  exact coe_le_phi_iff_derivationOrderGeOn.mpr ((DerivationOrderGeOn.zero Set.univ c).congr fun x _ => by simp)

theorem splitDerivation_stable_two_changes_adjoin (H : SplittingHypothesesAdjoin D Lm w φ φ' τ) (F : AlgebraicSplitFrame k Ω ι Lm)
    (F' : AlgebraicSplitFrame k Ω ι' Lm) (hη : F.η < τ / 4) (hη' : F'.η < τ / 4) (E E' : Derivation k Ω Ω)
    (hE : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E)) (hE' : ((φ + τ : ℝ) : EReal) ≤ derivationOrder (D - E')) :
    ((φ' + τ / 2 : ℝ) : EReal) ≤ derivationOrder (splitDerivation F E w - splitDerivation F' E' w) := by
  have h1 := coe_le_phi_iff_derivationOrderGeOn.mp (splitDerivation_stable_half_adjoin H F F hη hη E E' hE hE').2
  have h2 := coe_le_phi_iff_derivationOrderGeOn.mp (splitDerivation_stable_half_adjoin H F F' hη hη' E' E' hE' hE').2
  exact coe_le_phi_iff_derivationOrderGeOn.mpr ((h1.add_of_same_bound h2).congr fun x _ => by simp)

end Extra

end Foliation.Curves.Local.ThickTowers
