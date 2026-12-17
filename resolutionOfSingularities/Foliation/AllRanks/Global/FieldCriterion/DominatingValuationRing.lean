import Foliation.AllRanks.Global.FieldCriterion.KummerTsharpInTB

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Compat.Torification Classical

section GenJ7

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem addValuation_add_inv_eq_zero (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) {x : E} (hx : x ∈ K')
    (hx0 : x ≠ 0) : μ ⟨x, hx⟩ + μ ⟨x⁻¹, inv_mem hx⟩ = 0 := by
  rw [← AddValuation.map_mul]
  have : (⟨x, hx⟩ : K') * ⟨x⁻¹, inv_mem hx⟩ = 1 := Subtype.ext (by simp [hx0])
  rw [this, AddValuation.map_one]

theorem addValuation_zero_eq_top (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (h : (0 : E) ∈ K') :
    μ ⟨0, h⟩ = ⊤ := by
  have : (⟨0, h⟩ : K') = 0 := rfl
  rw [this, AddValuation.map_zero]

def addValuationIntegersInE (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) : Subring E where
  carrier := InvariantIdeals.valuationRingIn K' μ
  mul_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have : (⟨x * y, mul_mem hx hy⟩ : K') = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, AddValuation.map_mul]; exact add_nonneg hx0 hy0
  one_mem' := ⟨one_mem _, by
    have : (⟨1, one_mem K'⟩ : K') = 1 := rfl
    rw [this, AddValuation.map_one]⟩
  add_mem' := by
    rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
    refine ⟨add_mem hx hy, ?_⟩
    have : (⟨x + y, add_mem hx hy⟩ : K') = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this]; exact le_trans (le_min hx0 hy0) (AddValuation.map_add _ _ _)
  zero_mem' := ⟨zero_mem _, by rw [addValuation_zero_eq_top]; exact le_top⟩
  neg_mem' := by
    rintro x ⟨hx, hx0⟩
    refine ⟨neg_mem hx, ?_⟩
    have : (⟨-x, neg_mem hx⟩ : K') = -⟨x, hx⟩ := rfl
    rw [this, AddValuation.map_neg]; exact hx0

theorem addValuationIntegersInE_not_pos_of_isUnit (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (z : addValuationIntegersInE K' μ)
    (hz : IsUnit z) (hzK : (z : E) ∈ K') : ¬ 0 < μ ⟨z, hzK⟩ := by
  intro hpos
  obtain ⟨w, hw⟩ := hz
  have hz0 : (z : E) ≠ 0 := by
    intro h0
    have : z = 0 := Subtype.ext h0
    rw [this] at hw
    exact w.ne_zero hw
  obtain ⟨hwK, hw0⟩ := ((w⁻¹ : (addValuationIntegersInE K' μ)ˣ) : addValuationIntegersInE K' μ).2
  have e := congrArg (fun y : addValuationIntegersInE K' μ => (y : E)) w.mul_inv
  simp only [hw, Subring.coe_mul, OneMemClass.coe_one] at e
  have e2 : (((w⁻¹ : (addValuationIntegersInE K' μ)ˣ) : addValuationIntegersInE K' μ) : E) = (z : E)⁻¹ := eq_inv_of_mul_eq_one_right e
  have hk := addValuation_add_inv_eq_zero K' μ hzK hz0
  have hle : 0 ≤ μ ⟨(z : E)⁻¹, inv_mem hzK⟩ := by
    have : (⟨(z : E)⁻¹, inv_mem hzK⟩ : K') = ⟨_, hwK⟩ := Subtype.ext e2.symm
    rw [this]; exact hw0
  have := add_pos_of_pos_of_nonneg hpos hle
  rw [hk] at this; exact lt_irrefl _ this

theorem addValuationIntegersInE_isLocalRing (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) :
    IsLocalRing (addValuationIntegersInE K' μ) := by
  have nonunit_pos : ∀ z : addValuationIntegersInE K' μ, z ∈ nonunits (addValuationIntegersInE K' μ) → ∃ h : (z : E) ∈ K', 0 < μ ⟨z, h⟩ := by
    intro z hz
    obtain ⟨hzK, h0⟩ := z.2
    refine ⟨hzK, ?_⟩
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hz
      have hz0 : (z : E) ≠ 0 := by
        rintro h0'
        have : μ ⟨(z : E), hzK⟩ = ⊤ := by
          have e : (⟨(z : E), hzK⟩ : K') = 0 := Subtype.ext h0'
          rw [e, AddValuation.map_zero]
        rw [this] at h; exact WithTop.top_ne_coe h.symm
      have hk := addValuation_add_inv_eq_zero K' μ hzK hz0
      rw [← h, zero_add] at hk
      have hinv : (z : E)⁻¹ ∈ addValuationIntegersInE K' μ := ⟨inv_mem hzK, le_of_eq hk.symm⟩
      exact ⟨⟨z, ⟨_, hinv⟩, Subtype.ext (by simp [hz0]), Subtype.ext (by simp [hz0])⟩, rfl⟩
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  obtain ⟨haK, hapos⟩ := nonunit_pos a ha
  obtain ⟨hbK, hbpos⟩ := nonunit_pos b hb
  have hab : ((a + b : addValuationIntegersInE K' μ) : E) ∈ K' := by rw [Subring.coe_add]; exact add_mem haK hbK
  intro hu
  apply addValuationIntegersInE_not_pos_of_isUnit K' μ _ hu hab
  have e : (⟨((a + b : addValuationIntegersInE K' μ) : E), hab⟩ : K') = ⟨a, haK⟩ + ⟨b, hbK⟩ := Subtype.ext (by simp)
  rw [e]
  exact lt_of_lt_of_le (lt_min hapos hbpos) (AddValuation.map_add _ _ _)

theorem exists_valuationSubring_dominating_valuationRingIn (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) :
    ∃ W : ValuationSubring E, (∀ x ∈ InvariantIdeals.valuationRingIn K' μ, x ∈ W) ∧
      (∀ x (hx : x ∈ K'), x ∈ W → 0 ≤ μ ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ K') (hxW : x ∈ W), 0 < μ ⟨x, hx⟩ → (⟨x, hxW⟩ : W) ∈ IsLocalRing.maximalIdeal W) := by
  haveI := addValuationIntegersInE_isLocalRing K' μ
  obtain ⟨W, hW⟩ := LocalSubring.exists_le_valuationSubring (LocalSubring.mk (addValuationIntegersInE K' μ))
  obtain ⟨hsub, hloc⟩ := (LocalSubring.le_def).1 hW
  refine ⟨W, fun x hx => hsub hx, ?_, ?_⟩
  · intro x hx hxW
    by_contra hneg
    push Not at hneg
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [addValuation_zero_eq_top] at hneg; exact (not_lt.2 le_top) hneg
    have hk := addValuation_add_inv_eq_zero K' μ hx hx0
    have hpos : 0 < μ ⟨x⁻¹, inv_mem hx⟩ := by
      by_contra hnp
      push Not at hnp
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hneg)
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := (0 : ℤ))) hnp)
      rw [← hn, ← hm] at hk
      rw [← hn] at hneg
      rw [← hm] at hnp
      have hk' : n + m = 0 := by exact_mod_cast hk
      have hneg' : n < 0 := by exact_mod_cast hneg
      have hnp' : m ≤ 0 := by exact_mod_cast hnp
      omega
    have hinv : x⁻¹ ∈ addValuationIntegersInE K' μ := ⟨inv_mem hx, hpos.le⟩
    have hu : IsUnit (Subring.inclusion hsub ⟨x⁻¹, hinv⟩) :=
      ⟨⟨_, ⟨x, hxW⟩, Subtype.ext (by simp [Subring.inclusion, hx0]),
        Subtype.ext (by simp [Subring.inclusion, hx0])⟩, rfl⟩
    exact addValuationIntegersInE_not_pos_of_isUnit K' μ _ (hloc.map_nonunit _ hu) (inv_mem hx) hpos
  · intro x hx hxW hpos
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have hxO : x ∈ addValuationIntegersInE K' μ := ⟨hx, hpos.le⟩
    have hu' : IsUnit (Subring.inclusion hsub ⟨x, hxO⟩) := by
      have : Subring.inclusion hsub ⟨x, hxO⟩ = ⟨x, hxW⟩ := rfl
      rw [this]; exact hu
    exact addValuationIntegersInE_not_pos_of_isUnit K' μ _ (hloc.map_nonunit _ hu') hx hpos

theorem mem_valuationSubring_of_isIntegral (W : ValuationSubring E) {C : Subalgebra k E} (hCW : ∀ c ∈ C, c ∈ W) {x : E}
    (hx : IsIntegral C x) : x ∈ W := by
  let φ : C →+* W :=
    { toFun := fun c => ⟨c, hCW c c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hp, hpx⟩ := hx
  have hW : IsIntegral W x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e : (algebraMap W E).comp φ = algebraMap C E := RingHom.ext fun _ => rfl
    rw [e]; exact hpx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hW
  rw [← hy]; exact y.2

end GenJ7

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

open Compat.Torification Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem rootChart_chain_in_valuationSubring (K : IntermediateField k E) [IsAlgClosed E] (S : Stages.ResolutionSequence k E K)
    (hroot : ∀ i < S.length, 0 < S.rootOrder i ∧ ∀ B, Stages.IsEtaleChart K (S.charts i) B → ∀ ph ∈ S.center i B, ph ≠ 0 →
      ∀ s : E, s ^ S.rootOrder i = ph → Stages.IsEtaleChart K (S.charts (i + 1)) (Stages.rootChart B (S.center i B) ph s))
    (hid : ∀ i < S.length, ∀ B, Stages.IsEtaleChart K (S.charts i) B →
      (∃ I : Ideal B, S.center i B = Stages.idealSet I) ∧ ∃ f ∈ S.center i B, f ≠ 0)
    (W : ValuationSubring E) (B0 : Subalgebra k E) (hB0 : Stages.IsEtaleChart K (S.charts 0) B0)
    (hB0W : ∀ x ∈ B0, x ∈ W) :
    ∀ m ≤ S.length, ∃ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts m) B ∧ B0 ≤ B ∧ ∀ x ∈ B, x ∈ W := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨B0, hB0, le_rfl, hB0W⟩
  | succ m ih =>
    intro hm
    have hm' : m < S.length := hm
    obtain ⟨B, hB, hle, hBW⟩ := ih hm'.le
    obtain ⟨he, hroot3⟩ := hroot m hm'
    obtain ⟨⟨I, hI⟩, f, hf, hf0⟩ := hid m hm' B hB
    have hfg : B.FG := hB.1.1
    haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
    haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
    have hsI : ∀ g ∈ s, g ∈ I := fun g hg => hs ▸ Submodule.subset_span hg
    let T := s.filter (fun g : B => (g : E) ≠ 0)
    have hT : T.Nonempty := by
      by_contra hT
      rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hzero : ∀ g ∈ s, g = 0 := by
        intro g hg
        by_contra hg0
        have : g ∈ T := Finset.mem_filter.2 ⟨hg, fun h => hg0 (Subtype.ext h)⟩
        rw [hT] at this; exact Finset.notMem_empty _ this
      have hIbot : I = ⊥ := by
        rw [← hs, Submodule.span_eq_bot]; exact hzero
      rw [hI] at hf
      obtain ⟨y, hy, rfl⟩ := hf
      rw [hIbot] at hy
      exact hf0 (by rw [(Submodule.mem_bot B).1 hy]; rfl)
    obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun g : B => W.valuation (g : E)) hT
    have ht0 : (t : E) ≠ 0 := (Finset.mem_filter.1 htT).2
    have htI : t ∈ I := hsI t (Finset.mem_filter.1 htT).1
    have hdiv : ∀ y ∈ I, (y : E) / t ∈ W := by
      intro y hy
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem g hg =>
        by_cases hg0 : (g : E) = 0
        · rw [hg0, zero_div]; exact zero_mem W
        · have hgT : g ∈ T := Finset.mem_filter.2 ⟨hg, hg0⟩
          have hv := htmax g hgT
          rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
          have hvt : W.valuation (t : E) ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
          exact div_le_one_of_le₀ hv zero_le
      | zero => simp
      | add x y _ _ hx hy =>
        rw [Subalgebra.coe_add, add_div]; exact add_mem hx hy
      | smul b x _ hx =>
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc]
        exact mul_mem (hBW _ b.2) hx
    have htj : (t : E) ∈ S.center m B := by rw [hI]; exact ⟨t, htI, rfl⟩
    obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t : E) he
    have hs'W : s' ∈ W := by
      have htW : (t : E) ∈ W := hBW _ t.2
      have hint : IsIntegral W s' := by
        refine ⟨Polynomial.X ^ S.rootOrder m - Polynomial.C ⟨t, htW⟩, Polynomial.monic_X_pow_sub_C _ he.ne', ?_⟩
        simp [hs']
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← hy]; exact y.2
    refine ⟨Stages.rootChart B (S.center m B) t s', hroot3 B hB t htj ht0 s' hs',
      hle.trans (le_rootChart B _ _ _), ?_⟩
    intro x hx
    have hxint : x ∈ integralClosure (Algebra.adjoin k ((B : Set E) ∪ (fun f => f / t) '' S.center m B)) E :=
      hx.1
    refine mem_valuationSubring_of_isIntegral W (C := Algebra.adjoin k ((B : Set E) ∪ (fun f => f / t) '' S.center m B)) ?_ hxint
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨f', hf', rfl⟩
      · exact hBW x hx
      · rw [hI] at hf'
        obtain ⟨y, hy, rfl⟩ := hf'
        exact hdiv y hy
    | algebraMap r => exact hBW _ (B.algebraMap_mem r)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

end Foliation.AllRanks.Global.FieldCriterion
