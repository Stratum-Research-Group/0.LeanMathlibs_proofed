import Foliation.Curves.GlobalStep.JoinCharts
import Foliation.Curves.GlobalStep.JoinValuationInequality

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section Helpers
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem val_eq_of_ratio {ν : AddValuation K (WithTop ℤ)} {E : Set K} (hν : IsNormalizedValuationOf ν E) {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a / b ∈ E) (h2 : b / a ∈ E) : ν a = ν b := by
  obtain ⟨x, hx⟩ := exists_int_val_eq_of_ne_zero ν ha
  obtain ⟨y, hy⟩ := exists_int_val_eq_of_ne_zero ν hb
  have e1 := (mem_iff_val_nonneg hν _).1 h1
  have e2 := (mem_iff_val_nonneg hν _).1 h2
  rw [div_eq_mul_inv, AddValuation.map_mul, hx, val_inv_eq_neg_intCast ν hy] at e1
  rw [div_eq_mul_inv, AddValuation.map_mul, hy, val_inv_eq_neg_intCast ν hx] at e2
  rw [hx, hy]
  have e1' : (0 : ℤ) ≤ x + -y := by exact_mod_cast e1
  have e2' : (0 : ℤ) ≤ y + -x := by exact_mod_cast e2
  exact_mod_cast (show x = y by omega)

theorem isDeltaLocalEquation_of_ratio_unit {D : Derivation k K K} {X W : Model k K} {m : ℕ} {R : Subalgebra k K} {g G : K}
    (hg : IsDeltaLocalEquation D X W m R g) (hG : G ≠ 0) (h1 : G / g ∈ R) (h2 : g / G ∈ R) : IsDeltaLocalEquation D X W m R G := by
  refine ⟨hG, fun E hE hRE ν hν OX hOX hd => ?_⟩
  have e : ν G = ν g := val_eq_of_ratio hν hG hg.1 (hRE h1) (hRE h2)
  rw [e]; exact hg.2 E hE hRE ν hν OX hOX hd

theorem normalize_le_normal {S E : Subalgebra k K} (hSE : S ≤ E) (hE : IsNormal E) : normalization S ≤ E := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  unfold normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  apply hE
  rw [hb.normal_val]
  intro O hO hEO
  exact (hb.normal_val.1 hx) O hO (le_trans hSE hEO)

theorem orderOfDerivationLE_of_orderOfDerivationLE_isDeltaLocalEquation {D : Derivation k K K} {X W : Model k K} (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) {R : Subalgebra k K}
    (hRW : R ∈ W) {m m₀ : ℕ} (hm : 0 < m) (hm₀ : 0 < m₀) {g g' : K} (hg : IsDeltaLocalEquation D X W m R g)
    (hg' : IsDeltaLocalEquation D X W m₀ R g') {μ : AddValuation K (WithTop ℤ)} (hμ : ValuationDominates μ (R : Set K))
    {θ : K → K} (h : OrderOfDerivationLE μ θ m₀ (μ g')) : OrderOfDerivationLE μ θ m (μ g) := by
  have h1 : IsDeltaLocalEquation D X W (m * m₀) R (g' ^ m) := isDeltaLocalEquation_pow_index_mul hm₀ hg'
  have h2 : IsDeltaLocalEquation D X W (m * m₀) R (g ^ m₀) := by rw [mul_comm]; exact isDeltaLocalEquation_pow_index_mul hm hg
  obtain ⟨u1, u2⟩ := isDeltaLocalEquation_ratio_isUnit hX hW (Nat.mul_pos hm hm₀) hRW h1 h2
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero μ hg'.1
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero μ hg.1
  have hne1 : g' ^ m ≠ 0 := pow_ne_zero _ hg'.1
  have hne2 : g ^ m₀ ≠ 0 := pow_ne_zero _ hg.1
  have v1 := (hμ _ u1).1
  have v2 := (hμ _ u2).1
  rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow,
    ha, hb, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at v1 v2
  have v1' : (0 : ℤ) ≤ m * a + -(m₀ * b) := by exact_mod_cast v1
  have v2' : (0 : ℤ) ≤ m₀ * b + -(m * a) := by exact_mod_cast v2
  rw [ha] at h
  obtain ⟨f, hf, c, e, hc, he, hle⟩ := orderOfDerivationLE_exists_int_witness hm₀ h
  rw [hb]
  refine orderOfDerivationLE_of_int_witness hf hc he ?_
  have hm₀' : (0 : ℤ) < m₀ := by exact_mod_cast hm₀
  have hm' : (0 : ℤ) ≤ m := by positivity
  have h3 : (m₀ : ℤ) * (m * e) ≤ m₀ * (m * c + b) := by nlinarith
  exact le_of_mul_le_mul_left h3 hm₀'

end Helpers

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

theorem swap_swap : d.swap.swap = d := rfl

theorem val_localEq₀_of_le {R E : Subalgebra k K} (hE : IsLocalSubalgebra E) (hR : ∃ R₀ ∈ d.V₀, Dominates R R₀)
    (hEx : ∃ R₀ ∈ d.V₀, Dominates E R₀) (hRE : R ≤ E) {ν : AddValuation K (WithTop ℤ)}
    (hν : IsNormalizedValuationOf ν (E : Set K)) : ν (d.localEq₀ R) = ν (d.localEq₀ E) := by
  have hmono := d.pointBelow₀_mono hE hR hEx hRE
  have h1 : IsDeltaLocalEquation d.D d.X d.blowup₀ d.m (d.pointBelow₀ E) (d.localEq₀ R) := isDeltaLocalEquation_of_le hmono (d.localEq₀_spec hR)
  obtain ⟨u1, u2⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ (d.V₀_subset_blowup₀ (d.pointBelow₀_spec hEx).1) h1 (d.localEq₀_spec hEx)
  have hle : d.pointBelow₀ E ≤ E := (d.pointBelow₀_spec hEx).2.1
  exact val_eq_of_ratio hν (d.localEq₀_ne_zero hR) (d.localEq₀_ne_zero hEx) (hle u1) (hle u2)

theorem val_localEq₀_eq_zero_of_inLogCanonicalLocus {E : Subalgebra k K} (hEW : E ∈ d.W) (hE1 : ringKrullDim E = 1)
    (hEx : ∃ R₀ ∈ d.V₀, Dominates E R₀) {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K))
    {OX : Subalgebra k K} (hOX : OX ∈ d.X) (hdOX : Dominates E OX) (hlc : InLogCanonicalLocus k d.D OX) :
    ν (d.localEq₀ E) = 0 := by
  have hEl : IsLocalSubalgebra E := Seeing.isLocalSubalgebra_of_mem_isVariety d.isVariety_W hEW
  have e : d.pointBelow₀ E = E := d.eq_of_mem_W_of_dominates hEW hEl (d.V₀_subset_blowup₀ (d.pointBelow₀_spec hEx).1) (d.pointBelow₀_spec hEx).2
  have hg := d.localEq₀_spec hEx
  rw [e] at hg
  have hEW0 : E ∈ d.blowup₀ := by rw [← e]; exact d.V₀_subset_blowup₀ (d.pointBelow₀_spec hEx).1
  exact (hg.2 E ⟨hEW0, hE1⟩ le_rfl ν hν OX hOX (valuationDominates_of_dominates'' hν hdOX)).1 hlc

end
end JoinDatum

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

noncomputable def joinLocalEq (R : Subalgebra k K) : K :=
  open Classical in if d.localEq₁ R / d.localEq₀ R ∈ R then d.localEq₀ R else d.localEq₁ R

theorem localEq₁_spec {R : Subalgebra k K} (h : ∃ R₁ ∈ d.V₁, Dominates R R₁) :
    IsDeltaLocalEquation d.D d.X d.blowup₁ d.m (d.pointBelow₁ R) (d.localEq₁ R) := d.swap.localEq₀_spec h

theorem localEq₁_ne_zero {R : Subalgebra k K} (h : ∃ R₁ ∈ d.V₁, Dominates R R₁) : d.localEq₁ R ≠ 0 := d.swap.localEq₀_ne_zero h

theorem joinLocalEq_ne_zero {C : ℕ} {R : Subalgebra k K} (hR : R ∈ d.joinIdealBlowup C) : d.joinLocalEq R ≠ 0 := by
  unfold joinLocalEq; split_ifs
  · exact d.localEq₀_ne_zero (d.joinIdealBlowup_dominates_V₀ hR)
  · exact d.localEq₁_ne_zero (d.joinIdealBlowup_dominates_V₁ hR)

theorem val_joinLocalEq {C : ℕ} {R E : Subalgebra k K} (hR : R ∈ d.joinIdealBlowup C) (hE : E ∈ d.joinIdealBlowup C) (hRE : R ≤ E)
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K)) :
    ν (d.joinLocalEq R) = min (ν (d.localEq₀ E)) (ν (d.localEq₁ E)) := by
  have hEl := d.isLocalSubalgebra_of_mem_joinIdealBlowup hE
  have e0 : ν (d.localEq₀ R) = ν (d.localEq₀ E) := d.val_localEq₀_of_le hEl (d.joinIdealBlowup_dominates_V₀ hR) (d.joinIdealBlowup_dominates_V₀ hE) hRE hν
  have e1 : ν (d.localEq₁ R) = ν (d.localEq₁ E) := d.swap.val_localEq₀_of_le hEl (d.joinIdealBlowup_dominates_V₁ hR) (d.joinIdealBlowup_dominates_V₁ hE) hRE hν
  rw [← e0, ← e1]
  have h0 := d.localEq₀_ne_zero (d.joinIdealBlowup_dominates_V₀ hR)
  have h1 := d.localEq₁_ne_zero (d.joinIdealBlowup_dominates_V₁ hR)
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν h0
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν h1
  unfold joinLocalEq
  split_ifs with hq
  · have v := (mem_iff_val_nonneg hν _).1 (hRE hq)
    rw [div_eq_mul_inv, AddValuation.map_mul, hb, val_inv_eq_neg_intCast ν ha] at v
    have : (0 : ℤ) ≤ b + -a := by exact_mod_cast v
    rw [ha, hb]; exact (min_eq_left (by exact_mod_cast (show a ≤ b by omega))).symm
  · have hq' : d.localEq₀ R / d.localEq₁ R ∈ R := (d.localEq_div_mem_or_div_mem hR).resolve_left hq
    have v := (mem_iff_val_nonneg hν _).1 (hRE hq')
    rw [div_eq_mul_inv, AddValuation.map_mul, ha, val_inv_eq_neg_intCast ν hb] at v
    have : (0 : ℤ) ≤ a + -b := by exact_mod_cast v
    rw [ha, hb]; exact (min_eq_right (by exact_mod_cast (show b ≤ a by omega))).symm

theorem one_mem_pull_β_of_inLogCanonicalLocus {W' : Model k K} (hO : LiesOver W' d.W) {E : Subalgebra k K} (hE : E ∈ W') (hEl : IsLocalSubalgebra E)
    {OX : Subalgebra k K} (hOX : OX ∈ d.X) (hdOX : Dominates E OX) (hlc : InLogCanonicalLocus k d.D OX) :
    (1 : K) ∈ pullback d.W d.β E := by
  obtain ⟨RW, hRW, hdW⟩ := hO E hE
  obtain ⟨OX', hOX', hdX⟩ := exists_centre_of_isPrincipalizingBlowupModel d.isPrincipalizingBlowupModel_W hRW
  have e : OX = OX' := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_X hOX hOX' hEl hdOX (dominates_trans' hdW hdX)
  subst e
  have hπ : (1 : K) ∈ nonGoodLocusIdeal d.D d.X OX := by
    by_contra hn; exact ((d.xGood.2.2.1 OX hOX).2 hn) hlc
  have hpw : (1 : K) ∈ nonGoodIdealPullback d.D d.X RW := Submodule.subset_span ⟨OX, hOX, hdX, hπ⟩
  obtain ⟨-, n, hn⟩ := d.isFrameA.2.2.1 RW hRW hpw
  rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq d.isVariety_W d.isCoherentIdeal_β hRW] at hn
  exact Submodule.subset_span ⟨RW, hRW, hdW, hn⟩

theorem orderOfDerivationLE_localEq₀ {R : Subalgebra k K} (hRl : IsLocalSubalgebra R) (hR : ∃ R₀ ∈ d.V₀, Dominates R R₀)
    (hZ : ∃ OX ∈ d.X, Dominates R OX ∧ ¬ InLogCanonicalLocus k d.D OX) {μ : AddValuation K (WithTop ℤ)}
    (hμ : IsDivisorial k μ) (hμR : ValuationDominates μ (R : Set K)) {OX : Subalgebra k K} (hOX : OX ∈ d.X)
    (hμOX : ValuationDominates μ (OX : Set K)) {l : K} (hl : IsLocalGeneratorAt k d.D OX l) :
    OrderOfDerivationLE μ (fun a => l * d.D a) d.m (μ (d.localEq₀ R)) := by
  obtain ⟨-, m₀, hm₀, hEq₀, hL₀⟩ := d.isPreGood_V₀
  obtain ⟨hR₀, hdR₀⟩ := d.pointBelow₀_spec hR
  obtain ⟨g', hg'⟩ := hEq₀ _ hR₀
  have hμR₀ := valuationDominates_of_dominates_down hμR hdR₀
  obtain ⟨OX₁, hOX₁, hdX, hnlc⟩ := hZ
  obtain ⟨OX₀, hOX₀, hd0⟩ := exists_centre_of_isPrincipalizingBlowupModel d.isPrincipalizingBlowupModel_blowup₀ (d.V₀_subset_blowup₀ hR₀)
  have e : OX₀ = OX₁ := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_X hOX₀ hOX₁ hRl (dominates_trans' hdR₀ hd0) hdX
  subst e
  have hZ₀ : d.pointBelow₀ R ∈ preimageNonGoodLocus d.D d.X d.blowup₀ := ⟨d.V₀_subset_blowup₀ hR₀, OX₀, hOX₀, hd0, hnlc⟩
  have h := hL₀ μ hμ _ hR₀ hμR₀ hZ₀ OX hOX hμOX l hl g' hg'
  exact orderOfDerivationLE_of_orderOfDerivationLE_isDeltaLocalEquation d.xGood d.isPrincipalizingBlowupModel_blowup₀ (d.V₀_subset_blowup₀ hR₀) d.m_pos hm₀ (d.localEq₀_spec hR) hg' hμR₀ h

theorem mem_spec_of_le {W'' V : Model k K} (hW'' : IsNormalVariety W'') (hVW : V ⊆ W'') {B : Subalgebra k K}
    (hB : ∀ R' ∈ spec B, R' ∈ V) {E : Subalgebra k K} (hE : E ∈ W'') (hBE : B ≤ E) : E ∈ spec B := by
  have hEl := Seeing.isLocalSubalgebra_of_mem_isVariety hW'' hE
  obtain ⟨Q, ⟨hQ, hdQ⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hEl hBE
  have := (ChartProperties.normalVarietyProperties k).dom_eq hW'' hE (hVW (hB Q hQ)) hEl (Seeing.dominates_refl E) hdQ
  rw [this]; exact hQ

theorem exists_isFrameBlowupModel_isPreGood_joinIdealBlowup (hDvr : DvrExtendsToIntegralClosure.{u}) (hSp : ChartsWithGeneratorCover.{u}) {C : ℕ} (hI : IsCoherentIdeal d.joinOpen (d.joinIdeal C))
    (hCos : IsCosupportedIn d.joinOpen (d.joinIdeal C) (pullback d.W d.β)) :
    ∃ W'' : Model k K, IsFrameBlowupModel d.W d.β W'' ∧ IsOpenSubspace (d.joinIdealBlowup C) W'' ∧ IsPreGood d.D d.X W'' (d.joinIdealBlowup C) ∧
      ∀ R'' ∈ d.joinIdealBlowup C, ∀ R₀ ∈ d.V₀, Dominates R'' R₀ → ∀ R₁ ∈ d.V₁, Dominates R'' R₁ → ∀ G₀ G₁ : K,
        IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R₀ G₀ → IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R₁ G₁ →
        (G₁ / G₀ ∈ R'' ∨ G₀ / G₁ ∈ R'') ∧ (G₁ / G₀ ∈ R'' → IsDeltaLocalEquation d.D d.X W'' d.m R'' G₀) ∧
        (G₀ / G₁ ∈ R'' → IsDeltaLocalEquation d.D d.X W'' d.m R'' G₁) := by
  classical
  obtain ⟨dd₀, hEXT⟩ := idealExtensionFromOpenToBModel k K d.D d.X d.W d.β d.xGood d.isFrameA (mulIdeal d.J₀ d.J₁) d.isFrameSupportedIdeal_mulIdeal_J₀_J₁ d.joinOpen d.isOpenIn_joinOpen (d.joinIdeal C) hI hCos
  obtain ⟨hJ'B, -, -, hopen, -, -⟩ := hEXT dd₀ le_rfl
  generalize extendByClosure (normalizedBlowup d.W (mulIdeal d.J₀ d.J₁))
    (mulIdeal (powIdeal (pullback d.W (mulIdeal d.J₀ d.J₁)) dd₀) (extendByClosure d.joinOpen (d.joinIdeal C))) = J' at hJ'B hopen
  have hB'' : IsFrameSupportedIdeal d.W d.β (mulIdeal (mulIdeal d.J₀ d.J₁) J') := FrameOfVariety.isFrameSupportedIdeal_mulIdeal d.isVariety_W d.isFrameSupportedIdeal_mulIdeal_J₀_J₁ hJ'B
  set W'' := normalizedBlowup d.W (mulIdeal (mulIdeal d.J₀ d.J₁) J') with hW''def
  have hopen' : IsOpenSubspace (d.joinIdealBlowup C) W'' := hopen
  have model'' : IsPrincipalizingBlowupModel d.D d.X W'' := (bModelIsModelDominatesBoth k K d.D d.X d.W d.β d.xGood d.isFrameA _ hB'').1.1
  have var'' : IsNormalVariety W'' := isVariety_of_isPrincipalizingBlowupModel d.isVariety_X model''
  have over'' : LiesOver W'' d.W := ((ChartProperties.normalizedBlowupChartDescription k).var d.isVariety_W hB''.1).2.1.1

  let cE : Subalgebra k K → ℤ := fun E =>
    if h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) then
      WithTop.untopD 0 ((Classical.choose h) (d.joinLocalEq E)) else 0
  have hcE : ∀ E, E ∈ d.joinIdealBlowup C → ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ν (d.joinLocalEq E) = (cE E : WithTop ℤ) := by
    intro E hEV ν hν
    have hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) := ⟨ν, hν⟩
    simp only [cE, dif_pos hex]
    rw [isNormalizedValuationOf_unique hν (Classical.choose_spec hex)]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero (Classical.choose hex) (d.joinLocalEq_ne_zero hEV)
    rw [ha, WithTop.untopD_coe]

  have hspec : ∀ E ∈ d.joinIdealBlowup C, IsPoint E → ∀ (A₀ A₁ : Subalgebra k K), IsAffineChart A₀ → spec A₀ ⊆ d.V₀ → IsAffineChart A₁ →
      spec A₁ ⊆ d.V₁ → ∀ G₀ G₁ : K, (∀ R ∈ spec A₀, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R G₀) →
      (∀ R ∈ spec A₁, IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R G₁) → A₀ ≤ E → A₁ ≤ E → ∀ x : K, (x = G₁ / G₀ ∨ x = G₀ / G₁) →
      x ∈ E → E ∈ spec (normalization (Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {x}))) := by
    intro E hEV hEpt A₀ A₁ hA₀ hA₀V hA₁ hA₁V G₀ G₁ hG₀ hG₁ hA₀E hA₁E x hx hxE
    refine mem_spec_of_le var'' hopen'.1 (d.mem_joinIdealBlowup_of_mem_spec_normalize hI hA₀ hA₀V hG₀ hA₁ hA₁V hG₁ hx) (hopen'.1 hEV) ?_
    refine normalize_le_normal ?_ ((ChartProperties.subalgebraSpectrumProperties k).pt hEpt).2.1
    rw [Algebra.adjoin_le_iff]
    rintro y ((hy | hy) | hy)
    · exact hA₀E hy
    · exact hA₁E hy
    · rw [Set.mem_singleton_iff.1 hy]; exact hxE
  have hL := preGoodOfOrderBoundsOnDivisor k K d.D d.X W'' (d.joinIdealBlowup C) d.isVariety_X model'' hopen' d.m d.m_pos cE d.joinLocalEq ?h1 ?h2 ?hR ?hL
  case h1 =>
    intro E hE hEV hEZ
    by_cases hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K)
    · obtain ⟨ν, hν⟩ := hex
      have hEl := d.isLocalSubalgebra_of_mem_joinIdealBlowup hEV
      obtain ⟨OX, hOX, hdOX⟩ := exists_centre_of_isPrincipalizingBlowupModel model'' hE.1
      have hlc : InLogCanonicalLocus k d.D OX := by
        by_contra hn; exact hEZ ⟨hE.1, OX, hOX, hdOX, hn⟩
      have h1 := d.one_mem_pull_β_of_inLogCanonicalLocus over'' hE.1 hEl hOX hdOX hlc
      have hEW := (d.mem_W_of_one_mem_pull_β hB'' hE.1 h1).1
      have v0 := d.val_localEq₀_eq_zero_of_inLogCanonicalLocus hEW hE.2 (d.joinIdealBlowup_dominates_V₀ hEV) hν hOX hdOX hlc
      have v1 := d.swap.val_localEq₀_eq_zero_of_inLogCanonicalLocus hEW hE.2 (d.joinIdealBlowup_dominates_V₁ hEV) hν hOX hdOX hlc
      have hv : ν (d.joinLocalEq E) = 0 := by
        unfold joinLocalEq; split_ifs
        · exact v0
        · exact v1
      have := hcE E hEV ν hν
      rw [hv] at this
      exact_mod_cast this.symm
    · simp only [cE, dif_neg hex]
  case h2 =>
    intro R hR
    refine ⟨d.joinLocalEq_ne_zero hR, fun E hE hRE ν hν => ?_⟩
    have hEV : E ∈ d.joinIdealBlowup C := mem_open_of_generisation var'' hopen' hR hE.1 hRE
    rw [d.val_joinLocalEq hR hEV hRE hν, ← d.val_joinLocalEq hEV hEV le_rfl hν, hcE E hEV ν hν]
  case hR =>
    intro E hE hEV hEZ ν hν OX hOX hνOX l hl f hf
    have hEpt : IsPoint E := Seeing.isPoint_of_mem_isVariety var'' hE.1
    rw [← hcE E hEV ν hν]
    have hZ : ∃ OX ∈ d.X, Dominates E OX ∧ ¬ InLogCanonicalLocus k d.D OX := hEZ.2
    unfold joinLocalEq
    split_ifs with hq
    · refine d.nsmul_val_add_val_localEq₀_le hDvr hSp hEpt hE.2 (d.joinIdealBlowup_dominates_V₀ hEV) (d.joinIdealBlowup_dominates_V₁ hEV) hZ hq ?_ hν hOX hνOX hl f hf
      intro A₀ A₁ hA₀ hA₀V hA₁ hA₁V G₀ G₁ hG₀ hG₁ hA₀E hA₁E hx
      exact hspec E hEV hEpt A₀ A₁ hA₀ hA₀V hA₁ hA₁V G₀ G₁ hG₀ hG₁ hA₀E hA₁E _ (Or.inl rfl) hx
    · have hq' : d.localEq₀ E / d.localEq₁ E ∈ E := (d.localEq_div_mem_or_div_mem hEV).resolve_left hq
      refine d.swap.nsmul_val_add_val_localEq₀_le hDvr hSp hEpt hE.2 (d.joinIdealBlowup_dominates_V₁ hEV) (d.joinIdealBlowup_dominates_V₀ hEV) hZ hq' ?_ hν hOX hνOX hl f hf
      intro A₀ A₁ hA₀ hA₀V hA₁ hA₁V G₀ G₁ hG₀ hG₁ hA₀E hA₁E hx
      have := hspec E hEV hEpt A₁ A₀ hA₁ hA₁V hA₀ hA₀V G₁ G₀ hG₁ hG₀ hA₁E hA₀E _ (Or.inr rfl) hx
      rwa [Set.union_comm (A₁ : Set K) (A₀ : Set K)] at this
  case hL =>
    intro μ hμ R hR hμR hRZ OX hOX hμOX l hl
    have hRl := d.isLocalSubalgebra_of_mem_joinIdealBlowup hR
    unfold joinLocalEq
    split_ifs with hq
    · exact d.orderOfDerivationLE_localEq₀ hRl (d.joinIdealBlowup_dominates_V₀ hR) hRZ.2 hμ hμR hOX hμOX hl
    · exact d.swap.orderOfDerivationLE_localEq₀ hRl (d.joinIdealBlowup_dominates_V₁ hR) hRZ.2 hμ hμR hOX hμOX hl
  refine ⟨W'', ⟨_, hB'', rfl⟩, hopen', hL.1, ?_⟩
  intro R'' hR'' R₀ hR₀ hd₀ R₁ hR₁ hd₁ G₀ G₁ hG₀ hG₁
  have hRl := d.isLocalSubalgebra_of_mem_joinIdealBlowup hR''
  have ex₀ := d.joinIdealBlowup_dominates_V₀ hR''
  have ex₁ := d.joinIdealBlowup_dominates_V₁ hR''
  have e₀ : R₀ = d.pointBelow₀ R'' := d.eq_pointBelow₀ hRl ex₀ (d.V₀_subset_blowup₀ hR₀) hd₀
  have e₁ : R₁ = d.pointBelow₁ R'' := d.swap.eq_pointBelow₀ hRl ex₁ (d.swap.V₀_subset_blowup₀ hR₁) hd₁
  rw [e₀] at hG₀; rw [e₁] at hG₁
  obtain ⟨u0, u0'⟩ := d.div_mem_of_isDeltaLocalEquation_blowup₀ (d.V₀_subset_blowup₀ (d.pointBelow₀_spec ex₀).1) hG₀ (d.localEq₀_spec ex₀)
  obtain ⟨u1, u1'⟩ := d.swap.div_mem_of_isDeltaLocalEquation_blowup₀ (d.swap.V₀_subset_blowup₀ (d.swap.pointBelow₀_spec ex₁).1) hG₁ (d.localEq₁_spec ex₁)
  have hle0 : d.pointBelow₀ R'' ≤ R'' := (d.pointBelow₀_spec ex₀).2.1
  have hle1 : d.pointBelow₁ R'' ≤ R'' := (d.swap.pointBelow₀_spec ex₁).2.1
  replace u0 := hle0 u0; replace u0' := hle0 u0'; replace u1 := hle1 u1; replace u1' := hle1 u1'
  have hg0 := d.localEq₀_ne_zero ex₀
  have hg1 := d.localEq₁_ne_zero ex₁
  have hG₀0 := hG₀.1
  have hG₁0 := hG₁.1
  have hT := hL.2 R'' hR''
  have i1 : G₁ / G₀ = G₁ / d.localEq₁ R'' * (d.localEq₁ R'' / d.localEq₀ R'') * (d.localEq₀ R'' / G₀) := by field_simp
  have i2 : G₀ / G₁ = G₀ / d.localEq₀ R'' * (d.localEq₀ R'' / d.localEq₁ R'') * (d.localEq₁ R'' / G₁) := by field_simp
  have i3 : d.localEq₁ R'' / d.localEq₀ R'' = d.localEq₁ R'' / G₁ * (G₁ / G₀) * (G₀ / d.localEq₀ R'') := by field_simp
  have i4 : G₁ / d.localEq₀ R'' = G₁ / d.localEq₁ R'' * (d.localEq₁ R'' / d.localEq₀ R'') := by field_simp
  have i5 : d.localEq₀ R'' / G₁ = d.localEq₀ R'' / G₀ * (G₀ / G₁) := by field_simp
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rcases d.localEq_div_mem_or_div_mem hR'' with hq | hq
    · left; rw [i1]; exact R''.mul_mem (R''.mul_mem u1 hq) u0'
    · right; rw [i2]; exact R''.mul_mem (R''.mul_mem u0 hq) u1'
  · have hq : d.localEq₁ R'' / d.localEq₀ R'' ∈ R'' := by rw [i3]; exact R''.mul_mem (R''.mul_mem u1' h) u0
    have ht : d.joinLocalEq R'' = d.localEq₀ R'' := by unfold joinLocalEq; rw [if_pos hq]
    rw [ht] at hT
    exact isDeltaLocalEquation_of_ratio_unit hT hG₀0 u0 u0'
  · by_cases hq : d.localEq₁ R'' / d.localEq₀ R'' ∈ R''
    · have ht : d.joinLocalEq R'' = d.localEq₀ R'' := by unfold joinLocalEq; rw [if_pos hq]
      rw [ht] at hT
      refine isDeltaLocalEquation_of_ratio_unit hT hG₁0 ?_ ?_
      · rw [i4]; exact R''.mul_mem u1 hq
      · rw [i5]; exact R''.mul_mem u0' h
    · have ht : d.joinLocalEq R'' = d.localEq₁ R'' := by unfold joinLocalEq; rw [if_neg hq]
      rw [ht] at hT
      exact isDeltaLocalEquation_of_ratio_unit hT hG₁0 u1 u1'

end
end JoinDatum

theorem joinOfPreGoodOpensPreGood_of_dvrExtendsToIntegralClosure_chartsWithGeneratorCover (hDvr : DvrExtendsToIntegralClosure.{u}) (hSp : ChartsWithGeneratorCover.{u}) : JoinOfPreGoodOpensPreGood.{u} := by
  intro k K _ _ _ _ D X W β hX hF J₀ J₁ hJ₀ hJ₁ V₀ V₁ hV₀ hV₁ hS₀ hS₁ m hm hE₀ hE₁
  let d : JoinDatum k K := ⟨D, X, W, β, J₀, J₁, V₀, V₁, m, hX, hF, hJ₀, hJ₁, hV₀, hV₁, hS₀, hS₁, hm, hE₀, hE₁⟩
  refine ⟨fun R hR h1 R₀ hR₀ hd₀ R₁ hR₁ hd₁ G₀ G₁ hG₀ hG₁ => d.isUnitIn_div_of_one_mem_pull_β hR h1 hR₀ hd₀ hR₁ hd₁ hG₀ hG₁, ?_⟩
  obtain ⟨C₀₀, hC⟩ := d.joinIdeal_isCoherentIdeal_isCosupportedIn hSp
  refine ⟨C₀₀, fun C₀ hC₀ => ?_⟩
  obtain ⟨hI, hCos⟩ := hC C₀ hC₀
  exact ⟨hI, hCos, d.exists_isFrameBlowupModel_isPreGood_joinIdealBlowup hDvr hSp hI hCos⟩

end Foliation.Curves.GlobalStep
