import Desingularization.WeakFactorization.ToricTowers.WeightIdeal.BaseWeightIdeal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan WeightIdeal

universe u

namespace WeightIdeal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem exists_chart_base [PerfectField k] (hC : GoodChartOfIsChartAt k) (hO : WeightedIdealLocallyPrincipal k) (S : WallSideData k K L)
    (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (hH : TowerHypotheses S T r) (w : ℕ) {R0 : Subalgebra k K} (hR0 : R0 ∈ T.last) :
    ∃ A : Subalgebra k K, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ R0 ∈ _root_.Desingularization.LogRegularModels.spec A ∧ _root_.Desingularization.LogRegularModels.spec A ⊆ T.last ∧
      ∃ ν ∈ A, ν ≠ 0 ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, baseWeightIdeal S T r w R = _root_.Desingularization.LogRegularModels.spanIn R {ν} := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨A₁, hA₁, hR0₁, hA₁T, β₁, hβ₁, h₁⟩ := hO K L S T r hH R0 hR0 (w : ℤ)
  obtain ⟨A₂, hA₂, hR0₂, hA₂T, β₂, hβ₂, h₂⟩ := hO K L S T r hH R0 hR0 (-(S.bound : ℤ))
  obtain ⟨f, hf, g, hg, hfu, hgu, hfg⟩ := hB.refine hA₁ hA₂ hR0₁ hR0₂
  have hc₁ := hB.away_chart hA₁ hf hfu.2.1
  have hc₂ := hB.away_chart hA₂ hg hgu.2.1
  have sub₁ : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f), R ∈ _root_.Desingularization.LogRegularModels.spec A₁ := by
    intro R hR
    rw [hc₁.2] at hR
    exact hR.1
  have sub₂ : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f), R ∈ _root_.Desingularization.LogRegularModels.spec A₂ := by
    intro R hR
    rw [hfg, hc₂.2] at hR
    exact hR.1
  have key : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f),
      baseWeightIdeal S T r w R = _root_.Desingularization.LogRegularModels.spanIn R {β₁ ^ S.bound * β₂ ^ w} ∧ β₁ ^ S.bound * β₂ ^ w ∈ R := fun R hR =>
    baseWeightIdeal_eq_of_twist_generators hC S T r hH w (hA₁T (sub₁ R hR)) (h₁ R (sub₁ R hR)) (h₂ R (sub₂ R hR))
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f, hc₁.1, ?_, fun R hR => hA₁T (sub₁ R hR), β₁ ^ S.bound * β₂ ^ w,
    hB.mem_local.mpr fun R hR => (key R hR).2, mul_ne_zero (pow_ne_zero _ hβ₁) (pow_ne_zero _ hβ₂), fun R hR => (key R hR).1⟩
  rw [hc₁.2]
  exact ⟨hR0₁, hfu⟩

theorem baseWeightIdeal_is_ideal_sheaf [PerfectField k] (hC : GoodChartOfIsChartAt k) (hO : WeightedIdealLocallyPrincipal k) (S : WallSideData k K L)
    (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (hH : TowerHypotheses S T r) (w : ℕ) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal T.last (baseWeightIdeal S T r w) := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k hB hG
  refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isIdealSheaf_of_locally_generated hB hG hV ?_
  intro R0 hR0
  obtain ⟨A, hA, hR0A, -, ν, hνA, hν0, hBν⟩ := exists_chart_base hC hO S T r hH w hR0
  exact ⟨A, {ν}, hA, hR0A, ⟨Set.singleton_subset_iff.2 hνA, hBν⟩, ν, rfl, hν0⟩

theorem mul_inv_mem_of_mem_span {R0 R : Subalgebra k K} (h : R0 ≤ R) {G : Set K} {t : K} (hG : ∀ g ∈ G, g * t⁻¹ ∈ R) :
    ∀ a ∈ Submodule.span R0 G, a * t⁻¹ ∈ R := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul]
    exact R.add_mem hx hy
  | smul c x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact R.mul_mem (h c.2) hx

theorem pow_mul_inv_pow_mem {R0 R : Subalgebra k K} (h : R0 ≤ R) {G : Set K} {t : K} (hG : ∀ g ∈ G, g * t⁻¹ ∈ R) (n : ℕ) :
    ∀ a ∈ ((Submodule.span R0 G) ^ n : Submodule R0 K), a * (t ^ n)⁻¹ ∈ R := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, Submodule.mem_one] at ha
    obtain ⟨c, rfl⟩ := ha
    simpa using h c.2
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      have e : x * y * (t ^ (n + 1))⁻¹ = (x * (t ^ n)⁻¹) * (y * t⁻¹) := by
        rw [pow_succ, mul_inv]
        ring
      rw [e]
      exact R.mul_mem (ih x hx) (mul_inv_mem_of_mem_span h hG y hy)
    · intro x y hx hy
      rw [add_mul]
      exact R.add_mem hx hy

end WeightIdeal

private theorem spanIn_spanIn_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {R0 R : Subalgebra k K} (h : R0 ≤ R) (s : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R0 s) = _root_.Desingularization.LogRegularModels.spanIn R s := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Submodule.span R0 s := hx
    clear hx
    show x ∈ Submodule.span R s
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact (Submodule.span R s).zero_mem
    | add y z _ _ hy hz => exact (Submodule.span R s).add_mem hy hz
    | smul c y _ hy =>
      have e : c • y = (⟨(c : K), h c.2⟩ : R) • y := rfl
      rw [e]
      exact (Submodule.span R s).smul_mem _ hy
  · exact Submodule.span_mono Submodule.subset_span

private theorem spanIn_singleton_congr_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {R0 R : Subalgebra k K} (h : R0 ≤ R) {a b : K}
    (hab : _root_.Desingularization.LogRegularModels.spanIn R0 {a} = _root_.Desingularization.LogRegularModels.spanIn R0 {b}) : _root_.Desingularization.LogRegularModels.spanIn R {a} = _root_.Desingularization.LogRegularModels.spanIn R {b} := by
  rw [← spanIn_spanIn_of_le h, hab, spanIn_spanIn_of_le h]

private theorem spanIn_eq_singleton_of_subset {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {s : Set K} {t : K} (ht : t ∈ s)
    (hs : s ⊆ _root_.Desingularization.LogRegularModels.spanIn R {t}) : _root_.Desingularization.LogRegularModels.spanIn R s = _root_.Desingularization.LogRegularModels.spanIn R {t} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hs ⊢
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 hs
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 ht)

private theorem spanIn_pow_mul_eq {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {t μ ν : K} (b : ℕ)
    (hμ : _root_.Desingularization.LogRegularModels.spanIn R {μ} = _root_.Desingularization.LogRegularModels.spanIn R {ν}) :
    _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ g ∈ _root_.Desingularization.LogRegularModels.spanIn R {t}, f = g ^ b * μ} = _root_.Desingularization.LogRegularModels.spanIn R {t ^ b * ν} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hμ ⊢
  have hμν : μ ∈ Submodule.span R {ν} := by
    rw [← SetLike.mem_coe, ← hμ]
    exact Submodule.subset_span (Set.mem_singleton μ)
  have hνμ : ν ∈ Submodule.span R {μ} := by
    rw [← SetLike.mem_coe, hμ]
    exact Submodule.subset_span (Set.mem_singleton ν)
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hμν
  obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 hνμ
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨g, hg, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (show g ∈ Submodule.span R {t} from hg)
    refine Submodule.mem_span_singleton.2 ⟨c ^ b * d, ?_⟩
    rw [← hd]
    simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
    ring
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hmem : t ^ b * μ ∈ Submodule.span R {f | ∃ g ∈ (Submodule.span R {t} : Set K), f = g ^ b * μ} :=
      Submodule.subset_span ⟨t, Submodule.subset_span (Set.mem_singleton t), rfl⟩
    have e2 : t ^ b * ν = e • (t ^ b * μ) := by
      rw [← he]
      simp only [Subalgebra.smul_def, smul_eq_mul]
      ring
    rw [SetLike.mem_coe, e2]
    exact Submodule.smul_mem _ _ hmem

private theorem pullback_eq_of_dominates {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {R R0 : Subalgebra k K} (hRl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR0 : R0 ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) :
    _root_.Desingularization.LogRegularModels.pullback W J R = _root_.Desingularization.LogRegularModels.spanIn R (J R0) := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, hR1, hd1, hf⟩
    rwa [hV.dom_eq hW hR1 hR0 hRl hd1 hd] at hf
  · intro hf
    exact ⟨R0, hR0, hd, hf⟩

theorem tower_weight_ideal_is_ideal_sheaf_of (k : Type u) [Field k] [PerfectField k] (hC : GoodChartOfIsChartAt k) (hO : WeightedIdealLocallyPrincipal k)
    (hII : GradedIdealIsIdealSheaf k) : TowerWeightIdealIsIdealSheaf k := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hG := Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hB
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k hB hG
  intro K L _ _ _ _ S T r X D hH hX hOv hTr Sg hSg hcard hP w hw
  have hTn : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hH.regular_variety_stages (Fin.last T.length)).2
  have hSgne : Sg.Nonempty := by
    rw [← Finset.card_pos]
    have := hH.lt_card_weights
    omega
  have hGc := hII K L S T r hH Sg hSg hSgne (w : ℤ)
  refine Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.isIdealSheaf_of_locally_generated hB hG hV ?_
  intro R hR
  obtain ⟨x, hx, R0, hR0, -, hRR0, hR0x, a, ha, hPeq, hTeq⟩ := exists_anchor_at_point S T r X D hH hX hOv hTr hR
  obtain ⟨A0, hA0, hR0A0, hA0T, ν, hνA0, hν0, hBν⟩ := exists_chart_base hC hO S T r hH w hR0
  obtain ⟨S1, hS1fin, hS1A0, ⟨f1, hf1S1, hf10⟩, hGS1⟩ := hGc A0 hA0 hA0T
  obtain ⟨γ, hγ⟩ := (hP w hw R hR).1
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  have hRl := (hB.spec_iff.1 hRA).1
  have hA0R : A0 ≤ R := le_trans (hB.spec_iff.1 hR0A0).2.1 hRR0.1
  have hPR : pulledGradedIdeal S T Sg (w : ℤ) R = _root_.Desingularization.LogRegularModels.spanIn R S1 := by
    unfold pulledGradedIdeal
    rw [pullback_eq_of_dominates hV hTn _ hRl hR0 hRR0, hGS1 R0 hR0A0, spanIn_spanIn_of_le hRR0.1]
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    have h1 : f1 ∈ _root_.Desingularization.LogRegularModels.spanIn R S1 := Submodule.subset_span hf1S1
    rw [← hPR, hγ] at h1
    have h2 : f1 ∈ Submodule.span R ({0} : Set K) := h1
    rw [Submodule.span_singleton_eq_bot.2 rfl] at h2
    exact hf10 ((Submodule.mem_bot _).1 h2)
  obtain ⟨t, htS1, ht0, hSt⟩ := hB.gen_of_princ hRl hγ0 (hPR.symm.trans hγ)
  have hq : ∀ s ∈ S1, s / t ∈ R := by
    intro s hs
    have h1 : s ∈ _root_.Desingularization.LogRegularModels.spanIn R S1 := Submodule.subset_span hs
    rw [hSt] at h1
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (show s ∈ Submodule.span R {t} from h1)
    rw [← hc, Subalgebra.smul_def, smul_eq_mul, mul_div_assoc, div_self ht0, mul_one]
    exact c.2
  obtain ⟨F0, hF0⟩ := hA0.1
  have hF0R : (↑F0 : Set K) ⊆ R := fun y hy => hA0R (hF0 ▸ Algebra.subset_adjoin hy)
  have hTqfin : ((fun s => s / t) '' S1 ∪ (↑F0 : Set K)).Finite := (hS1fin.image _).union F0.finite_toSet
  have hTqR : (fun s => s / t) '' S1 ∪ (↑F0 : Set K) ⊆ R := by
    rintro y (⟨s, hs, rfl⟩ | hy)
    · exact hq s hs
    · exact hF0R hy
  obtain ⟨f, hfA, hfu, hTqf⟩ := hB.spread hRA hTqfin hTqR
  have hc := hB.away_chart hA hfA hfu.2.1
  have hA0A' : A0 ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
    rw [← hF0]
    exact Algebra.adjoin_le (fun y hy => hTqf (Or.inr hy))
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A f, {t ^ S.bound * ν}, hc.1, ?_, ⟨?_, ?_⟩, t ^ S.bound * ν, rfl, mul_ne_zero (pow_ne_zero _ ht0) hν0⟩
  · rw [hc.2]
    exact ⟨hRA, hfu⟩
  · rw [Set.singleton_subset_iff]
    exact (Desingularization.SemistableReduction.BirationalAlgebra.away A f).mul_mem ((Desingularization.SemistableReduction.BirationalAlgebra.away A f).pow_mem (hA0A' (hS1A0 htS1)) _) (hA0A' hνA0)
  · intro R' hR'
    have hR'A : R' ∈ _root_.Desingularization.LogRegularModels.spec A := by
      have h1 := hR'
      rw [hc.2] at h1
      exact h1.1
    have hR'X := hAX hR'A
    have hR'l := (hB.spec_iff.1 hR').1
    have hA'R' : Desingularization.SemistableReduction.BirationalAlgebra.away A f ≤ R' := (hB.spec_iff.1 hR').2.1
    have hA0R' : A0 ≤ R' := le_trans hA0A' hA'R'
    obtain ⟨R1, ⟨hR1A0, hR'R1⟩, -⟩ := hB.centre hR'l hA0R'
    obtain ⟨x', hx', R0', hR0', -, hR'R0', hR0'x', a', ha', hPeq', hTeq'⟩ := exists_anchor_at_point S T r X D hH hX hOv hTr hR'X
    have hE : R0' = R1 := hV.dom_eq hTn hR0' (hA0T hR1A0) hR'l hR'R0' hR'R1
    rw [← hE] at hR1A0
    have hR0'loc : IsLocalRing R0' := hB.loc_iff.1 (hB.spec_iff.1 hR1A0).1
    have hb := baseWeightIdeal_eq S T r w hR0'loc hx' hR0'x' ha'
    rw [hBν R0' hR1A0] at hb
    have hμ := spanIn_singleton_congr_of_le hR'R0'.1 hb.symm
    have hPR' : pulledGradedIdeal S T Sg (w : ℤ) R' = _root_.Desingularization.LogRegularModels.spanIn R' {t} := by
      unfold pulledGradedIdeal
      rw [pullback_eq_of_dominates hV hTn _ hR'l hR0' hR'R0', hGS1 R0' hR1A0, spanIn_spanIn_of_le hR'R0'.1]
      refine spanIn_eq_singleton_of_subset htS1 ?_
      intro s hs
      have hst : s / t ∈ R' := hA'R' (hTqf (Or.inl ⟨s, hs, rfl⟩))
      have h3 := Submodule.smul_mem (Submodule.span R' ({t} : Set K)) (⟨s / t, hst⟩ : R') (Submodule.subset_span (Set.mem_singleton t))
      rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ s ht0] at h3
      exact h3
    rw [hTeq' Sg w, ← hPeq' Sg (w : ℤ), hPR']
    exact spanIn_pow_mul_eq S.bound hμ

end Desingularization.WeakFactorization.ToricTowers
