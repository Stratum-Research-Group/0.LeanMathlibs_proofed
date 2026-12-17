import Desingularization.WeakFactorization.ToricTowers.MonomialSpan.MonomialSpan
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan

universe u

namespace ChartColon
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem mul_mem_spanIn {R : Subalgebra k K} {U : Set K} {b y : K} (hb : b ∈ R)
    (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R U) :
    b * y ∈ _root_.Desingularization.LogRegularModels.spanIn R U :=
  Submodule.smul_mem _ (⟨b, hb⟩ : R) hy

private theorem mem_spanIn_one {R : Subalgebra k K} {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {1} ↔ x ∈ R := by
  show x ∈ Submodule.span R {(1 : K)} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    show (r : K) * 1 ∈ R
    rw [mul_one]; exact r.2
  · intro hx
    exact ⟨⟨x, hx⟩, show x * 1 = x from mul_one x⟩

theorem exists_mul_pow_of_mem_power {R : Subalgebra k K} (a0 : K) (n : ℕ) {f : K} (hf : f ∈ productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {a0}) n) :
    ∃ r ∈ R, f = r * a0 ^ n := by
  obtain ⟨l, hl, rfl⟩ := hf
  have h : ∀ t, ∃ r : R, r • a0 = l t := fun t => Submodule.mem_span_singleton.mp (hl t)
  choose r hr using h
  refine ⟨∏ t, (r t : K), Subalgebra.prod_mem R (fun t _ => (r t).2), ?_⟩
  calc ∏ t, l t = ∏ t, ((r t : K) * a0) := Finset.prod_congr rfl (fun t _ => (hr t).symm)
    _ = (∏ t, (r t : K)) * a0 ^ n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem pow_mem_power {R : Subalgebra k K} (a0 : K) (n : ℕ) : a0 ^ n ∈ productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {a0}) n := by
  refine ⟨fun _ => a0, fun _ => Submodule.subset_span (Set.mem_singleton a0), ?_⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem mem_spanIn_products_iff {R : Subalgebra k K} {a0 : K} (ha0 : a0 ≠ 0) (n : ℕ) {x : K} :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R
        (productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {a0}) n) ↔
      x * (a0 ^ n)⁻¹ ∈ R := by
  have hspan : Submodule.span R (productsOfLength (_root_.Desingularization.LogRegularModels.spanIn R {a0}) n) =
      Submodule.span R {a0 ^ n} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      obtain ⟨r, hr, rfl⟩ := exists_mul_pow_of_mem_power a0 n hf
      exact Submodule.mem_span_singleton.mpr ⟨⟨r, hr⟩, rfl⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span (pow_mem_power a0 n)
  have hpow : a0 ^ n ≠ 0 := pow_ne_zero n ha0
  show x ∈ Submodule.span R _ ↔ _
  rw [hspan, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    show (r : K) * a0 ^ n * (a0 ^ n)⁻¹ ∈ R
    rw [mul_inv_cancel_right₀ hpow]; exact r.2
  · intro hx
    refine ⟨⟨x * (a0 ^ n)⁻¹, hx⟩, ?_⟩
    show x * (a0 ^ n)⁻¹ * a0 ^ n = x
    rw [inv_mul_cancel_right₀ hpow]

theorem twist_ideal_eq_of_principal {A : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {N : ℕ} {sg v : ℤ} {R : Subalgebra k K} {a0 : K} (ha0 : a0 ≠ 0)
    (hA : A R = _root_.Desingularization.LogRegularModels.spanIn R {a0}) : weightedSections A N sg v R = {g | g ^ N * a0 ^ (-(sg * v)) ∈ R} := by
  ext g
  unfold weightedSections
  rw [hA]
  simp only [Set.mem_ofPred_eq]
  rcases le_or_gt 0 (sg * v) with hm | hm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    rw [hn, Int.toNat_natCast, zpow_neg, zpow_natCast, mem_spanIn_products_iff ha0 n]
    constructor
    · intro h; exact h.1 (Int.natCast_nonneg n)
    · intro h; exact ⟨fun _ => h, fun hlt => absurd hlt (not_lt.mpr (Int.natCast_nonneg n))⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -(sg * v))
    rw [hn, Int.toNat_natCast, zpow_natCast]
    constructor
    · intro h; exact h.2 hm _ (pow_mem_power a0 n)
    · intro h
      refine ⟨fun h0 => absurd h0 (not_le.mpr hm), fun _ f hf => ?_⟩
      obtain ⟨r, hr, rfl⟩ := exists_mul_pow_of_mem_power a0 n hf
      have e : g ^ N * (r * a0 ^ n) = r * (g ^ N * a0 ^ n) := by ring
      rw [e]; exact R.mul_mem hr h

theorem inv_mul_mem_span_of_mem_span_image {R : Subalgebra k K} {c : K} (hc : c ≠ 0) {T : Set K} {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R ((c * ·) '' T)) : c⁻¹ * x ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  have key : ∀ y ∈ Submodule.span R ((c * ·) '' T), c⁻¹ * y ∈ Submodule.span R T := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht, rfl⟩ := hz
      rw [inv_mul_cancel_left₀ hc]
      exact Submodule.subset_span ht
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  exact key x hx

theorem eq_zero_of_mem_span_of_forall_eq_zero {R : Subalgebra k K} {T : Set K} (h : ∀ t ∈ T, t = 0) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R T) :
    x = 0 := by
  have hT : Submodule.span R T = ⊥ := Submodule.span_eq_bot.mpr h
  have hx' : x ∈ Submodule.span R T := hx
  rw [hT, Submodule.mem_bot] at hx'
  exact hx'

theorem isUnit_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at h ⊢
  refine ⟨Subalgebra.prod_mem R (fun i hi => (h i hi).1),
    Finset.prod_ne_zero_iff.mpr (fun i hi => (h i hi).2.1), ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact Subalgebra.prod_mem R (fun i hi => (h i hi).2.2)

private theorem isUnitIn_mul {R : Subalgebra k K} {a b : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2

private theorem isUnitIn_one {R : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.IsUnitIn R 1 := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem prod_mul_mem_spanIn {R : Subalgebra k K} {U : Set K} {s : Finset K} {e : K → K} {t y : K}
    (ht : t ∈ s) (he : ∀ x, e x ∈ R) (h : e t * y ∈ _root_.Desingularization.LogRegularModels.spanIn R U) :
    (∏ x ∈ s, e x) * y ∈ _root_.Desingularization.LogRegularModels.spanIn R U := by
  classical
  rw [← Finset.mul_prod_erase s e ht, mul_comm (e t), mul_assoc]
  exact mul_mem_spanIn (Subalgebra.prod_mem R (fun x _ => he x)) h

theorem exists_finite_twist_generators (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {B : Subalgebra k K} (hBc : Desingularization.LogRegularModels.IsAffineChart B) {c : K} (hc : c ≠ 0) {N : ℕ}
    (hN : 0 < N) : ∃ T : Set K, T.Finite ∧ (∃ t ∈ T, t ≠ 0) ∧ ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B,
      (∀ t ∈ T, t ^ N * c ∈ R) ∧ ∀ g, g ^ N * c ∈ R → g ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hBc' := hBc
  unfold _root_.Desingularization.LogRegularModels.IsAffineChart at hBc'
  obtain ⟨-, hfrac, hnorm⟩ := hBc'
  obtain ⟨a, haB, e, heB, he0, hce⟩ := hfrac c
  have ha0 : a ≠ 0 := by
    rintro rfl; exact hc (by rw [hce, zero_div])
  have hNoeth : IsNoetherianRing B := (hB.chart hBc).1
  have hbound : ∀ g, g ^ (n + 1) * c ∈ B → a * g ∈ B := by
    intro g hg
    apply hnorm
    apply IsIntegral.of_pow (Nat.succ_pos n)
    have hmem : a ^ n * e * (g ^ (n + 1) * c) ∈ B := B.mul_mem (B.mul_mem (B.pow_mem haB n) heB) hg
    have hq : (a * g) ^ (n + 1) = a ^ n * e * (g ^ (n + 1) * c) := by
      rw [hce]; field_simp; ring
    rw [hq]
    exact isIntegral_algebraMap (R := B) (A := K) (x := ⟨_, hmem⟩)
  set M : Set K := {g | g ^ (n + 1) * c ∈ B} with hM
  have hSB : (a * ·) '' M ⊆ (B : Set K) := by
    rintro _ ⟨g, hg, rfl⟩; exact hbound g hg
  obtain ⟨T0, hT0S, hT0fin, hspan⟩ := hB.fin_span hNoeth hSB
  have hTM : ∀ t ∈ (a⁻¹ * ·) '' T0, t ∈ M := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, hg, rfl⟩ := hT0S hy
    show (a⁻¹ * (a * g)) ^ (n + 1) * c ∈ B
    rw [inv_mul_cancel_left₀ ha0]; exact hg
  have himg : (a * ·) '' ((a⁻¹ * ·) '' T0) = T0 := by
    rw [Set.image_image]
    simp only [mul_inv_cancel_left₀ ha0, Set.image_id']
  have hgen : ∀ g ∈ M, g ∈ _root_.Desingularization.LogRegularModels.spanIn B ((a⁻¹ * ·) '' T0) := by
    intro g hg
    have h1 : a * g ∈ _root_.Desingularization.LogRegularModels.spanIn B T0 := by
      rw [hspan]; exact Submodule.subset_span ⟨g, hg, rfl⟩
    rw [← himg] at h1
    have h2 := inv_mul_mem_span_of_mem_span_image ha0 h1
    rwa [inv_mul_cancel_left₀ ha0] at h2
  have heM : e ∈ M := by
    show e ^ (n + 1) * c ∈ B
    have hq : e ^ (n + 1) * c = e ^ n * a := by
      rw [hce]; field_simp; ring
    rw [hq]; exact B.mul_mem (B.pow_mem heB n) haB
  refine ⟨(a⁻¹ * ·) '' T0, hT0fin.image _, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact he0 (eq_zero_of_mem_span_of_forall_eq_zero hcon (hgen e heM))
  · intro R hR
    have hloc := (hB.spec_iff.mp hR).2
    have hBR : ∀ x ∈ B, x ∈ R := fun x hx => (hB.mem_local.mp hx) R hR
    refine ⟨fun t ht => hBR _ (hTM t ht), fun g hg => ?_⟩
    obtain ⟨b, hbB, hbU, hb⟩ := (hB.span_loc hloc).mp (mem_spanIn_one.mpr hg)
    have hb' : b * (g ^ (n + 1) * c) ∈ B := mem_spanIn_one.mp hb
    have hbg : b * g ∈ M := by
      show (b * g) ^ (n + 1) * c ∈ B
      have hq : (b * g) ^ (n + 1) * c = b ^ n * (b * (g ^ (n + 1) * c)) := by ring
      rw [hq]; exact B.mul_mem (B.pow_mem hbB n) hb'
    exact (hB.span_loc hloc).mpr ⟨b, hbB, hbU, hgen _ hbg⟩

theorem exists_finite_colon_generators (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {B : Subalgebra k K} (hBc : Desingularization.LogRegularModels.IsAffineChart B) {T1 T2 : Set K}
    (hT1 : T1.Finite) (hne : ∃ t ∈ T2, t ≠ 0) :
    ∃ S : Set K, S.Finite ∧ S ⊆ B ∧ (∃ f ∈ S, f ≠ 0) ∧
      ∀ R ∈ _root_.Desingularization.LogRegularModels.spec B, {f | f ∈ R ∧ ∀ t ∈ T1, f * t ∈ _root_.Desingularization.LogRegularModels.spanIn R T2} = _root_.Desingularization.LogRegularModels.spanIn R S := by
  classical
  have hBc' := hBc
  unfold _root_.Desingularization.LogRegularModels.IsAffineChart at hBc'
  obtain ⟨-, hfrac, -⟩ := hBc'
  have hNoeth : IsNoetherianRing B := (hB.chart hBc).1
  obtain ⟨t2, ht2, ht20⟩ := hne
  set C : Set K := {f | f ∈ B ∧ ∀ t ∈ T1, f * t ∈ _root_.Desingularization.LogRegularModels.spanIn B T2} with hC
  have hCB : C ⊆ (B : Set K) := fun f hf => hf.1
  obtain ⟨S, hSC, hSfin, hspan⟩ := hB.fin_span hNoeth hCB
  have hd : ∀ t : K, ∃ d ∈ B, d ≠ 0 ∧
      (t ∈ T1 → d * t ∈ _root_.Desingularization.LogRegularModels.spanIn B T2) := by
    intro t
    obtain ⟨a, haB, d, hdB, hd0, hq⟩ := hfrac (t / t2)
    refine ⟨d, hdB, hd0, fun _ => ?_⟩
    rw [div_eq_div_iff ht20 hd0] at hq
    have hq' : d * t = a * t2 := by rw [mul_comm]; exact hq
    rw [hq']
    exact mul_mem_spanIn haB (Submodule.subset_span ht2)
  choose d hdB hd0 hdT using hd
  have hf0C : (∏ t ∈ hT1.toFinset, d t) ∈ C :=
    ⟨Subalgebra.prod_mem B (fun t _ => hdB t),
      fun t ht => prod_mul_mem_spanIn (hT1.mem_toFinset.mpr ht) hdB (hdT t ht)⟩
  have hf0 : (∏ t ∈ hT1.toFinset, d t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hd0 t)
  refine ⟨S, hSfin, fun f hf => (hSC hf).1, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hmem : (∏ t ∈ hT1.toFinset, d t) ∈ _root_.Desingularization.LogRegularModels.spanIn B S := by
      rw [hspan]; exact Submodule.subset_span hf0C
    exact hf0 (eq_zero_of_mem_span_of_forall_eq_zero hcon hmem)
  · intro R hR
    have hloc := (hB.spec_iff.mp hR).2
    have hBR : ∀ x ∈ B, x ∈ R := fun x hx => (hB.mem_local.mp hx) R hR
    have hBRspan : ∀ x ∈ _root_.Desingularization.LogRegularModels.spanIn B T2,
        x ∈ _root_.Desingularization.LogRegularModels.spanIn R T2 :=
      fun x hx => (hB.span_local.mp hx) R hR
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfR, hfT⟩
      have hu : ∀ t : K, ∃ b ∈ B, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧
          (t ∈ T1 → b * (f * t) ∈ _root_.Desingularization.LogRegularModels.spanIn B T2) := by
        intro t
        by_cases ht : t ∈ T1
        · obtain ⟨b, hbB, hbU, hb⟩ := (hB.span_loc hloc).mp (hfT t ht)
          exact ⟨b, hbB, hbU, fun _ => hb⟩
        · exact ⟨1, B.one_mem, isUnitIn_one, fun h => absurd h ht⟩
      choose b hbB hbU hbT using hu
      obtain ⟨b0, hb0B, hb0U, hb0⟩ := (hB.span_loc hloc).mp (mem_spanIn_one.mpr hfR)
      have hb0' : b0 * f ∈ B := mem_spanIn_one.mp hb0
      have hPB : (∏ t ∈ hT1.toFinset, b t) ∈ B := Subalgebra.prod_mem B (fun t _ => hbB t)
      have hPU : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ t ∈ hT1.toFinset, b t) :=
        isUnit_prod _ _ (fun t _ => hbU t)
      refine (hB.span_loc hloc).mpr ⟨b0 * ∏ t ∈ hT1.toFinset, b t, B.mul_mem hb0B hPB,
        isUnitIn_mul hb0U hPU, ?_⟩
      rw [hspan]
      apply Submodule.subset_span
      refine ⟨?_, fun t ht => ?_⟩
      · have hq : b0 * (∏ t ∈ hT1.toFinset, b t) * f = (∏ t ∈ hT1.toFinset, b t) * (b0 * f) := by ring
        rw [hq]; exact B.mul_mem hPB hb0'
      · have hq : b0 * (∏ t ∈ hT1.toFinset, b t) * f * t = b0 * ((∏ t ∈ hT1.toFinset, b t) * (f * t)) := by
          ring
        rw [hq]
        exact mul_mem_spanIn hb0B (prod_mul_mem_spanIn (hT1.mem_toFinset.mpr ht) hbB (hbT t ht))
    · intro hf
      have hf' : f ∈ Submodule.span R S := hf
      clear hf
      induction hf' using Submodule.span_induction with
      | mem s hs => exact ⟨hBR _ (hSC hs).1, fun t ht => hBRspan _ ((hSC hs).2 t ht)⟩
      | zero => exact ⟨R.zero_mem, fun t _ => by rw [zero_mul]; exact Submodule.zero_mem _⟩
      | add x y _ _ hx hy =>
        exact ⟨R.add_mem hx.1 hy.1, fun t ht => by
          rw [add_mul]; exact Submodule.add_mem _ (hx.2 t ht) (hy.2 t ht)⟩
      | smul r x _ hx =>
        refine ⟨?_, fun t ht => ?_⟩
        · show (r : K) * x ∈ R
          exact R.mul_mem r.2 hx.1
        · show (r : K) * x * t ∈ _root_.Desingularization.LogRegularModels.spanIn R T2
          rw [mul_assoc]; exact mul_mem_spanIn r.2 (hx.2 t ht)

end ChartColon

end Desingularization.WeakFactorization.ToricTowers
