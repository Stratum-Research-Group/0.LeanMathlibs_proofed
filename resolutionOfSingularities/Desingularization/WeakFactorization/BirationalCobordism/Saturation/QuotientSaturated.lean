import Desingularization.WeakFactorization.BirationalCobordism.Saturation.SectionGenerators
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.BirationalCobordism.Saturation
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.BirationalCobordism.Saturation Desingularization.WeakFactorization.BirationalCobordism.Saturation
universe u

variable (k : Type u) [Field k]

private theorem span_singleton_pow_aux {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (x : A) (n : ℕ) :
    Submodule.span R {x} ^ n = Submodule.span R {x ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

variable {k} in
private theorem coe_ne_zero_of_not_mem_aux {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {p : Ideal A}
    {s : A} (hs : s ∉ p) : (s : K) ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := Subtype.ext (by simpa using h0)
  rw [this]
  exact p.zero_mem

variable {k} in
private theorem exists_div_of_mem_localizationAt_aux {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}
    {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a s : A, s ∉ p ∧ x = (a : K) / (s : K) := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * t + b * s, s * t, fun hst => (hp.mem_or_mem hst).elim hs ht, ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem_aux hs) (coe_ne_zero_of_not_mem_aux ht)]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, s, hs, rfl⟩ := hx
    obtain ⟨b, t, ht, rfl⟩ := hy
    refine ⟨a * b, s * t, fun hst => (hp.mem_or_mem hst).elim hs ht, ?_⟩
    push_cast
    rw [div_mul_div_comm]

variable {k} in
private theorem div_mem_localizationAt_aux {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K} {p : Ideal A}
    {s : A} (hs : s ∉ p) (a : A) : (a : K) / (s : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  rw [div_eq_mul_inv]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩))

variable {k} in
private theorem isUnitIn_div_localizationAt_aux {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}
    {p : Ideal A} {a s : A} (ha : a ∉ p) (hs : s ∉ p) :
    _root_.Desingularization.LogRegularModels.IsUnitIn (_root_.Desingularization.LogRegularModels.localizationAt A p) ((a : K) / (s : K)) := by
  refine ⟨div_mem_localizationAt_aux hs a, div_ne_zero (coe_ne_zero_of_not_mem_aux ha) (coe_ne_zero_of_not_mem_aux hs), ?_⟩
  rw [inv_div]
  exact div_mem_localizationAt_aux ha s

variable {k} in
private theorem isUnitIn_mul_aux {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) (hy : _root_.Desingularization.LogRegularModels.IsUnitIn R y) : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

variable {k} in
private theorem isUnitIn_right_of_mul_aux {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {x y : K}
    (hx : x ∈ R) (hy : y ∈ R) (hxy : _root_.Desingularization.LogRegularModels.IsUnitIn R (x * y)) : _root_.Desingularization.LogRegularModels.IsUnitIn R y := by
  refine ⟨hy, right_ne_zero_of_mul hxy.2.1, ?_⟩
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.2.1
  have : y⁻¹ = x * (x * y)⁻¹ := by
    rw [mul_inv_rev, mul_comm y⁻¹, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  rw [this]
  exact R.mul_mem hx hxy.2.2

variable {k} in
private theorem isCoherentIdeal_congr_aux {K : Type u} [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K}
    {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (h : ∀ R ∈ W, J' R = J R) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, hS, hSA, hne, hR⟩ := hJ A hA hAW
  exact ⟨S, hS, hSA, hne, fun R hR' => (h R (hAW hR')).trans (hR R hR')⟩

theorem isLocal_of_mem_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
  unfold _root_.Desingularization.LogRegularModels.normalizedBlowup at h
  obtain ⟨R1, -, j, -, -, A', -, hRA, -⟩ := h
  obtain ⟨p, hp, rfl⟩ := hRA
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := exists_div_of_mem_localizationAt_aux hp hx
  by_cases ha : a ∈ p
  · right
    have hsa : s - a ∉ p := fun hsa => hs (by simpa using p.add_mem hsa ha)
    have hs0 := coe_ne_zero_of_not_mem_aux (K := K) hs
    have : (1 : K) - (a : K) / s = ((s - a : A') : K) / s := by
      push_cast
      field_simp
    rw [this]
    exact isUnitIn_div_localizationAt_aux hsa hs
  · left
    exact isUnitIn_div_localizationAt_aux ha hs

theorem quotientSaturated {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)
    (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D := by
  intro hC d e hd A hA R hR hle
  obtain ⟨V, hV, hVY, h, hP, rfl⟩ := hA
  rw [(hD hC V hV hVY d e hd h hP).2.2]
  obtain ⟨hRB, a1, ha1, a2, ha2, h1q, h2q⟩ := hR
  set i := F.embedding with hi
  set z := F.gradingElement with hz
  set n := a₀ + b₀ + 1 with hn
  set E := interpolatedIdeals J0 Jinf n with hEd
  have hRl := isLocal_of_mem_normalizedBlowup k hRB
  have hdz : ∀ w : K, i w ∈ chartAlgebra i z V E n d h → i w ∈ R := by
    intro w hw
    have hw' : w ∈ F.degreeZero (chartAlgebra i z V E n d h) := hw
    exact hle hw'
  have hVR : ∀ v ∈ V, i v ∈ R := fun v hv => hdz v (map_mem_chartAlgebra hv)
  have hadd : ∀ x y : L, x ∈ R → y ∈ R → _root_.Desingularization.LogRegularModels.IsUnitIn R (x + y) → _root_.Desingularization.LogRegularModels.IsUnitIn R x ∨ _root_.Desingularization.LogRegularModels.IsUnitIn R y := by
    intro x y hx hy hu
    have ht : (x + y)⁻¹ ∈ R := hu.2.2
    rcases hRl (x * (x + y)⁻¹) (R.mul_mem hx ht) with h' | h'
    · left
      rw [← inv_mul_cancel_right₀ hu.2.1 x]
      exact isUnitIn_mul_aux h' hu
    · right
      have e1 : 1 - x * (x + y)⁻¹ = y * (x + y)⁻¹ := by
        field_simp [hu.2.1]
        ring
      rw [e1] at h'
      rw [← inv_mul_cancel_right₀ hu.2.1 y]
      exact isUnitIn_mul_aux h' hu
  let p : Ideal V :=
    { carrier := {v | ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (i v)}
      add_mem' := by
        intro a b ha hb hab
        simp only [Set.mem_ofPred_eq] at ha hb hab
        rw [Subalgebra.coe_add, map_add] at hab
        rcases hadd _ _ (hVR _ a.2) (hVR _ b.2) hab with h' | h'
        exacts [ha h', hb h']
      zero_mem' := by
        intro hu
        apply hu.2.1
        simp
      smul_mem' := by
        intro c v hv hcv
        apply hv
        have e1 : i ((c • v : V) : K) = i c * i v := by
          rw [smul_eq_mul, Subalgebra.coe_mul, map_mul]
        rw [e1] at hcv
        exact isUnitIn_right_of_mul_aux (hVR _ c.2) (hVR _ v.2) hcv }
  have hmemp : ∀ v : V, v ∈ p ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (i v) := fun v => Iff.rfl
  have hp : p.IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, hmemp]
      intro h1
      apply h1
      rw [Subalgebra.coe_one, map_one]
      exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    · intro x y hxy
      by_contra hc
      rw [not_or, hmemp, hmemp, not_not, not_not] at hc
      rw [hmemp, Subalgebra.coe_mul, map_mul] at hxy
      exact hxy (isUnitIn_mul_aux hc.1 hc.2)
  have hR0 : _root_.Desingularization.LogRegularModels.localizationAt V p ∈ _root_.Desingularization.LogRegularModels.spec V := ⟨p, hp, rfl⟩
  have hle0 : (_root_.Desingularization.LogRegularModels.localizationAt V p).map i ≤ R := by
    rw [Subalgebra.map_le]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hVR x hx
    · have hbu : _root_.Desingularization.LogRegularModels.IsUnitIn R (i b) := not_not.1 ((hmemp b).not.1 hb)
      show i ((b : K)⁻¹) ∈ R
      rw [map_inv₀]
      exact hbu.2.2
  have hLO : LiesOver i R (_root_.Desingularization.LogRegularModels.localizationAt V p) := by
    refine ⟨hle0, ?_⟩
    rintro y ⟨hy, hyn⟩
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨a, s, hs, rfl⟩ := exists_div_of_mem_localizationAt_aux hp hx
    have hsu : _root_.Desingularization.LogRegularModels.IsUnitIn R (i s) := not_not.1 ((hmemp s).not.1 hs)
    have ha : a ∈ p := by
      by_contra ha
      apply hyn
      have hu0 := isUnitIn_div_localizationAt_aux (K := K) ha hs
      refine ⟨⟨_, hu0.1, rfl⟩, (map_ne_zero i).2 hu0.2.1, ⟨_, hu0.2.2, map_inv₀ i _⟩⟩
    refine ⟨hle0 ⟨_, hx, rfl⟩, ?_⟩
    intro hu
    apply (hmemp a).1 ha
    have e1 : i a = i ((a : K) / (s : K)) * i s := by
      rw [← map_mul, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_aux hs)]
    rw [e1]
    exact isUnitIn_mul_aux hu hsu
  have hmono0 : ∀ R1 ∈ Y, ∀ a b : ℕ, a ≤ b → J0 a R1 ⊆ J0 b R1 := by
    intro R1 hR1 a b hab
    induction b, hab using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact ih.trans (hC.monomial_at_zero m R1 hR1)
  have hmonoI : ∀ R1 ∈ Y, ∀ a b : ℕ, a ≤ b → Jinf a R1 ⊆ Jinf b R1 := by
    intro R1 hR1 a b hab
    induction b, hab using Nat.le_induction with
    | base => exact subset_rfl
    | succ m _ ih => exact ih.trans (hC.monomial_at_infinity m R1 hR1)
  have hEc : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (E a) := by
    intro a
    by_cases ha : a ≤ a₀
    · apply isCoherentIdeal_congr_aux (hC.ideal_at_zero a)
      intro R1 hR1
      show J0 a R1 ∩ Jinf (n - a) R1 = J0 a R1
      apply Set.inter_eq_left.2
      rw [hC.generates_at_infinity (n - a) (by omega) R1 hR1, ← hC.same_field R1 hR1]
      exact hmono0 R1 hR1 a a₀ ha
    · apply isCoherentIdeal_congr_aux (hC.ideal_at_infinity (n - a))
      intro R1 hR1
      show J0 a R1 ∩ Jinf (n - a) R1 = Jinf (n - a) R1
      apply Set.inter_eq_right.2
      rw [hC.generates_at_zero a (by omega) R1 hR1, hC.same_field R1 hR1]
      exact hmonoI R1 hR1 (n - a) b₀ (by omega)
  obtain ⟨g1, hg1, hg1ne, hx1⟩ := exists_section_generator_of_mem_weights k F hC.is_variety hEc hV hVY hRl hR0 hLO ha1
  obtain ⟨g2, hg2, hg2ne, hx2⟩ := exists_section_generator_of_mem_weights k F hC.is_variety hEc hV hVY hRl hR0 hLO ha2
  obtain ⟨H, hHne, hH⟩ := exists_eq_of_isProductOfSections hP
  obtain ⟨al, hal, -, g, hgs, -, hh⟩ := hP
  have hz0 : z ≠ 0 := parameter_ne_zero F
  have hiH : i H ≠ 0 := (map_ne_zero i).2 hHne
  have hh0 : h ≠ 0 := by rw [hH]; exact mul_ne_zero hiH (pow_ne_zero _ hz0)
  have ha1n : a1 ≤ n := ha1.1
  have ha2n : a2 ≤ n := ha2.1
  have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
  have h1n : a1 * d ≤ e := by
    rw [le_div_iff₀ hd0] at h1q
    exact_mod_cast h1q
  have h2n : e ≤ a2 * d := by
    rw [div_le_iff₀ hd0] at h2q
    exact_mod_cast h2q
  
  obtain ⟨r, hr, hhr⟩ := Desingularization.WeakFactorization.BirationalCobordism.Saturation.exists_prod_eq_mul_pow (R := R) (G := i g1 * z ^ a1)
    (fun l => i (g l) * z ^ al l) (fun l => by
      rw [← hx1]
      exact map_mul_pow_mem_homogenizedIdeal i z hVY hR0 hLO (hal l) (hgs l))
  rw [← hh] at hhr
  
  obtain ⟨c, hc, hcG⟩ : ∃ c ∈ R, i g1 * z ^ a1 = c * (i g2 * z ^ a2) := by
    have hG1 : i g1 * z ^ a1 ∈ _root_.Desingularization.LogRegularModels.spanIn R {i g1 * z ^ a1} :=
      (Desingularization.WeakFactorization.BirationalCobordism.Saturation.mem_span_singleton_iff).2 ⟨1, R.one_mem, (one_mul _).symm⟩
    rw [← hx1, hx2] at hG1
    exact (Desingularization.WeakFactorization.BirationalCobordism.Saturation.mem_span_singleton_iff).1 hG1
  
  set Xa := (i (g1 ^ d) * z ^ (a1 * d)) / h with hXa
  set Xb := (i (g2 ^ d) * z ^ (a2 * d)) / h with hXb
  have hXaA : Xa ∈ chartAlgebra i z V E n d h :=
    homogeneous_div_mem_chartAlgebra (Nat.mul_le_mul_right d ha1n) (pow_mem_sections_weightedPower ha1n hg1)
  have hXbA : Xb ∈ chartAlgebra i z V E n d h :=
    homogeneous_div_mem_chartAlgebra (Nat.mul_le_mul_right d ha2n) (pow_mem_sections_weightedPower ha2n hg2)
  have hG1d : (i g1 * z ^ a1) ^ d = i (g1 ^ d) * z ^ (a1 * d) := by
    rw [mul_pow, map_pow, pow_mul]
  have hG2d : (i g2 * z ^ a2) ^ d = i (g2 ^ d) * z ^ (a2 * d) := by
    rw [mul_pow, map_pow, pow_mul]
  have hXa' : Xa * z ^ e = i (g1 ^ d / H) * z ^ (a1 * d) := by
    rw [hXa, hH, map_div₀]
    field_simp
  have hXb' : Xb * z ^ e = i (g2 ^ d / H) * z ^ (a2 * d) := by
    rw [hXb, hH, map_div₀]
    field_simp
  have hXab : Xa = c ^ d * Xb := by
    rw [hXa, hXb, ← hG1d, ← hG2d, hcG, mul_pow, mul_div_assoc]
  have key : ∀ p q : ℕ, a1 * d * p + a2 * d * q = e * (p + q) → Xa ^ (p + q) ∈ R := by
    intro p q hpq
    have hprod : Xa ^ p * Xb ^ q = i ((g1 ^ d / H) ^ p * (g2 ^ d / H) ^ q) := by
      apply mul_right_cancel₀ (pow_ne_zero (e * (p + q)) hz0)
      calc Xa ^ p * Xb ^ q * z ^ (e * (p + q)) = (Xa * z ^ e) ^ p * (Xb * z ^ e) ^ q := by ring
        _ = (i (g1 ^ d / H) * z ^ (a1 * d)) ^ p * (i (g2 ^ d / H) * z ^ (a2 * d)) ^ q := by rw [hXa', hXb']
        _ = i (g1 ^ d / H) ^ p * i (g2 ^ d / H) ^ q * z ^ (a1 * d * p + a2 * d * q) := by ring
        _ = i ((g1 ^ d / H) ^ p * (g2 ^ d / H) ^ q) * z ^ (e * (p + q)) := by
          rw [hpq, map_mul, map_pow, map_pow]
    have hPR : Xa ^ p * Xb ^ q ∈ R := by
      rw [hprod]
      apply hdz
      rw [← hprod]
      exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXaA p) (Subalgebra.pow_mem _ hXbA q)
    have e2 : Xa ^ (p + q) = Xa ^ p * Xb ^ q * (c ^ d) ^ q := by
      rw [pow_add]
      conv_lhs => rw [hXab]
      rw [hXab]
      ring
    rw [e2]
    exact R.mul_mem hPR (R.pow_mem (R.pow_mem hc d) q)
  obtain ⟨α, hα⟩ := Nat.exists_eq_add_of_le h1n
  obtain ⟨β, hβ⟩ := Nat.exists_eq_add_of_le h2n
  obtain ⟨m, hm⟩ : ∃ m, Xa ^ (m + 1) ∈ R := by
    by_cases h0 : β + α = 0
    · have hα0 : α = 0 := by omega
      have hβ0 : β = 0 := by omega
      refine ⟨1, key 1 1 ?_⟩
      rw [hα0] at hα
      rw [hβ0] at hβ
      rw [hβ, hα]
      ring
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero h0)
      refine ⟨m, ?_⟩
      have := key β α (by
        have e3 : a2 * d = a1 * d + α + β := by rw [hβ, hα]
        rw [e3, hα]
        ring)
      rw [hm, zero_add] at this
      exact this
  have hXr : Xa * r = 1 := by
    rw [hXa, ← hG1d]
    field_simp
    rw [hhr]
    ring
  have hXaR : Xa ∈ R := by
    have e4 : Xa ^ (m + 1) * r ^ m = Xa := by
      rw [show Xa ^ (m + 1) * r ^ m = Xa * (Xa * r) ^ m by ring, hXr, one_pow, mul_one]
    rw [← e4]
    exact R.mul_mem hm (R.pow_mem hr m)
  have hG1h : (i g1 * z ^ a1) ^ d = Xa * h := by
    rw [hXa, ← hG1d, div_mul_cancel₀ _ hh0]
  unfold basicOpen
  refine ⟨hRB, ⟨_, hR0, hLO⟩, ?_⟩
  have hpow : Desingularization.SemistableReduction.BallPresentations.powIdeal (extendedIdeal i z Y E n) d R =
      _root_.Desingularization.LogRegularModels.spanIn R {(i g1 * z ^ a1) ^ d} := by
    show (((Submodule.span R (extendedIdeal i z Y E n R)) ^ d : Submodule R L) : Set L) = _
    rw [hx1]
    unfold _root_.Desingularization.LogRegularModels.spanIn
    rw [Submodule.span_eq, span_singleton_pow_aux]
  rw [hpow]
  ext x
  rw [Desingularization.WeakFactorization.BirationalCobordism.Saturation.mem_span_singleton_iff, Desingularization.WeakFactorization.BirationalCobordism.Saturation.mem_span_singleton_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * Xa, R.mul_mem hs hXaR, by rw [hG1h]; ring⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s * r, R.mul_mem hs hr, by rw [hhr]; ring⟩

end Desingularization.WeakFactorization.BirationalCobordism.Saturation
