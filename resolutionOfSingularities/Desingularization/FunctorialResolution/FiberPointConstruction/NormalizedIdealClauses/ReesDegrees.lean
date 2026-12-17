import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ShiftedSets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.ChartExceptionalDivisor
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementAtPrimes
import Desingularization.FunctorialResolution.SmoothPairIndependence.LocallySpannedIdeals
namespace Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
universe u

section

open scoped Pointwise

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private abbrev ratioAlgebra (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (algebraMap A K) ∪ (fun n => n * Ring.inverse (C.chartGenerator i)) '' Set.range C.chartGenerator)

private lemma mem_chart_of_isIntegral_ratioAlgebra (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) {z : K} (hz : IsIntegral (ratioAlgebra C i) z) :
    z ∈ C.chartAlgebra i := by
  show z ∈ (integralClosure (ratioAlgebra C i) K).restrictScalars A
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact hz

private lemma ratioAlgebra_le_chart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) {z : K} (hz : z ∈ ratioAlgebra C i) : z ∈ C.chartAlgebra i :=
  mem_chart_of_isIntegral_ratioAlgebra C i (isIntegral_algebraMap (R := ratioAlgebra C i) (x := (⟨z, hz⟩ : ratioAlgebra C i)))

private lemma mul_inverse_mem_ratioAlgebra (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) {d : K}
    (hd : d ∈ Submodule.span A (Set.range C.chartGenerator)) : d * Ring.inverse (C.chartGenerator i) ∈ ratioAlgebra C i := by
  induction hd using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [Algebra.smul_def, mul_assoc]; exact mul_mem (Subalgebra.algebraMap_mem _ a) hx

private lemma pow_mul_inverse_mem_ratioAlgebra (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) (i : Fin C.chartCount) :
    ∀ (m : ℕ) (z : K), z ∈ Submodule.span A (Set.range C.chartGenerator) ^ m → z * Ring.inverse (C.chartGenerator i) ^ m ∈ ratioAlgebra C i := by
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hz
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ a
  | succ m ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on (C := fun z => z * Ring.inverse (C.chartGenerator i) ^ (m + 1) ∈ ratioAlgebra C i) hz ?_ ?_
    · intro z₁ h₁ z₂ h₂
      have e1 : z₁ * z₂ * Ring.inverse (C.chartGenerator i) ^ (m + 1) =
          (z₁ * Ring.inverse (C.chartGenerator i) ^ m) * (z₂ * Ring.inverse (C.chartGenerator i)) := by ring
      rw [e1]
      exact Subalgebra.mul_mem _ (ih z₁ h₁) (mul_inverse_mem_ratioAlgebra C i h₂)
    · intro x y hx hy; rw [add_mul]; exact Subalgebra.add_mem _ hx hy

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_chart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) {N : Submodule A K} (hspan : Submodule.span A (Set.range C.chartGenerator) = N)
    (i : Fin C.chartCount) {d : K} (hd : d ∈ N) : d * Ring.inverse (C.chartGenerator i) ∈ C.chartAlgebra i :=
  ratioAlgebra_le_chart C i (mul_inverse_mem_ratioAlgebra C i (hspan ▸ hd))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_inverse_pow_mem_chart {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) {j : ℕ} {x : K}
    (hx : x ∈ Q.piece (j, j)) : x * Ring.inverse (C.chartGenerator i) ^ j ∈ C.chartAlgebra i := by
  have h1 : x ∈ (Q.piece (j, j) : Set K) := hx
  rw [hQ.2 (j, j)] at h1
  have e : 𝔈 ^ ((j, j).1 + (j, j).2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ^ (j, j).2 = Submodule.span A (Set.range C.chartGenerator) ^ j := by
    rw [hspan, mul_pow, mul_pow, pow_add, mul_assoc]
  obtain ⟨n, a, ha, he⟩ := (show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule _ x from h1)
  have hmem : ∀ t, a t * Ring.inverse (C.chartGenerator i) ^ (j * t) ∈ ratioAlgebra C i := fun t =>
    pow_mul_inverse_mem_ratioAlgebra C i (j * t) (a t) (by rw [pow_mul, ← e]; exact ha t)
  refine mem_chart_of_isIntegral_ratioAlgebra C i (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.isIntegral_of_monic_equation (fun t => (⟨_, hmem t⟩ : ratioAlgebra C i)) (n := n) ?_)
  have key := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.integral_equation_scale (Ring.inverse (C.chartGenerator i) ^ j) x n a
  beta_reduce at key
  rw [he, mul_zero] at key
  rw [mul_comm x, ← key]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  show a (t + 1) * Ring.inverse (C.chartGenerator i) ^ (j * (t + 1)) * _ = _
  rw [pow_mul]; ring

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.exists_chart (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K) {𝔈 : Submodule A K} {IS : Ideal A}
    (hE : Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈)
    (hE' : Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    (φ : K →+* KB) (R : Subalgebra B KB) (hXR : ∀ x ∈ C.chartAlgebra i, φ x ∈ R) (𝔔 : Ideal R) [h𝔔 : 𝔔.IsPrime] :
    ∃ c c' : K, c ∈ 𝔈 ∧ c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit (c * c') ∧
      ∃ h : φ (c * c' * Ring.inverse (C.chartGenerator i)) ∈ R, (⟨_, h⟩ : R) ∉ 𝔔 := by
  have hmem : ∀ d ∈ 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS), φ (d * Ring.inverse (C.chartGenerator i)) ∈ R :=
    fun d hd => hXR _ (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_chart C hspan i hd)
  have hSS : Submodule.span A ({x | x ∈ 𝔈 ∧ IsUnit x} * {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x}) =
      𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) := by
    rw [← Submodule.span_mul_span, hE, hE']
  by_contra hcon
  push Not at hcon
  have key : ∀ y ∈ Submodule.span A ({x | x ∈ 𝔈 ∧ IsUnit x} * {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x}),
      ∀ h : φ (y * Ring.inverse (C.chartGenerator i)) ∈ R, (⟨_, h⟩ : R) ∈ 𝔔 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, c', hc', rfl⟩ := Set.mem_mul.1 hx
      exact fun h => hcon c c' hc.1 hc'.1 (hc.2.mul hc'.2) h
    | zero =>
      intro h
      have e : (⟨_, h⟩ : R) = 0 := Subtype.ext (by simp)
      rw [e]; exact 𝔔.zero_mem
    | add x y hx' hy' hx hy =>
      intro h
      have e : (⟨_, h⟩ : R) = ⟨_, hmem x (by rw [← hSS]; exact hx')⟩ + ⟨_, hmem y (by rw [← hSS]; exact hy')⟩ :=
        Subtype.ext (by simp [add_mul])
      rw [e]; exact 𝔔.add_mem (hx _) (hy _)
    | smul r x hx' hx =>
      intro h
      have e : (⟨_, h⟩ : R) = ⟨φ (algebraMap A K r), hXR _ ((C.chartAlgebra i).algebraMap_mem r)⟩ *
          ⟨_, hmem x (by rw [← hSS]; exact hx')⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Algebra.smul_def, ← map_mul, mul_assoc]
      rw [e]; exact 𝔔.mul_mem_left _ (hx _)
  have h1 : φ (C.chartGenerator i * Ring.inverse (C.chartGenerator i)) ∈ R := by
    rw [Ring.mul_inverse_cancel _ hu, map_one]; exact R.one_mem
  have hg : C.chartGenerator i ∈ Submodule.span A ({x | x ∈ 𝔈 ∧ IsUnit x} * {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x}) := by
    rw [hSS, ← hspan]; exact Submodule.subset_span ⟨i, rfl⟩
  have := key (C.chartGenerator i) hg h1
  have e : (⟨_, h1⟩ : R) = 1 := Subtype.ext (by simp [Ring.mul_inverse_cancel _ hu])
  rw [e] at this
  exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.one_notMem_prime R 𝔔 this

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_localization {𝔈 : Submodule A K} {IS : Ideal A} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K)
    (hspan : Submodule.span A (Set.range C.chartGenerator) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (i : Fin C.chartCount) (hu : IsUnit (C.chartGenerator i))
    (φ : K →+* KB) (R : Subalgebra B KB) (hXR : ∀ x ∈ C.chartAlgebra i, φ x ∈ R) (𝔔 : Ideal R) [𝔔.IsPrime]
    {c c' : K} (hcc : IsUnit (c * c'))
    (h : φ (c * c' * Ring.inverse (C.chartGenerator i)) ∈ R) (hq : (⟨_, h⟩ : R) ∉ 𝔔) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c', φ z ∈ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔 := by
  rintro _ ⟨j, x, hx, rfl⟩
  have h1 : x * Ring.inverse (C.chartGenerator i) ^ j ∈ C.chartAlgebra i := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mul_inverse_pow_mem_chart hQ C hspan i hx
  have hv : φ (C.chartGenerator i * Ring.inverse (c * c')) ∈ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔 := by
    refine ⟨⟨_, h⟩, hq, ?_⟩
    have e : φ (c * c' * Ring.inverse (C.chartGenerator i)) * φ (C.chartGenerator i * Ring.inverse (c * c')) = 1 := by
      rw [← map_mul, show c * c' * Ring.inverse (C.chartGenerator i) * (C.chartGenerator i * Ring.inverse (c * c')) =
          (c * c' * Ring.inverse (c * c')) * (C.chartGenerator i * Ring.inverse (C.chartGenerator i)) by ring,
        Ring.mul_inverse_cancel _ hu, Ring.mul_inverse_cancel _ hcc, mul_one, map_one]
    convert R.one_mem using 1
  have e : x * Ring.inverse (c * c') ^ j = (x * Ring.inverse (C.chartGenerator i) ^ j) *
      (C.chartGenerator i * Ring.inverse (c * c')) ^ j := by
    calc x * Ring.inverse (c * c') ^ j =
        x * Ring.inverse (c * c') ^ j * (C.chartGenerator i * Ring.inverse (C.chartGenerator i)) ^ j := by
          rw [Ring.mul_inverse_cancel _ hu, one_pow, mul_one]
      _ = _ := by ring
  rw [e, map_mul, map_pow]
  exact (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔).mul_mem (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_primeLocalization_of_mem R 𝔔 (hXR _ h1)) ((_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔).pow_mem hv j)

variable (B) in
def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SecondClauseHypothesis (k : Type u) [Field k] [Algebra k A] (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (φ : K →+* KB)
    (YX NS : KB → KB → Set KB) : Prop :=
  ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c * c') →
    Algebra.adjoin B (YX (φ c) (φ c')) = Algebra.adjoin B (φ '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c') ∧
    Submodule.span (Algebra.adjoin B (YX (φ c) (φ c'))) (φ '' _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') =
      Submodule.span (Algebra.adjoin B (YX (φ c) (φ c'))) (NS (φ c) (φ c'))

variable (B) in
def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.FirstClauseHypothesis (𝔈 : Submodule A K) (IS : Ideal A) (φ₁ φ₂ : K →+* KB) (YX NS : KB → KB → Set KB) : Prop :=
  ∀ c₁ c₁' c₂ c₂' : K, c₁ ∈ 𝔈 → c₁' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c₁ * c₁') →
    c₂ ∈ 𝔈 → c₂' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c₂ * c₂') →
    Submodule.span (Algebra.adjoin B (YX (φ₁ c₁) (φ₁ c₁') ∪ YX (φ₂ c₂) (φ₂ c₂'))) (NS (φ₁ c₁) (φ₁ c₁')) =
      Submodule.span (Algebra.adjoin B (YX (φ₁ c₁) (φ₁ c₁') ∪ YX (φ₂ c₂) (φ₂ c₂'))) (NS (φ₂ c₂) (φ₂ c₂'))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c : K} (hc : c ∈ 𝔈) :
    c ∈ Q.piece (0 + 1, 0) := by
  show c ∈ (Q.piece (0 + 1, 0) : Set K)
  rw [hQ.2]
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (by simpa using hc)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {𝔈 : Submodule A K} {IS : Ideal A} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {c : K}
    (hc : c ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) : c ∈ Q.piece (0, 0 + 1) := by
  show c ∈ (Q.piece (0, 0 + 1) : Set K)
  rw [hQ.2]
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.integralOverSubmodule_of_mem (by simpa using hc)

set_option maxHeartbeats 800000 in
private theorem normalizedClause_side (k : Type u) [Field k] [Algebra k A] {𝔞 : Ideal A} {𝔈 : Submodule A K} {IS : Ideal A}
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS)
    (hE : Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈)
    (hE' : Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) {C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K}
    (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C) (hN : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q C.chartAlgebra (fun i => Set.range (C.centerGenerator i)))
    (φ : K →+* KB) (YX NS : KB → KB → Set KB) (h2 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SecondClauseHypothesis B k 𝔈 IS Q φ YX NS) (i : Fin C.chartCount)
    (R : Subalgebra B KB) (hXR : ∀ x ∈ C.chartAlgebra i, φ x ∈ R) (𝔔 : Ideal R) [𝔔.IsPrime] :
    ∃ c c' : K, c ∈ 𝔈 ∧ c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit (c * c') ∧
      Algebra.adjoin B (YX (φ c) (φ c')) ≤ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔 ∧
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.LocallySpannedBy R 𝔔 (φ '' Set.range (C.centerGenerator i)) (NS (φ c) (φ c')) ∧
      _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.LocallySpannedBy R 𝔔 (NS (φ c) (φ c')) (φ '' Set.range (C.centerGenerator i)) := by
  have hspan := hC.1.1
  have hccu := hC.1.2.1
  have hch := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.exists_chart C hE hE' hspan i (hccu i) φ R hXR 𝔔
  refine hch.elim fun c hch => hch.elim fun c' hch => ?_
  have hc := hch.1
  have hc' := hch.2.1
  have hcc := hch.2.2.1
  have hM : c ∈ Q.piece (0 + 1, 0) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_one_zero hQ hc
  have hM' : c' ∈ Q.piece (0, 0 + 1) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.mem_reesDegree_zero_one hQ hc'
  have hXX := hch.2.2.2.elim fun h hq => _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ratio_mem_localization hQ C hspan i (hccu i) φ R hXR 𝔔 hcc h hq
  have h2c := h2 c c' hM hM' hc hc' hcc
  have hYD : Algebra.adjoin B (YX (φ c) (φ c')) ≤ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔 := by
    rw [h2c.1, Algebra.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact hXX z hz
  have hR1 : ∀ r ∈ Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c'), φ r ∈ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_primeLocalization_of_mem R 𝔔 (hXR x hx)
      · exact hXX x hx
    | algebraMap r => exact _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.mem_primeLocalization_of_mem R 𝔔 (hXR _ ((C.chartAlgebra i).algebraMap_mem r))
    | add x y _ _ hx hy => rw [map_add]; exact (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization R 𝔔).mul_mem hx hy
  have hNn : Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (Set.range (C.centerGenerator i)) =
      Submodule.span (Algebra.adjoin A ((C.chartAlgebra i : Set K) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hM hM') :=
    hN i c c' hM hM' hc hc' hcc
  have g1 := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_of_span (R := R) (𝔔 := 𝔔) φ _ hR1 (fun x hx => hNn ▸ Submodule.subset_span hx)
  have g2 := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_of_span (R := R) (𝔔 := 𝔔) φ _ hR1 (fun x hx => hNn.symm ▸ Submodule.subset_span hx)
  have g34 := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_of_span_eq _ hYD h2c.2
  exact ⟨c, c', hc, hc', hcc, hYD, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans g1 g34.1, _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans g34.2 g2⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.normalizedClause_of_hypotheses (k : Type u) [Field k] [Algebra k A] {𝔞 : Ideal A} {𝔈 : Submodule A K} {IS : Ideal A}
    {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS)
    (hE : Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈)
    (hE' : Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) {C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K}
    (hC : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain 𝔞 𝔈 IS C) (hN : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsMatchFitting k 𝔈 IS Q C.chartAlgebra (fun i => Set.range (C.centerGenerator i)))
    (φ₁ φ₂ : K →+* KB) (YX NS : KB → KB → Set KB)
    (h2₁ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SecondClauseHypothesis B k 𝔈 IS Q φ₁ YX NS) (h2₂ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.SecondClauseHypothesis B k 𝔈 IS Q φ₂ YX NS) (h1 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.FirstClauseHypothesis B 𝔈 IS φ₁ φ₂ YX NS)
    (y : Ideal B) [y.IsPrime] : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C y φ₁ φ₂ := by
  intro i i'
  have hX₁ : ∀ x ∈ C.chartAlgebra i, φ₁ x ∈ Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K)) :=
    fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have hX₂ : ∀ x ∈ C.chartAlgebra i', φ₂ x ∈ Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K)) :=
    fun x hx => Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)
  have hS₁ : φ₁ '' Set.range (C.centerGenerator i) ⊆ Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K)) := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact hX₁ _ (hC.1.2.2.1 i l).1
  have hS₂ : φ₂ '' Set.range (C.centerGenerator i') ⊆ Algebra.adjoin B ((φ₁ '' (C.chartAlgebra i : Set K)) ∪ φ₂ '' (C.chartAlgebra i' : Set K)) := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact hX₂ _ (hC.1.2.2.1 i' l).1
  apply _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.agreeNear_of_primes ((Set.finite_range _).image _) ((Set.finite_range _).image _) hS₁ hS₂
  intro 𝔔 _ _
  have s₁ := normalizedClause_side k hQ hE hE' hC hN φ₁ YX NS h2₁ i _ hX₁ 𝔔
  have s₂ := normalizedClause_side k hQ hE hE' hC hN φ₂ YX NS h2₂ i' _ hX₂ 𝔔
  refine s₁.elim fun c₁ s₁ => s₁.elim fun c₁' s₁ => s₂.elim fun c₂ s₂ => s₂.elim fun c₂' s₂ => ?_
  have hRY : Algebra.adjoin B (YX (φ₁ c₁) (φ₁ c₁') ∪ YX (φ₂ c₂) (φ₂ c₂')) ≤ _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.primeLocalization _ 𝔔 := by
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact s₁.2.2.2.1 (Algebra.subset_adjoin hz)
    · exact s₂.2.2.2.1 (Algebra.subset_adjoin hz)
  have g₃ := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_of_span_eq _ hRY (h1 c₁ c₁' c₂ c₂' s₁.1 s₁.2.1 s₁.2.2.1 s₂.1 s₂.2.1 s₂.2.2.1)
  exact le_antisymm (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_le_of_locallySpannedBy hS₁ hS₂ (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans s₁.2.2.2.2.1 (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans g₃.1 s₂.2.2.2.2.2)))
    (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.map_le_of_locallySpannedBy hS₂ hS₁ (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans s₂.2.2.2.2.1 (_root_.Desingularization.FunctorialResolution.SmoothPairIndependence.locallySpannedBy_trans g₃.2 s₁.2.2.2.2.2)))

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.NormalizedIdealClauses.ReesDegrees
