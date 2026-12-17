import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartBasisConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LocalizationAtPoint

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationSubalgebra (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationSubalgebra {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K)⁻¹ ∈ localizationAt A P :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem exists_mul_eq_of_mem_localizationSubalgebra {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x : K} (hx : x ∈ localizationAt A P) :
    ∃ a b : A, b ∉ P ∧ x * b = a := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp [inv_mul_cancel₀ (coe_ne_zero_of_not_mem hb)]⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, ← e, ← e']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * a', b * b', fun h => (hP.mem_or_mem h).elim hb hb', ?_⟩
    simp only [Subalgebra.coe_mul, ← e, ← e']
    ring

theorem localizationSubalgebra_comap {A R : Subalgebra k K} (hAR : A ≤ R) {P : Ideal A} (hP : P.IsPrime) (hR : R = localizationAt A P)
    (q : Ideal R) (hq : q.IsPrime) :
    localizationAt A (q.comap (Subalgebra.inclusion hAR)) = localizationAt R q := by
  have one : (1 : R) ∉ q := (Ideal.ne_top_iff_one q).1 hq.ne_top
  have unit : ∀ b : A, b ∉ P → Subalgebra.inclusion hAR b ∉ q := by
    intro b hb hbq
    have hinv : (b : K)⁻¹ ∈ R := hR ▸ inv_mem_localizationSubalgebra hb
    apply one
    have : (1 : R) = Subalgebra.inclusion hAR b * ⟨(b : K)⁻¹, hinv⟩ :=
      Subtype.ext (by simp [mul_inv_cancel₀ (coe_ne_zero_of_not_mem hb)])
    rw [this]
    exact q.mul_mem_right _ hbq
  have hPle : localizationAt A P ≤ localizationAt A (q.comap (Subalgebra.inclusion hAR)) := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact le_localizationSubalgebra _ _ hx
    · exact inv_mem_localizationSubalgebra (P := q.comap (Subalgebra.inclusion hAR)) (unit b hb)
  have hRle : R ≤ localizationAt A (q.comap (Subalgebra.inclusion hAR)) := fun x hx => hPle (hR ▸ hx)
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact le_localizationSubalgebra R q (hAR hx)
    · exact inv_mem_localizationSubalgebra (P := q) (b := Subalgebra.inclusion hAR b) hb
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hRle hx
    · have hsR : (s : K) ∈ localizationAt A P := hR ▸ s.2
      obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationSubalgebra hP hsR
      have ha : a ∉ q.comap (Subalgebra.inclusion hAR) := by
        intro haq
        have : Subalgebra.inclusion hAR a = s * Subalgebra.inclusion hAR b := Subtype.ext (by simp [e])
        rw [Ideal.mem_comap, this] at haq
        exact (hq.mem_or_mem haq).elim hs (unit b hb)
      have hs' : (s : K)⁻¹ = b * (a : K)⁻¹ := by
        rw [← e, mul_inv, mul_comm (b : K), mul_assoc, inv_mul_cancel₀ (coe_ne_zero_of_not_mem hb), mul_one]
      rw [hs']
      exact Subalgebra.mul_mem _ (le_localizationSubalgebra _ _ b.2) (inv_mem_localizationSubalgebra ha)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalization_localizationSubalgebra (R : Subalgebra k K) (q : Ideal R) (hq : q.IsPrime) :
    @IsLocalization R _ q.primeCompl (localizationAt R q) _ (Subalgebra.inclusion (le_localizationSubalgebra R q)).toRingHom.toAlgebra := by
  let _ : Algebra R (localizationAt R q) := (Subalgebra.inclusion (le_localizationSubalgebra R q)).toRingHom.toAlgebra
  refine ⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · have hy : (y : R) ∉ q := y.2
    exact IsUnit.of_mul_eq_one ⟨_, inv_mem_localizationSubalgebra hy⟩ (Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_not_mem (P := q) hy)))
  · obtain ⟨a, b, hb, e⟩ := exists_mul_eq_of_mem_localizationSubalgebra hq z.2
    exact ⟨(a, ⟨b, hb⟩), Subtype.ext e⟩
  · have h' := congrArg Subtype.val e
    change (a : K) = b at h'
    rw [Subtype.ext h']

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def valuationLtOneIdeal (Vp : PerfectCompleteValuation p O) {S : Type*} [CommRing S] (φ : S →+* O) : Ideal S where
  carrier := {x | Vp.v (φ x) < 1}
  add_mem' := by
    intro a b ha hb
    change Vp.v (φ a) < 1 at ha
    change Vp.v (φ b) < 1 at hb
    change Vp.v (φ (a + b)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by
    change Vp.v (φ 0) < 1
    rw [map_zero, map_zero]
    exact zero_lt_one
  smul_mem' := by
    intro c x hx
    change Vp.v (φ x) < 1 at hx
    change Vp.v (φ (c * x)) < 1
    rw [map_mul, map_mul]
    calc Vp.v (φ c) * Vp.v (φ x) ≤ 1 * Vp.v (φ x) := mul_le_mul_of_nonneg_right (Vp.le_one _) (by positivity)
      _ < 1 := by rw [one_mul]; exact hx

theorem mem_valuationLtOneIdeal (Vp : PerfectCompleteValuation p O) {S : Type*} [CommRing S] (φ : S →+* O) (x : S) :
    x ∈ valuationLtOneIdeal Vp φ ↔ Vp.v (φ x) < 1 := Iff.rfl

theorem valuationLtOneIdeal_isPrime (Vp : PerfectCompleteValuation p O) {S : Type*} [CommRing S] (φ : S →+* O) : (valuationLtOneIdeal Vp φ).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : S) ∈ valuationLtOneIdeal Vp φ := h ▸ Submodule.mem_top
    rw [mem_valuationLtOneIdeal, map_one, map_one] at this
    exact lt_irrefl _ this
  · rw [mem_valuationLtOneIdeal, map_mul, map_mul] at hab
    by_contra hc
    rw [not_or, mem_valuationLtOneIdeal, mem_valuationLtOneIdeal, not_lt, not_lt] at hc
    have h1 : Vp.v (φ a) = 1 := le_antisymm (Vp.le_one _) hc.1
    have h2 : Vp.v (φ b) = 1 := le_antisymm (Vp.le_one _) hc.2
    rw [h1, h2, one_mul] at hab
    exact lt_irrefl _ hab

theorem isUnit_apply_of_not_mem (Vp : PerfectCompleteValuation p O) {S : Type*} [CommRing S] (φ : S →+* O) {x : S}
    (hx : x ∉ valuationLtOneIdeal Vp φ) : IsUnit (φ x) := by
  rw [mem_valuationLtOneIdeal, not_lt] at hx
  exact isUnit_of_dvd_one (Vp.dvd_of_le 1 (φ x) (by rw [map_one]; exact hx))

theorem localizationAtPointCondition (Vp : PerfectCompleteValuation p O) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.ChartPointExtension.CommonPointGeneralizes Vp := by
  intro kb KY _ _ _ A₁ A₂ R h₁ h₂ hR₁ hR₂ φ
  obtain ⟨P₁, hP₁, e₁⟩ := hR₁
  obtain ⟨P₂, hP₂, e₂⟩ := hR₂
  have hq := valuationLtOneIdeal_isPrime Vp φ
  let _ : Algebra R (localizationAt R (valuationLtOneIdeal Vp φ)) := (Subalgebra.inclusion (le_localizationSubalgebra R (valuationLtOneIdeal Vp φ))).toRingHom.toAlgebra
  have : IsLocalization (valuationLtOneIdeal Vp φ).primeCompl (localizationAt R (valuationLtOneIdeal Vp φ)) := isLocalization_localizationSubalgebra R _ hq
  have hu : ∀ y : (valuationLtOneIdeal Vp φ).primeCompl, IsUnit (φ y) := fun y => isUnit_apply_of_not_mem Vp φ y.2
  refine ⟨localizationAt R (valuationLtOneIdeal Vp φ), le_localizationSubalgebra R _, IsLocalization.lift hu,
    ⟨_, Ideal.comap_isPrime _ _, (localizationSubalgebra_comap h₁ hP₁ e₁ _ hq).symm⟩,
    ⟨_, Ideal.comap_isPrime _ _, (localizationSubalgebra_comap h₂ hP₂ e₂ _ hq).symm⟩, IsLocalization.lift_comp hu, ?_⟩
  intro x hx
  have hxq : x ∈ (valuationLtOneIdeal Vp φ).primeCompl := fun h => by
    have h' : Vp.v (φ x) < 1 := h
    rw [hx] at h'
    exact lt_irrefl _ h'
  exact IsLocalization.map_units (localizationAt R (valuationLtOneIdeal Vp φ)) (⟨x, hxq⟩ : (valuationLtOneIdeal Vp φ).primeCompl)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.LocalizationAtPoint
