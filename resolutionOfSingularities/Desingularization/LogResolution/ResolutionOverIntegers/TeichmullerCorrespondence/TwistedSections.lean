import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RadiusTorsorCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {Y : PointSpace k K} {M : ℕ} {t : Fin (M + 1) → K} {B : Fin (M + 1) → Subalgebra k K}

theorem isUnitIn_of_isUnitIn_mul_left {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hxy : IsUnitIn R (x * y)) : IsUnitIn R x := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.2.1
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.2.1
  refine ⟨hx, hx0, ?_⟩
  have e : x⁻¹ = y * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_comm y, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  rw [e]
  exact mul_mem hy hxy.2.2

theorem div_mem_chart (hb : ChartAxioms k) (hsp : ∀ a, spec (B a) = {R | R ∈ Y ∧ ∀ l, t l / t a ∈ R}) (a b : Fin (M + 1)) :
    t b / t a ∈ B a :=
  hb.mem_local.2 (fun R hR => by rw [hsp a] at hR; exact hR.2 b)

theorem le_away_div (hb : ChartAxioms k) (hne : ∀ a, t a ≠ 0) (hch : ∀ a, IsNormalAffineChart (B a))
    (hsp : ∀ a, spec (B a) = {R | R ∈ Y ∧ ∀ l, t l / t a ∈ R}) (a b : Fin (M + 1)) :
    B b ≤ away (B a) (t b / t a) := by
  intro x hx
  have hf := div_mem_chart hb hsp a b
  have hf0 : t b / t a ≠ 0 := div_ne_zero (hne b) (hne a)
  obtain ⟨-, hspec⟩ := hb.away_chart (hch a) hf hf0
  refine hb.mem_local.2 (fun R hR => ?_)
  rw [hspec] at hR
  obtain ⟨hRa, hU⟩ := hR
  have hRa' := hRa
  rw [hsp a] at hRa'
  have hRb : R ∈ spec (B b) := by
    rw [hsp b]
    refine ⟨hRa'.1, fun l => ?_⟩
    have e : t l / t b = (t l / t a) * (t b / t a)⁻¹ := by field_simp [hne a, hne b]
    rw [e]
    exact mul_mem (hRa'.2 l) hU.2.2
  exact RadiusTorsor.le_of_mem_spec hRb hx

theorem exists_pow_div_mul_mem_chart (hb : ChartAxioms k) (hne : ∀ a, t a ≠ 0) (hch : ∀ a, IsNormalAffineChart (B a))
    (hsp : ∀ a, spec (B a) = {R | R ∈ Y ∧ ∀ l, t l / t a ∈ R}) (P : Finset (Fin (M + 1) × K))
    (hP : ∀ p ∈ P, p.2 ∈ B p.1 ∧ p.2 ≠ 0) :
    ∃ n : ℕ, ∀ a, ∀ p ∈ P, (t p.1 / t a) ^ n * p.2 ∈ B a := by
  classical
  have h : ∀ q : Fin (M + 1) × (Fin (M + 1) × K), q.2 ∈ P →
      ∃ n : ℕ, (t q.2.1 / t q.1) ^ n * q.2.2 ∈ B q.1 := by
    intro q hq
    have hf := div_mem_chart hb hsp q.1 q.2.1
    have hf0 : t q.2.1 / t q.1 ≠ 0 := div_ne_zero (hne _) (hne _)
    exact (hb.mem_away hf hf0).1 (le_away_div hb hne hch hsp q.1 q.2.1 (hP q.2 hq).1)
  choose! N hN using h
  refine ⟨(Finset.univ ×ˢ P).sup N, fun a p hp => ?_⟩
  have hle : N (a, p) ≤ (Finset.univ ×ˢ P).sup N :=
    Finset.le_sup (f := N) (Finset.mem_product.2 ⟨Finset.mem_univ _, hp⟩)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, pow_add, mul_comm ((t p.1 / t a) ^ N (a, p)), mul_assoc]
  exact mul_mem (pow_mem (div_mem_chart hb hsp a p.1) _) (hN (a, p) hp)

def twistedSection (t : Fin (M + 1) → K) (n : ℕ) (p : Fin (M + 1) × K) : K := t p.1 ^ (n + 1) * p.2

theorem twistedSection_ne_zero (hne : ∀ a, t a ≠ 0) (n : ℕ) {p : Fin (M + 1) × K} (hp : p.2 ≠ 0) : twistedSection t n p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (hne _)) hp

theorem twistedSection_div_mem_of_mem_spec_away (hb : ChartAxioms k) (hne : ∀ a, t a ≠ 0)
    (hsp : ∀ a, spec (B a) = {R | R ∈ Y ∧ ∀ l, t l / t a ∈ R}) {P : Finset (Fin (M + 1) × K)}
    (hP : ∀ p ∈ P, p.2 ∈ B p.1 ∧ p.2 ≠ 0) {n : ℕ} (hn : ∀ a, ∀ p ∈ P, (t p.1 / t a) ^ n * p.2 ∈ B a)
    {p q : Fin (M + 1) × K} (hp : p ∈ P) (hq : q ∈ P) {R : Subalgebra k K} (hR : R ∈ spec (away (B p.1) p.2)) :
    twistedSection t n q / twistedSection t n p ∈ R := by
  have hle := RadiusTorsor.le_of_mem_spec hR
  have hp0 := (hP p hp).2
  have heq : twistedSection t n q / twistedSection t n p = (t q.1 / t p.1) * ((t q.1 / t p.1) ^ n * q.2) * p.2⁻¹ := by
    unfold twistedSection
    rw [div_pow, pow_succ, pow_succ]
    field_simp [hne p.1, hne q.1, hp0]
  rw [heq]
  refine mul_mem (mul_mem (hle (RadiusTorsor.le_away _ _ (div_mem_chart hb hsp _ _)))
    (hle (RadiusTorsor.le_away _ _ (hn p.1 q hq)))) (hle ?_)
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem mem_spec_away_of_twistedSection_div_mem (hb : ChartAxioms k) (hne : ∀ a, t a ≠ 0) (hch : ∀ a, IsNormalAffineChart (B a))
    (hsp : ∀ a, spec (B a) = {R | R ∈ Y ∧ ∀ l, t l / t a ∈ R}) {P : Finset (Fin (M + 1) × K)}
    (hP : ∀ p ∈ P, p.2 ∈ B p.1 ∧ p.2 ≠ 0) {n : ℕ} (hn : ∀ a, ∀ p ∈ P, (t p.1 / t a) ^ n * p.2 ∈ B a)
    {p q : Fin (M + 1) × K} (hp : p ∈ P) (hq : q ∈ P) {R : Subalgebra k K} (hY : R ∈ Y)
    (hR : R ∈ spec (away (B q.1) q.2)) (hrat : twistedSection t n q / twistedSection t n p ∈ R) : R ∈ spec (away (B p.1) p.2) := by
  have hp0 := (hP p hp).2
  have hq0 := (hP q hq).2
  have hRq := hR
  rw [(hb.away_chart (hch q.1) (hP q hq).1 hq0).2] at hRq
  obtain ⟨hRq, hUq⟩ := hRq
  have hBq := RadiusTorsor.le_of_mem_spec hRq
  have hx : twistedSection t n p / twistedSection t n q ∈ R := twistedSection_div_mem_of_mem_spec_away hb hne hsp hP hn hq hp hR
  have hU : IsUnitIn R (twistedSection t n p / twistedSection t n q) :=
    ⟨hx, div_ne_zero (twistedSection_ne_zero hne n hp0) (twistedSection_ne_zero hne n hq0), by rw [inv_div]; exact hrat⟩
  have e1 : twistedSection t n p / twistedSection t n q = (t p.1 / t q.1) * ((t p.1 / t q.1) ^ n * p.2 * q.2⁻¹) := by
    unfold twistedSection
    rw [div_pow, pow_succ, pow_succ]
    field_simp [hne p.1, hne q.1, hq0]
  rw [e1] at hU
  have hU1 := isUnitIn_of_isUnitIn_mul_left (hBq (div_mem_chart hb hsp _ _)) (mul_mem (hBq (hn q.1 p hp)) hUq.2.2) hU
  have hinv : t q.1 / t p.1 ∈ R := by
    have h := hU1.2.2
    rwa [inv_div] at h
  have hRq' := hRq
  rw [hsp q.1] at hRq'
  have hRp : R ∈ spec (B p.1) := by
    rw [hsp p.1]
    refine ⟨hY, fun l => ?_⟩
    have e : t l / t p.1 = (t l / t q.1) * (t q.1 / t p.1) := by field_simp [hne p.1, hne q.1]
    rw [e]
    exact mul_mem (hRq'.2 l) hinv
  have hBp := RadiusTorsor.le_of_mem_spec hRp
  have e2 : (t p.1 / t q.1) * ((t p.1 / t q.1) ^ n * p.2 * q.2⁻¹) =
      p.2 * ((t p.1 / t q.1) ^ (n + 1) * q.2⁻¹) := by ring
  rw [e2] at hU
  have hU2 := isUnitIn_of_isUnitIn_mul_left (hBp (hP p hp).1)
    (mul_mem (pow_mem (hBq (div_mem_chart hb hsp _ _)) _) hUq.2.2) hU
  rw [(hb.away_chart (hch p.1) (hP p hp).1 hp0).2]
  exact ⟨hRp, hU2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor
