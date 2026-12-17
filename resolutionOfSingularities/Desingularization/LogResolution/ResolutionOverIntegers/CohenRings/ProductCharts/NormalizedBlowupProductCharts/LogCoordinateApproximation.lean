import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.TorusVarietyWithBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
open scoped NNReal

universe u

namespace LaurentMonomialNorm

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

noncomputable def normOfMemOrZero (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ : R →+* O) (x : K) : ℝ≥0 := by
  classical exact if h : x ∈ R then Vp.v (φ ⟨x, h⟩) else 0

theorem normOfMemOrZero_of_mem (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ : R →+* O) {x : K} (h : x ∈ R) :
    normOfMemOrZero Vp φ x = Vp.v (φ ⟨x, h⟩) := by
  unfold normOfMemOrZero; rw [dif_pos h]

theorem normOfMemOrZero_le_one (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ : R →+* O) (x : K) : normOfMemOrZero Vp φ x ≤ 1 := by
  unfold normOfMemOrZero; split_ifs
  · exact Vp.le_one _
  · exact zero_le_one

theorem normOfMemOrZero_mul (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ : R →+* O) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    normOfMemOrZero Vp φ (x * y) = normOfMemOrZero Vp φ x * normOfMemOrZero Vp φ y := by
  rw [normOfMemOrZero_of_mem Vp φ hx, normOfMemOrZero_of_mem Vp φ hy, normOfMemOrZero_of_mem Vp φ (R.mul_mem hx hy), ← Vp.v.map_mul, ← map_mul]
  rfl

def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  unfold laurentMonomial; simp

theorem normOfMemOrZero_laurentMonomial_le_of_generators (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ : R →+* O) {r : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q)
    (hR : ∀ a ∈ Q, laurentMonomial e a ∈ R) (μ : ℝ≥0) (hμ : ∀ a ∈ G, a ≠ 0 → normOfMemOrZero Vp φ (laurentMonomial e a) ≤ μ) :
    ∀ a ∈ Q, a ≠ 0 → normOfMemOrZero Vp φ (laurentMonomial e a) ≤ μ := by
  intro a ha
  rw [← hG] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx => exact hμ x hx
  | zero => exact fun h => absurd rfl h
  | add x y hx hy ihx ihy =>
    intro hxy
    have hxQ : x ∈ Q := hG ▸ hx
    have hyQ : y ∈ Q := hG ▸ hy
    rw [laurentMonomial_add, normOfMemOrZero_mul Vp φ (hR x hxQ) (hR y hyQ)]
    by_cases hx0 : x = 0
    · subst hx0
      rw [laurentMonomial_zero, normOfMemOrZero_of_mem Vp φ R.one_mem, show (⟨1, R.one_mem⟩ : R) = 1 from rfl, map_one, Vp.v.map_one, one_mul]
      exact ihy (by simpa using hxy)
    · calc normOfMemOrZero Vp φ (laurentMonomial e x) * normOfMemOrZero Vp φ (laurentMonomial e y) ≤ μ * 1 := mul_le_mul' (ihx hx0) (normOfMemOrZero_le_one Vp φ _)
        _ = μ := mul_one μ

theorem v_sub_le_mul_of_mem_span (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} (φ₁ φ₂ : R →+* O) (S : Set K) (hSR : S ⊆ R)
    (μ B : ℝ≥0) (hgen : ∀ g (hg : g ∈ S), φ₁ ⟨g, hSR hg⟩ = φ₂ ⟨g, hSR hg⟩ ∧ Vp.v (φ₁ ⟨g, hSR hg⟩) ≤ μ)
    (hB : ∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ B) {x : K} (hx : x ∈ Submodule.span R S) :
    ∃ hxR : x ∈ R, Vp.v (φ₁ ⟨x, hxR⟩ - φ₂ ⟨x, hxR⟩) ≤ μ * B ∧ Vp.v (φ₁ ⟨x, hxR⟩) ≤ μ ∧
      Vp.v (φ₂ ⟨x, hxR⟩) ≤ μ := by
  induction hx using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨he, hle⟩ := hgen g hg
    refine ⟨hSR hg, ?_, hle, ?_⟩
    · rw [he, sub_self, map_zero]; simp
    · rw [← he]; exact hle
  | zero =>
    refine ⟨R.zero_mem, ?_, ?_, ?_⟩ <;>
      simp only [show (⟨0, R.zero_mem⟩ : R) = 0 from rfl, map_zero, sub_zero, zero_le]
  | add x y _ _ hx hy =>
    obtain ⟨hxR, hx1, hx2, hx3⟩ := hx
    obtain ⟨hyR, hy1, hy2, hy3⟩ := hy
    have e : (⟨x + y, R.add_mem hxR hyR⟩ : R) = ⟨x, hxR⟩ + ⟨y, hyR⟩ := rfl
    refine ⟨R.add_mem hxR hyR, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [map_add, map_add, add_sub_add_comm]
      exact (Vp.v.map_add _ _).trans (max_le hx1 hy1)
    · rw [map_add]; exact (Vp.v.map_add _ _).trans (max_le hx2 hy2)
    · rw [map_add]; exact (Vp.v.map_add _ _).trans (max_le hx3 hy3)
  | smul r x _ hx =>
    obtain ⟨hxR, hx1, hx2, hx3⟩ := hx
    have hrx : r • x ∈ R := by rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hxR
    have e : (⟨r • x, hrx⟩ : R) = r * ⟨x, hxR⟩ := Subtype.ext (by show r • x = (r : K) * x; rw [Subalgebra.smul_def, smul_eq_mul])
    refine ⟨hrx, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [map_mul, map_mul]
      have h3 : φ₁ r * φ₁ ⟨x, hxR⟩ - φ₂ r * φ₂ ⟨x, hxR⟩ =
          φ₁ r * (φ₁ ⟨x, hxR⟩ - φ₂ ⟨x, hxR⟩) + (φ₁ r - φ₂ r) * φ₂ ⟨x, hxR⟩ := by ring
      rw [h3]
      refine (Vp.v.map_add _ _).trans (max_le ?_ ?_)
      · rw [Vp.v.map_mul]
        calc Vp.v (φ₁ r) * Vp.v (φ₁ ⟨x, hxR⟩ - φ₂ ⟨x, hxR⟩) ≤ 1 * (μ * B) := mul_le_mul' (Vp.le_one _) hx1
          _ = μ * B := one_mul _
      · rw [Vp.v.map_mul]
        calc Vp.v (φ₁ r - φ₂ r) * Vp.v (φ₂ ⟨x, hxR⟩) ≤ B * μ := mul_le_mul' (hB r) hx3
          _ = μ * B := mul_comm _ _
    · rw [map_mul, Vp.v.map_mul]
      calc Vp.v (φ₁ r) * Vp.v (φ₁ ⟨x, hxR⟩) ≤ 1 * μ := mul_le_mul' (Vp.le_one _) hx2
        _ = μ := one_mul _
    · rw [map_mul, Vp.v.map_mul]
      calc Vp.v (φ₂ r) * Vp.v (φ₂ ⟨x, hxR⟩) ≤ 1 * μ := mul_le_mul' (Vp.le_one _) hx3
        _ = μ := one_mul _

theorem v_sub_le_max_pow_mul_of_eq_on_generators (Vp : PerfectCompleteValuation p O) {R : Subalgebra κ K} {πR : Set K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR)
    (hq : ringExpChar K = p) (φ₁ φ₂ : R →+* O) (S : Set K) (hSR : S ⊆ R)
    (hNS : ∀ x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R, x ∈ Submodule.span R S) (μ : ℝ≥0)
    (hgen : ∀ g (hg : g ∈ S), φ₁ ⟨g, hSR hg⟩ = φ₂ ⟨g, hSR hg⟩ ∧ Vp.v (φ₁ ⟨g, hSR hg⟩) ≤ μ)
    (hW : ∀ i, φ₁ ⟨C.W i, C.res.1 i⟩ = φ₂ ⟨C.W i, C.res.1 i⟩) (B : ℝ≥0)
    (hB : ∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ B) (f : R) :
    Vp.v (φ₁ f - φ₂ f) ≤ max (B ^ p) (μ * B) := by
  classical
  obtain ⟨cβ, hcR, hm⟩ := C.res.2.1 (f : K) f.2
  obtain ⟨hmR, hm1, -, -⟩ := v_sub_le_mul_of_mem_span Vp φ₁ φ₂ S hSR μ B hgen hB (hNS _ hm)
  let WR : Fin C.d → R := fun i => ⟨C.W i, C.res.1 i⟩
  let cR : (Fin C.d → Fin (ringExpChar K)) → R := fun β => ⟨cβ β, hcR β⟩
  let P : (Fin C.d → Fin (ringExpChar K)) → R := fun β => ∏ i, WR i ^ (β i : ℕ)
  have hsum : ((∑ β, P β * cR β ^ ringExpChar K : R) : K) =
      ∑ β, (∏ i, C.W i ^ (β i : ℕ)) * cβ β ^ ringExpChar K := by
    show R.val (∑ β, P β * cR β ^ ringExpChar K) = _
    simp only [P, cR, WR, map_sum, map_mul, map_prod, map_pow]
    rfl
  have hf : f = ⟨_, hmR⟩ + ∑ β, P β * cR β ^ ringExpChar K := by
    apply Subtype.ext
    show (f : K) = _ + ((∑ β, P β * cR β ^ ringExpChar K : R) : K)
    rw [hsum]; ring
  have hP : ∀ β, φ₁ (P β) = φ₂ (P β) := fun β => by
    simp only [P, map_prod, map_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [hW i]
  have hpow : ∀ a b : O, a ^ ringExpChar K - b ^ ringExpChar K = (a - b) ^ ringExpChar K := by
    intro a b; rw [hq, sub_pow_char]
  rw [hf, map_add, map_add, map_sum, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  have hterm : ∀ β, φ₁ (P β * cR β ^ ringExpChar K) - φ₂ (P β * cR β ^ ringExpChar K) =
      φ₁ (P β) * (φ₁ (cR β) - φ₂ (cR β)) ^ ringExpChar K := fun β => by
    rw [map_mul, map_mul, map_pow, map_pow, ← hP β, ← mul_sub, hpow]
  simp only [hterm]
  refine (Vp.v.map_add _ _).trans (max_le (hm1.trans (le_max_right _ _)) ?_)
  refine (Vp.v.map_sum_le fun β _ => ?_).trans (le_max_left _ _)
  rw [Vp.v.map_mul, Vp.v.map_pow]
  calc Vp.v (φ₁ (P β)) * Vp.v (φ₁ (cR β) - φ₂ (cR β)) ^ ringExpChar K ≤ 1 * B ^ ringExpChar K :=
        mul_le_mul' (Vp.le_one _) (pow_le_pow_left₀ (by simp) (hB _) _)
    _ = B ^ p := by rw [one_mul, hq]

end LaurentMonomialNorm

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm.LaurentMonomialNorm in
theorem ringHom_eq_of_close_of_eq_on_logCoordinates : ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (κ K : Type u) [Field κ] [Field K] [Algebra κ K] [CharP K p]
    (R : Subalgebra κ K) (πR : Set K) (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R πR) (φ₁ φ₂ : R →+* O),
    (∃ c : ℝ≥0, c < 1 ∧ ∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ c) →
    (∀ f : R, ¬ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R (f : K) → Vp.v (φ₁ f) < 1) →
    (∀ f : R, (∃ a ∈ C.Q, a ≠ 0 ∧ (f : K) = ((∏ i, C.e i ^ a i : Kˣ) : K)) → φ₁ f = φ₂ f) →
    (∀ f : R, (∃ i, (f : K) = C.y i) → φ₁ f = φ₂ f) →
    (∀ f : R, (∃ i, (f : K) = C.W i) → φ₁ f = φ₂ f) →
    φ₁ = φ₂ := by
  intro p _ O _ _ _ Vp κ K _ _ _ _ R πR C φ₁ φ₂ ⟨c, hc1, hc⟩ hnu he hy hW
  classical
  have : ExpChar K p := ExpChar.prime (Fact.out)
  have hq : ringExpChar K = p := ringExpChar.eq K p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let S : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = laurentMonomial C.e a} ∪ Set.range C.y
  have hNS : ∀ x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R, x ∈ Submodule.span R S := fun x hx => by
    rw [C.maxl] at hx; exact hx
  have hSN : ∀ g ∈ S, g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R := fun g hg => by
    rw [C.maxl]; exact Submodule.subset_span hg
  have hSR : S ⊆ R := fun g hg => (hSN g hg).1
  have hmonoR : ∀ a ∈ C.Q, laurentMonomial C.e a ∈ R := fun a ha => by
    by_cases h0 : a = 0
    · subst h0; rw [laurentMonomial_zero]; exact R.one_mem
    · exact hSR (Or.inl ⟨a, ha, h0, rfl⟩)
  obtain ⟨G, hG, -⟩ := C.fg.exists_minimal_closure_eq
  let μ : ℝ≥0 := (G.filter (· ≠ 0)).sup (fun a => normOfMemOrZero Vp φ₁ (laurentMonomial C.e a)) ⊔
    Finset.univ.sup (fun i => normOfMemOrZero Vp φ₁ (C.y i))
  have hlt : ∀ g ∈ S, normOfMemOrZero Vp φ₁ g < 1 := fun g hg => by
    rw [normOfMemOrZero_of_mem Vp φ₁ (hSR hg)]; exact hnu _ (hSN g hg).2
  have hμ : μ < 1 := by
    refine sup_lt_iff.2 ⟨?_, ?_⟩
    · rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)]
      intro a ha
      rw [Finset.mem_filter] at ha
      exact hlt _ (Or.inl ⟨a, hG ▸ AddSubmonoid.subset_closure ha.1, ha.2, rfl⟩)
    · rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)]
      intro i _
      exact hlt _ (Or.inr ⟨i, rfl⟩)
  have hgen : ∀ g (hg : g ∈ S), φ₁ ⟨g, hSR hg⟩ = φ₂ ⟨g, hSR hg⟩ ∧ Vp.v (φ₁ ⟨g, hSR hg⟩) ≤ μ := by
    intro g hg
    rcases hg with ⟨a, haQ, ha0, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨he _ ⟨a, haQ, ha0, rfl⟩, ?_⟩
      rw [← normOfMemOrZero_of_mem Vp φ₁]
      refine (normOfMemOrZero_laurentMonomial_le_of_generators Vp φ₁ C.e C.Q G hG hmonoR _ (fun b hb hb0 => ?_) a haQ ha0).trans le_sup_left
      exact Finset.le_sup (f := fun a => normOfMemOrZero Vp φ₁ (laurentMonomial C.e a)) (Finset.mem_filter.2 ⟨hb, hb0⟩)
    · refine ⟨hy _ ⟨i, rfl⟩, ?_⟩
      rw [← normOfMemOrZero_of_mem Vp φ₁]
      exact (Finset.le_sup (f := fun i => normOfMemOrZero Vp φ₁ (C.y i)) (Finset.mem_univ i)).trans le_sup_right
  have hW' : ∀ i, φ₁ ⟨C.W i, C.res.1 i⟩ = φ₂ ⟨C.W i, C.res.1 i⟩ := fun i => hW _ ⟨i, rfl⟩
  let lam : ℝ≥0 := max (c ^ (p - 1)) μ
  have hlam : lam < 1 := max_lt (pow_lt_one₀ (by simp) hc1 (by omega)) hμ
  have hstep : ∀ B : ℝ≥0, B ≤ c → (∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ B) →
      ∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ lam * B := by
    intro B hBc hB f
    refine (v_sub_le_max_pow_mul_of_eq_on_generators Vp C hq φ₁ φ₂ S hSR hNS μ hgen hW' B hB f).trans (max_le ?_ ?_)
    · calc B ^ p = B ^ (p - 1) * B := by rw [← pow_succ]; congr 1; omega
        _ ≤ c ^ (p - 1) * B := mul_le_mul' (pow_le_pow_left₀ (by simp) hBc _) le_rfl
        _ ≤ lam * B := mul_le_mul' (le_max_left _ _) le_rfl
    · exact mul_le_mul' (le_max_right _ _) le_rfl
  have hiter : ∀ n : ℕ, ∀ f : R, Vp.v (φ₁ f - φ₂ f) ≤ c * lam ^ n := by
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      intro f
      have h1 := hstep (c * lam ^ n) (mul_le_of_le_one_right (by simp) (pow_le_one₀ (by simp) hlam.le)) ih f
      calc _ ≤ lam * (c * lam ^ n) := h1
        _ = c * lam ^ (n + 1) := by ring
  refine RingHom.ext fun f => ?_
  by_contra hne
  have hpos : 0 < Vp.v (φ₁ f - φ₂ f) := pos_iff_ne_zero.2 fun h0 => hne (sub_eq_zero.1 (Vp.eq_zero _ h0))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hlam
  have h2 := (hiter n f).trans (mul_le_of_le_one_left (by simp) hc1.le)
  exact lt_irrefl _ (lt_of_le_of_lt h2 hn)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
