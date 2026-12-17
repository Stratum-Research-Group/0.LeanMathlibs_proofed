import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.Henselization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.PerfectBaseField.BaseField
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace AlgebraicApproximation

variable {k : Type u} [Field k] {P : Type u} [NormedField P] [Algebra k P]

lemma frobenius_add {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have h := map_add (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using h

lemma frobenius_sub {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  have h := map_sub (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using h

lemma le_pow_of_le (M : IntermediateField k P) {p : ℕ} {x : P} {e : ℕ} (h : x ^ p ^ e ∈ M) (f : ℕ) :
    x ^ p ^ (e + f) ∈ M := by
  rw [pow_add, pow_mul]
  exact pow_mem h _

def perfectClosure (M : IntermediateField k P) (p : ℕ) [Fact p.Prime] [CharP P p] : IntermediateField k P where
  carrier := {x | ∃ e : ℕ, x ^ p ^ e ∈ M}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [mul_pow]
    exact M.mul_mem (le_pow_of_le M he f) (by rw [Nat.add_comm]; exact le_pow_of_le M hf e)
  one_mem' := ⟨0, by simpa using M.one_mem⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [frobenius_add]
    exact M.add_mem (le_pow_of_le M he f) (by rw [Nat.add_comm]; exact le_pow_of_le M hf e)
  zero_mem' := ⟨0, by simpa using M.zero_mem⟩
  algebraMap_mem' r := ⟨0, by simpa using M.algebraMap_mem r⟩
  inv_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [inv_pow]; exact M.inv_mem he⟩

end AlgebraicApproximation

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AlgebraicApproximation in
theorem invariantUnderInversion_of_inv_mem {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ValuedFieldExtensions.trivialValuation k Ω w → LocalUniformization.LocalUniformizationOfAlgebraic k Ω w p)
    (hU : universalExtension.{u})
    (hT : ∀ (P : Type u) [NormedField P] [Algebra k P] (c : k), c ≠ 0 → ‖algebraMap k P c‖ = 1) :
    InvariantUnderInversion k p := by
  intro P _ _ _ hBig M τ r r' hrr hyp
  haveI := hBig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  let w := NormedField.valuation (K := P)
  have hw : ValuedFieldExtensions.trivialValuation k P w := Or.inl fun c hc =>
    NNReal.eq (by rw [valuation_eq, NNReal.coe_one]; exact hT P c hc)
  obtain ⟨s, hrs, hsr'⟩ := exists_between hrr
  obtain ⟨s', hss', hs'r'⟩ := exists_between hsr'
  obtain ⟨c, hcC, hTc⟩ := exists_near_algebraic hBig M τ r s hrs hyp
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hTc
  let E₀ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.AlgebraicApproximation.perfectClosure M p
  let E := ValuedFieldExtensions.HenselizationClosure.henselizationField w E₀
  have hG : LocalUniformization.HasIsomorphicValueGroup w E := ValuedFieldExtensions.henselizations_isomorphic (p := p) hw (ValuedFieldExtensions.henselization_isHenselian hw) E₀ E rfl
  have hME : M ≤ E := fun x hx =>
    ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w E₀ (show x ∈ E₀ from ⟨0, by simpa using hx⟩)
  have hcI : IsIntegral E c := by
    obtain ⟨f, hfm, hf⟩ := (mem_algebraicClosure_iff.1 hcC).isIntegral
    refine ⟨f.map (IntermediateField.inclusion hME : M →+* E), hfm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hf
  by_cases key : ∀ τ', aeval τ' (minpoly E c) = 0 → w (τ - τ') < LocalUniformization.dist w τ E
  · exfalso
    obtain ⟨j, hj, -, a, haE, ha⟩ := hA1 P w hw E τ c hG hcI key
    have hdpos : 0 < LocalUniformization.dist w τ E ^ p ^ j := lt_of_le_of_lt zero_le ha
    obtain ⟨a', ha'E₀, haa'⟩ := ((ValuedFieldExtensions.HenselizationClosure.mem_henselization w E₀).1 haE).2 _ hdpos
    have h1 : w (τ ^ p ^ j - a') < LocalUniformization.dist w τ E ^ p ^ j := by
      have hadd := w.map_add (τ ^ p ^ j - a) (a - a')
      rw [sub_add_sub_cancel] at hadd
      exact lt_of_le_of_lt hadd (max_lt ha haa')
    obtain ⟨e, he⟩ := ha'E₀
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a' (pow_pos (Fact.out : p.Prime).pos j)
    have hbE : b ∈ E := ValuedFieldExtensions.HenselizationClosure.self_subset_henselization w E₀
      (show b ∈ E₀ from ⟨j + e, by rw [pow_add, pow_mul, hb]; exact he⟩)
    have h2 : w (τ - b) ^ p ^ j = w (τ ^ p ^ j - a') := by rw [← map_pow, frobenius_sub, hb]
    have h3 : LocalUniformization.dist w τ E ≤ w (τ - b) := ValuedFieldExtensions.HenselizationClosure.dist_le w τ E hbE
    have h4 := pow_le_pow_left₀ zero_le h3 (p ^ j)
    rw [h2] at h4
    exact absurd h1 (not_lt.2 h4)
  · push_neg at key
    obtain ⟨c', hc', hdc'⟩ := key
    obtain ⟨h, hh, hhc⟩ := conj_isometry_of hU hBig E hG c c' hcI hc'
    have h1 := hyp h ⟨hh.1, fun x hx => hh.2 x (hME hx)⟩
    have h2 : ‖h τ - c'‖ ≤ s := by rw [← hhc, ← map_sub, hh.1]; exact hTc
    have h3 : ‖τ - c'‖ ≤ s :=
      (norm_sub_le_max_three τ (h τ) c').trans (max_le (by rw [norm_sub_rev]; linarith) h2)
    have h4 : LocalUniformization.dist w τ E < s'.toNNReal := by
      refine lt_of_le_of_lt hdc' ?_
      rw [← NNReal.coe_lt_coe, valuation_eq, Real.coe_toNNReal _ (by linarith)]
      linarith
    obtain ⟨e0, he0, he0'⟩ := ValuedFieldExtensions.HenselizationClosure.exists_lt_of_dist_lt w τ E h4
    obtain ⟨a, haE₀, hea⟩ :=
      ((ValuedFieldExtensions.HenselizationClosure.mem_henselization w E₀).1 he0).2 _ (lt_of_le_of_lt zero_le he0')
    obtain ⟨e, he⟩ := haE₀
    refine ⟨a, e, he, ?_⟩
    have h5 : w (τ - a) < s'.toNNReal := by
      have hadd := w.map_add (τ - e0) (e0 - a)
      rw [sub_add_sub_cancel] at hadd
      exact lt_of_le_of_lt hadd (max_lt he0' hea)
    have h6 := NNReal.coe_lt_coe.2 h5
    rw [valuation_eq, Real.coe_toNNReal _ (by linarith)] at h6
    linarith

theorem invariantUnderInversion_sub {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {p : ℕ} (h0 : InvariantUnderInversion k₀ p) :
    InvariantUnderInversion k p := by
  intro P _ _ _ hBig M τ r r' hrr hyp
  letI : Algebra k₀ P := ((algebraMap k P).comp (algebraMap k₀ k)).toAlgebra
  haveI : IsScalarTower k₀ k P := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hBig₀ : LargeAction k₀ P := by
    obtain ⟨S, hS, h1, hG⟩ := hBig.unc
    refine ⟨hBig.ac, hBig.sph, hBig.onto, S, hS, h1, fun G d => ?_⟩
    have hGd := hG (G.map (algebraMap k₀ k)) d
    rwa [MvPolynomial.coeff_map, MvPolynomial.aeval_map_algebraMap,
      ← IsScalarTower.algebraMap_apply] at hGd
  obtain ⟨a, e, ha, hτa⟩ := h0 P hBig₀ (M.restrictScalars k₀) τ r r' hrr (fun h hh => by
    let h' : P ≃ₐ[k] P := { h.toRingEquiv with commutes' := fun c => hh.2 _ (M.algebraMap_mem c) }
    exact hyp h' ⟨hh.1, hh.2⟩)
  exact ⟨a, e, ha, hτa⟩

theorem invariantUnderInversion_of_isAlgClosed {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω] [IsAlgClosed Ω]
      (w : Valuation Ω ℝ≥0), ValuedFieldExtensions.trivialValuation (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω w → LocalUniformization.LocalUniformizationOfAlgebraic (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.BaseField k p) Ω w p)
    (hU : AlgebraicApproximation.universalExtension.{u}) : InvariantUnderInversion k p :=
  invariantUnderInversion_sub (invariantUnderInversion_of_inv_mem hA1 hU fun P _ _ c hc => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField.norm_eq p (algebraMap _ P) hc)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
