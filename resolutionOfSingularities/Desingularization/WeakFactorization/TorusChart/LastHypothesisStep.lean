import Desingularization.WeakFactorization.TorusChart.PrincipalGenerator.PrincipalGenerator
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.TorusChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.WeakFactorization.TorusChart.PrincipalGenerator

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (X : ToricChart k K)
lemma weight_add (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  simp only [ToricChart.weight, map_add]
lemma weight_sub (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight, map_sub]
lemma weight_zsmul (z : ℤ) (a : Fin X.dim → ℤ) : X.weight (z • a) = z * X.weight a := by
  simp only [ToricChart.weight, map_zsmul, smul_eq_mul]
lemma weight_nsmul (z : ℕ) (a : Fin X.dim → ℤ) : X.weight (z • a) = z * X.weight a := by
  unfold ToricChart.weight
  rw [map_nsmul, nsmul_eq_mul]
lemma weight_sum {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.weight (∑ i ∈ s, f i) = ∑ i ∈ s, X.weight (f i) := by
  simp only [ToricChart.weight, map_sum]
end

variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

def scaledCoordinate (i : Fin T.numCoords) (m : Fin X.dim → ℤ) : ℤ := T.coordShifted i ((N : ℤ) • m - X.weight m • T.weightMap)

lemma scaledCoordinate_eq (i : Fin T.numCoords) (m : Fin X.dim → ℤ) :
    scaledCoordinate T i m = N * T.coordShifted i m - X.weight m * T.coordShifted i T.weightMap := by
  simp only [scaledCoordinate, map_sub, map_zsmul, smul_eq_mul]

lemma rationalExponent_eq (i : Fin T.numCoords) (m : Fin X.dim → ℤ) : T.coordinateExponent i m = (scaledCoordinate T i m : ℚ) / N := rfl

lemma coordinate_add_index (cf : CoefficientFamily T) (hN : 0 < N) (l : ℤ) (i : Fin T.numCoords) :
    T.coordShifted i (cf.coefficient (l + N)) = T.coordShifted i (cf.coefficient l) + T.coordShifted i T.weightMap := by
  have h := cf.periodic l i
  rw [rationalExponent_eq, scaledCoordinate_eq] at h
  have hw : X.weight (cf.coefficient (l + N) - cf.coefficient l - T.weightMap) = 0 := by
    rw [weight_sub, weight_sub, cf.2, cf.2, T.3]; ring
  rw [hw, zero_mul, sub_zero, div_eq_zero_iff] at h
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  rcases h with h | h
  · have h' : (N : ℤ) * T.coordShifted i (cf.coefficient (l + N) - cf.coefficient l - T.weightMap) = 0 := by
      exact_mod_cast h
    have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have h0 := (mul_eq_zero.mp h').resolve_left hNz
    rw [map_sub, map_sub] at h0
    linarith
  · exact absurd h hN'

lemma scaledCoordinate_periodic (cf : CoefficientFamily T) (hN : 0 < N) (l : ℤ) (i : Fin T.numCoords) :
    scaledCoordinate T i (cf.coefficient (l + N)) = scaledCoordinate T i (cf.coefficient l) := by
  rw [scaledCoordinate_eq, scaledCoordinate_eq, coordinate_add_index T cf hN, cf.2, cf.2]
  push_cast
  ring

lemma scaledCoordinate_periodic_mul (cf : CoefficientFamily T) (hN : 0 < N) (l : ℤ) (i : Fin T.numCoords) (j : ℤ) :
    scaledCoordinate T i (cf.coefficient (l + N * j)) = scaledCoordinate T i (cf.coefficient l) := by
  refine Int.induction_on j ?_ ?_ ?_
  · simp
  · intro n ih
    have e : l + (N : ℤ) * ((n : ℤ) + 1) = (l + (N : ℤ) * n) + N := by ring
    rw [e, scaledCoordinate_periodic T cf hN, ih]
  · intro n ih
    have e : l + (N : ℤ) * (-(n : ℤ) - 1) + N = l + (N : ℤ) * -(n : ℤ) := by ring
    have h := scaledCoordinate_periodic T cf hN (l + (N : ℤ) * (-(n : ℤ) - 1)) i
    rw [e] at h
    rw [← h, ih]

lemma unitCoordinate_eq_zero_of_monomial (hQR : ∀ m, X.weight m = 0 → (X.monomial m ∈ R ↔ m ∈ T.exponentSet)) {μ v : K} (hμ : μ ∈ _root_.Desingularization.LogRegularModels.monomials D R)
    (hv : v ∈ R) (hv' : v⁻¹ ∈ R) {f0 : Fin X.dim → ℤ} (hf0 : X.weight f0 = 0) (he : X.monomial f0 = v * μ) (j : T.UnitIndex) :
    T.unitShifted j f0 = 0 := by
  have hf0R : X.monomial f0 ∈ R := by rw [he]; exact R.mul_mem hv hμ.1
  have hge : 0 ≤ T.unitShifted j f0 := ((hQR f0 hf0).1 hf0R).2.2 j
  have hPR : (∏ i, T.coordinate i) ∈ R := Subalgebra.prod_mem R (fun i _ => (T.6 i).1)
  have hPrad : (∏ i, T.coordinate i) ∈ _root_.Desingularization.LogRegularModels.radical R (D R) := by
    rw [T.8]
    exact ⟨hPR, 1, by rw [pow_one]; exact mem_span_of_mem (Set.mem_singleton _)⟩
  obtain ⟨_, n, hn⟩ := hPrad
  have hDsub : D R ⊆ _root_.Desingularization.LogRegularModels.radical R {μ} := fun x hx => hμ.2.2 hx
  obtain ⟨_, n', hn'⟩ := mem_radical_of_mem_span hμ.1 hDsub _ hn
  obtain ⟨r, hr, hrμ⟩ := mem_span_singleton.mp hn'
  have hP : (∏ i, T.coordinate i) = X.monomial (∑ i, T.exponentVectors (Sum.inl i)) := by
    rw [monomial_sum]; rfl
  have hμ0 : μ ≠ 0 := hμ.2.1
  have hv0 : v ≠ 0 := by
    rintro rfl; exact monomial_ne_zero X f0 (by rw [he, zero_mul])
  have hmem : X.monomial ((n * n') • (∑ i, T.exponentVectors (Sum.inl i)) - f0) ∈ R := by
    rw [monomial_sub, monomial_nsmul, ← hP, pow_mul, hrμ, he]
    have e : r * μ / (v * μ) = r * v⁻¹ := by field_simp
    rw [e]; exact R.mul_mem hr hv'
  have hw2 : X.weight ((n * n') • (∑ i, T.exponentVectors (Sum.inl i)) - f0) = 0 := by
    rw [weight_sub, weight_nsmul, weight_sum, hf0]
    simp [T.toToricBasis.7]
  have hle := ((hQR _ hw2).1 hmem).2.2 j
  have hdual : ∀ i, T.unitShifted j (T.exponentVectors (Sum.inl i)) = 0 := by
    intro i
    unfold ToricBasis.unitShifted
    rw [T.toToricBasis.8]
    simp
  rw [map_sub, map_nsmul, map_sum] at hle
  simp only [hdual, Finset.sum_const_zero, smul_zero, zero_sub] at hle
  omega

theorem principal_of_weight_summands (cf : CoefficientFamily T) (hC : GoodChart X) (hN : 0 < N) (S : Finset ℤ) (hS : ∃ m ∈ X.exponentCone, X.weight m ∈ S)
    (hw : ∀ w : ℤ, 0 ≤ w → w < N → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (coefficientIdeal X cf.coefficient S w) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (coefficientIdeal X cf.coefficient S w) R)
    (hsum : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (fun R₀ => _root_.Desingularization.LogRegularModels.spanIn R₀ (⋃ w ∈ Finset.range N,
      {f | ∃ g ∈ coefficientIdeal X cf.coefficient S w R₀, f = g ^ N * X.monomial ((N : ℤ) • cf.coefficient w - (w : ℤ) • T.weightMap)})) R) :
    ∃ g ∈ X.exponentCone, T.Marked g ∧ X.weight g ∈ S ∧ ∀ m ∈ X.exponentCone, X.weight m ∈ S → ∀ i, T.coordinateExponent i g ≤ T.coordinateExponent i m := by
  obtain ⟨-, -, hgood⟩ := hC
  obtain ⟨-, ⟨d, zz, -, hmax, -⟩, -, hQR⟩ := hgood N sg R D T
  obtain ⟨m0, hm0, hm0S⟩ := hS
  obtain ⟨γ, hγ⟩ := hsum
  beta_reduce at hγ
  
  have memCI : ∀ m ∈ X.exponentCone, X.weight m ∈ S → ∀ w : ℤ,
      X.monomial (m + cf.coefficient (w - X.weight m) - cf.coefficient w) ∈ coefficientIdeal X cf.coefficient S w R := by
    intro m hm hmS w
    unfold coefficientIdeal
    exact mem_span_of_mem ⟨_, ⟨m, hm, hmS, rfl⟩, rfl⟩
  have memE : ∀ m ∈ X.exponentCone, X.weight m ∈ S → ∀ w : ℕ, w < N →
      X.monomial ((N : ℤ) • m + (N : ℤ) • cf.coefficient ((w : ℤ) - X.weight m) - (w : ℤ) • T.weightMap) ∈
        (⋃ w ∈ Finset.range N, {f | ∃ g ∈ coefficientIdeal X cf.coefficient S w R,
          f = g ^ N * X.monomial ((N : ℤ) • cf.coefficient w - (w : ℤ) • T.weightMap)}) := by
    intro m hm hmS w hw
    rw [Set.mem_iUnion₂]
    refine ⟨w, Finset.mem_range.2 hw, _, memCI m hm hmS w, ?_⟩
    rw [← monomial_natCast_zsmul, ← monomial_add]
    congr 1
    simp only [smul_sub, smul_add]
    abel
  obtain ⟨e0, he0E, -, y, hy, he0⟩ := exists_unit_mul_generator hmax hγ
    ⟨_, memE m0 hm0 hm0S 0 hN, monomial_ne_zero _ _⟩
  have hdiv := exists_mul_of_mem_span hγ hy he0
  rw [Set.mem_iUnion₂] at he0E
  obtain ⟨w0, hw0, g0, hg0, rfl⟩ := he0E
  have hw0N : w0 < N := Finset.mem_range.1 hw0
  obtain ⟨hpr, hmono⟩ := hw w0 (by positivity) (by exact_mod_cast hw0N)
  obtain ⟨δ, hδ⟩ := hpr
  have hδ' := hδ
  unfold coefficientIdeal at hδ'
  obtain ⟨t0, ht0F, -, y1, hy1, ht0⟩ := exists_unit_mul_generator hmax hδ'
    ⟨_, ⟨_, ⟨m0, hm0, hm0S, rfl⟩, rfl⟩, monomial_ne_zero _ _⟩
  obtain ⟨f1, ⟨m1, hm1, hm1S, rfl⟩, rfl⟩ := ht0F
  have hy10 : y1 ≠ 0 := hy1.2.1
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact monomial_ne_zero X _ (by rw [ht0, mul_zero])
  obtain ⟨r0, hr0, hg0r⟩ := mem_span_singleton.mp (hδ ▸ hg0)
  
  have hf1w : X.weight (m1 + cf.coefficient ((w0 : ℤ) - X.weight m1) - cf.coefficient w0) = 0 := by
    rw [weight_sub, weight_add, cf.2, cf.2]; ring
  refine ⟨m1, hm1, ?_, hm1S, ?_⟩
  · 
    intro j hj
    have hne : ∃ e ∈ coefficientIdeal X cf.coefficient S w0 R ∩ _root_.Desingularization.LogRegularModels.monomials D R, e ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hbot : Submodule.span (↥R) (coefficientIdeal X cf.coefficient S w0 R ∩
          _root_.Desingularization.LogRegularModels.monomials D R) = ⊥ := Submodule.span_eq_bot.mpr hno
      have hmem := memCI m1 hm1 hm1S w0
      rw [hmono, mem_span_iff_mem_submodule_span, hbot, Submodule.mem_bot] at hmem
      exact monomial_ne_zero _ _ hmem
    have hδ2 : _root_.Desingularization.LogRegularModels.spanIn R
        (coefficientIdeal X cf.coefficient S w0 R ∩ _root_.Desingularization.LogRegularModels.monomials D R) =
        _root_.Desingularization.LogRegularModels.spanIn R {δ} := by
      rw [← hδ]; exact hmono.symm
    obtain ⟨μ, hμ, -, y2, hy2, hμδ⟩ := exists_unit_mul_generator hmax hδ2 hne
    have hy20 : y2 ≠ 0 := hy2.2.1
    have he : X.monomial (m1 + cf.coefficient ((w0 : ℤ) - X.weight m1) - cf.coefficient w0) = (y1 * y2⁻¹) * μ := by
      rw [ht0, hμδ]; field_simp
    have hv : y1 * y2⁻¹ ∈ R := R.mul_mem hy1.1 hy2.2.2
    have hv' : (y1 * y2⁻¹)⁻¹ ∈ R := by
      rw [mul_inv, inv_inv]; exact R.mul_mem hy1.2.2 hy2.1
    have hu := unitCoordinate_eq_zero_of_monomial T hQR hμ.2 hv hv' hf1w he ⟨j, hj⟩
    rw [T.9 ⟨j, hj⟩ _ hf1w] at hu
    simp only [Pi.sub_apply, Pi.add_apply, cf.marked _ j hj, add_zero, sub_zero] at hu
    exact hu
  · 
    intro m hm hmS i
    set ls : ℤ := (w0 : ℤ) - X.weight m1 with hls
    set q : ℤ := (X.weight m + ls) / N with hq
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    set w : ℤ := (X.weight m + ls) % N with hwdef
    have hw0' : 0 ≤ w := Int.emod_nonneg _ hNz.ne'
    have hwN : w < N := Int.emod_lt_of_pos _ hNz
    have hwq : w = X.weight m + ls - N * q := by rw [hwdef, hq, Int.emod_def]
    obtain ⟨s, hs, hsx⟩ := hdiv _ (mem_span_of_mem (memE m hm hmS w.toNat (by omega)))
    rw [Int.toNat_of_nonneg hw0'] at hsx
    
    set F1 : Fin X.dim → ℤ := (N : ℤ) • (m1 + cf.coefficient ((w0 : ℤ) - X.weight m1) - cf.coefficient w0) +
      ((N : ℤ) • cf.coefficient w0 - (w0 : ℤ) • T.weightMap) with hF1
    set F : Fin X.dim → ℤ := (N : ℤ) • m + (N : ℤ) • cf.coefficient (w - X.weight m) - w • T.weightMap with hF
    have hquot : X.monomial (F - F1) ∈ R := by
      have e1 : X.monomial F1 = X.monomial (m1 + cf.coefficient ((w0 : ℤ) - X.weight m1) - cf.coefficient w0) ^ N *
          X.monomial ((N : ℤ) • cf.coefficient w0 - (w0 : ℤ) • T.weightMap) := by
        rw [hF1, monomial_add, monomial_natCast_zsmul]
      have e2 : X.monomial (F - F1) = s * (r0 * y1⁻¹) ^ N := by
        have hM : X.monomial ((N : ℤ) • cf.coefficient w0 - (w0 : ℤ) • T.weightMap) ≠ 0 := monomial_ne_zero _ _
        have hy1N : y1 ^ N * y1⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy10, one_pow]
        rw [monomial_sub, hsx, hg0r, e1, ht0, div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hy10 hδ0)) hM),
          mul_pow, mul_pow, mul_pow]
        linear_combination (-(s * r0 ^ N * δ ^ N * X.monomial ((N : ℤ) • cf.coefficient w0 - (w0 : ℤ) • T.weightMap))) * hy1N
      rw [e2]
      exact R.mul_mem hs (R.pow_mem (R.mul_mem hr0 hy1.2.2) _)
    have hFw : X.weight (F - F1) = 0 := by
      rw [hF, hF1]
      simp only [weight_sub, weight_add, weight_zsmul, cf.2, T.3]
      ring
    have hcs := ((hQR _ hFw).1 hquot).2.1 i
    rw [hF, hF1] at hcs
    simp only [map_sub, map_add, map_zsmul, smul_eq_mul] at hcs
    
    have hper := scaledCoordinate_periodic_mul T cf hN ls i (-q)
    have harg : ls + (N : ℤ) * -q = w - X.weight m := by rw [hwq]; ring
    rw [harg, scaledCoordinate_eq, scaledCoordinate_eq, cf.2, cf.2] at hper
    have hl : (w0 : ℤ) = ls + X.weight m1 := by rw [hls]; ring
    have key : (N : ℤ) * T.coordShifted i m1 - X.weight m1 * T.coordShifted i T.weightMap ≤
        (N : ℤ) * T.coordShifted i m - X.weight m * T.coordShifted i T.weightMap := by
      rw [hl] at hcs
      ring_nf at hcs hper ⊢
      linarith
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    rw [rationalExponent_eq, rationalExponent_eq]
    apply div_le_div_of_nonneg_right _ hNq.le
    rw [scaledCoordinate_eq, scaledCoordinate_eq]
    exact_mod_cast key

end

theorem last_hypothesis_step (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LastLevel' k := by
  unfold LastLevel'
  intro K _ _ X N sg R D T cf Λ r hC hN _ _ _ hΛ hL hsum
  unfold LevelCondition at hL ⊢
  intro S hS hcard
  by_cases h : Λ.card < S.card + r
  · exact hL S hS h
  · have heq : S.card + r = Λ.card := by omega
    obtain ⟨hw, hs⟩ := hsum S hS heq
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp only [Finset.card_empty, zero_add] at heq
      omega
    obtain ⟨l, hl⟩ := hne
    obtain ⟨m, hm, hml⟩ := hΛ l (hS hl)
    exact principal_of_weight_summands T cf hC hN S ⟨m, hm, hml ▸ hl⟩ hw hs

end Desingularization.WeakFactorization.TorusChart
