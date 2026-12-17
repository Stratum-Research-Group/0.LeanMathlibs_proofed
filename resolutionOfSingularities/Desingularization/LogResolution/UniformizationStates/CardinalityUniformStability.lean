import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.LargeResidueFieldIsometry
import Desingularization.LogResolution.UniformizationStates.RadicalApproximation
import Desingularization.LogResolution.UniformizationStates.PBasisNonvanishing
open Filter Topology
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

open Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion in
theorem uniformStabilityOfCardinality_of_taylorMapBound {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsAlmostOrthogonalPBasis : ExistsOrthoPBasisOfThick k p) (hTay : TaylorMapBound k p) (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) : UniformStabilityOfCardinality k := by
  intro K _ _ v hValuedFunctionField hThick P _ _ _ hBig η φ Λ M hη hArc hηM hBigO hStab
  by_contra hcon
  push Not at hcon
  choose H hHM hHns using fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 1)) (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  have hc_r : ∀ r : ℕ, (1 : ℝ≥0) < 1 + 1 / ((r : ℝ≥0) + 1) := fun r => by
    have : (0 : ℝ≥0) < 1 / ((r : ℝ≥0) + 1) := by positivity
    exact lt_add_of_pos_right 1 this
  choose N τ hτO hτS using fun r : ℕ => hExistsAlmostOrthogonalPBasis K v hValuedFunctionField.2.1 hThick _ (hc_r r)
  choose T hTc hT hTb using fun r : ℕ => hTay K (N r) (τ r) (hτS r)
  let cf : K × ℕ → P := fun x => PowerSeries.coeff x.2 (φ x.1)
  let a : ℕ → P := fun j =>
    if hi : (Nat.unpair (Nat.unpair j).2).1 < N (Nat.unpair j).1 then
      cf (τ (Nat.unpair j).1 ⟨_, hi⟩, (Nat.unpair (Nat.unpair j).2).2) else 0
  have ha_idx : ∀ r (i : Fin (N r)) m,
      a (Nat.pair r (Nat.pair i m)) = PowerSeries.coeff m (φ (τ r i)) := by
    intro r i m
    have key : ∀ r' (hr : r' = r) (hi : (i : ℕ) < N r'), τ r' ⟨i, hi⟩ = τ r i := by
      rintro _ rfl hi; rfl
    simp [a, cf, Nat.unpair_pair, i.2]
    rw [key _ (by simp)]
  set A : Set P := (M : Set P) ∪ Set.range cf
  have ha : ∀ j, a j ∈ IntermediateField.adjoin k A := by
    intro j
    simp only [a]
    split_ifs
    · exact IntermediateField.subset_adjoin k A (Or.inr ⟨_, rfl⟩)
    · exact zero_mem _
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨h, hhM, hlim⟩ := IsometryFixing.exists_isIsometryFixing_tendsto_of_hasLargeResidueField hE hX hBig M A Set.subset_union_left hBigO a ha U H hHM
  obtain ⟨c0, hc0, hst⟩ := hStab h hhM
  set c' : ℝ := (max c0 0 + 1) / 2 with hc'def
  have hc'pos : 0 < c' := by have := le_max_right c0 0; rw [hc'def]; linarith
  have hc0c' : c0 < c' := by have := le_max_left c0 0; have := max_lt hc0 zero_lt_one; rw [hc'def]; linarith
  have hc'1 : c' < 1 := by have := max_lt hc0 zero_lt_one; rw [hc'def]; linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (3 / (1 - c'))
  set ε : ℝ := 1 / ((r : ℝ) + 1) with hεdef
  have hεpos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hε3 : 3 * ε < 1 - c' := by
    have h1 : 3 / (1 - c') < (r : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    have h2 : ε * ((r : ℝ) + 1) = 1 := by rw [hεdef]; field_simp
    nlinarith
  set c1 : ℝ := 1 + ε with hc1def
  have hq : c1 ^ 2 * c' < 1 := by
    have : c1 ^ 2 ≤ 1 + 3 * ε := by rw [hc1def]; nlinarith
    nlinarith
  obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / (1 - c1 ^ 2 * c'))
  have hτne : ∀ i, 0 < ‖η (τ r i)‖ := fun i => by
    rw [norm_pos_iff]
    intro h0
    have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    exact ne_zero_of_isPBasis (hτS r) (by rw [ringExpChar.eq K p]; exact (Fact.out : p.Prime).one_lt) i
      (η.toRingHom.injective (by simpa using h0))
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
    (hArc.conv (τ r i)).eventually (gt_mem_nhds (mul_pos hc'pos (hτne i))))
  have hU1 : ∀ᶠ n in (U : Filter ℕ), ∀ i : Fin (N r), ∀ m : Fin m0,
      ‖H n (a (Nat.pair r (Nat.pair i m))) - a (Nat.pair r (Nat.pair i m))‖ <
        c' * ‖η (τ r i)‖ / Λ ^ (m : ℕ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun m => ?_
    refine (hlim _).eventually_lt_const ?_
    rw [lt_div_iff₀ (pow_pos hArc.pos _), ha_idx]
    exact lt_of_le_of_lt (hst (τ r i) m) (mul_lt_mul_of_pos_right hc0c' (hτne i))
  have hU2 : ∀ᶠ n in (U : Filter ℕ), n1 ≤ n := Ultrafilter.of_le _ (eventually_ge_atTop n1)
  obtain ⟨n, hn, hnn⟩ := (hU1.and hU2).exists
  have hG : ∀ x m, ‖PowerSeries.coeff m (φ x)‖ * Λ ^ m ≤ ‖η x‖ := by
    intro x m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hArc.const]
    by_cases hx : x = 0
    · simp [hx]
    · exact (hArc.coeff_mul_pow_degree_lt x hx m hm).le
  have hTay' : ∀ g (I : Fin (N r) →₀ ℕ), ‖η (MvPowerSeries.coeff I (T r g))‖ * ∏ i, ‖η (τ r i)‖ ^ I i ≤
      c1 ^ (2 * I.degree) * ‖η g‖ := by
    intro g I
    have := NNReal.coe_le_coe.2 (hTb r v _ (hc_r r).le (hτO r) g I)
    push_cast at this
    simpa [hη, hc1def, hεdef] using this
  have hd : ∀ i m, ‖H n (PowerSeries.coeff m (φ (τ r i))) - PowerSeries.coeff m (φ (τ r i))‖ * Λ ^ m ≤
      c' * ‖η (τ r i)‖ := by
    intro i m
    by_cases hm : m < m0
    · have := hn i ⟨m, hm⟩
      rw [ha_idx, lt_div_iff₀ (pow_pos hArc.pos _)] at this
      exact this.le
    · push Not at hm
      have h1 := hm0 m hm i
      have h2 : ‖H n (PowerSeries.coeff m (φ (τ r i))) - PowerSeries.coeff m (φ (τ r i))‖ ≤
          ‖PowerSeries.coeff m (φ (τ r i))‖ := by
        have h3 := IsUltrametricDist.norm_add_le_max (H n (PowerSeries.coeff m (φ (τ r i))))
          (-PowerSeries.coeff m (φ (τ r i)))
        rw [← sub_eq_add_neg, norm_neg, (hHM n).1, max_self] at h3
        exact h3
      exact (mul_le_mul_of_nonneg_right h2 (pow_pos hArc.pos m).le).trans h1.le
  have hS := isStabilizedWithin_of_isPBasis (p := p) η φ Λ hArc.pos hArc.const hG (T r) (τ r) (hτS r) (hTc r) (hT r) c1 c'
    hc'pos.le (by positivity) hq.le hTay' (H n) (fun g => (hHM n).2 _ (hηM g)) hd
  apply hHns n
  intro g m
  refine (hS g m).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : 1 / (1 - c1 ^ 2 * c') < (n : ℝ) + 1 := by
    have : (n1 : ℝ) ≤ n := by exact_mod_cast hnn
    linarith
  rw [div_lt_iff₀ (by linarith)] at h1
  have h2 : 1 / ((n : ℝ) + 1) < 1 - c1 ^ 2 * c' := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

open Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage in
theorem polyActOfArcDatumCardinality_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsAlmostOrthogonalPBasis : ExistsOrthoPBasisOfThick k p) (hTay : TaylorMapBound k p) (hArc : PolyActOfNearArc k) (hAx : AlmostInvariantNearPerfectClosure k p)
    (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) : PolyActOfArcDatumCardinality k p := by
  have hU := uniformStabilityOfCardinality_of_taylorMapBound hExistsAlmostOrthogonalPBasis hTay hE hX
  intro K _ _ v hV hT hPre
  obtain ⟨P, _, _, _, _, _, η, φ, Λ, F, N, a, hBig, hiso, hArcη, hNN, hG, hηF, hFN, hpw, hTranslateInvariant,
    hRows, hBO, hStab⟩ := hPre
  obtain ⟨c0, hc0, hunif⟩ :=
    hU K v hV hT P hBig η φ Λ F hiso hArcη (fun g => hηF ⟨g, rfl⟩) hBO hStab
  obtain ⟨c2, hc2, hrows⟩ := hRows
  refine hArc K v hV hT P hBig η φ Λ hiso hArcη ?_ hNN hG
  obtain ⟨c3, hc13, hc3⟩ := exists_between (max_lt hc0 hc2)
  obtain ⟨c4, hc34, hc4⟩ := exists_between hc3
  refine ⟨c4, hc4, fun g m hm => ?_⟩
  by_cases hg : g = 0
  · exact ⟨0, ⟨0, map_zero η⟩, by simp [hg]⟩
  have hΛ : 0 < Λ ^ m := pow_pos hArcη.pos m
  have hηg : 0 < ‖η g‖ := norm_pos_iff.2 ((map_ne_zero η).2 hg)
  set τ := PowerSeries.coeff m (φ g) with hτ
  set s := ‖η g‖ / Λ ^ m with hs
  have hs0 : 0 < s := div_pos hηg hΛ
  have hc0' : c0 < c3 := lt_of_le_of_lt (le_max_left _ _) hc13
  have hc2' : c2 < c3 := lt_of_le_of_lt (le_max_right _ _) hc13
  obtain ⟨α, e, hαF, hα⟩ := hAx P hBig F τ (c0 * s) (c3 * s)
    (mul_lt_mul_of_pos_right hc0' hs0) (fun h hh => by
      have := hunif h hh g m
      rw [hs, mul_div_assoc', le_div_iff₀ hΛ]
      exact this)
  obtain ⟨y, hy, hyτ⟩ := hrows g m hm
  have hyτ' : ‖τ - y‖ ≤ c3 * s := by
    rw [hs, mul_div_assoc', le_div_iff₀ hΛ]
    nlinarith
  have hαy : ‖α - y‖ ≤ c3 * s := by
    refine (norm_sub_le_max_norm_sub α τ y).trans (max_le ?_ hyτ')
    rw [norm_sub_rev]; exact hα
  obtain ⟨x, hx, hαx⟩ := tensorDistEq P η.fieldRange.toSubfield F.toSubfield N a
    (fun z hz => hηF hz) hFN hpw hTranslateInvariant α y e (c3 * s) (c4 * s) hαF hy hαy
    (mul_lt_mul_of_pos_right hc34 hs0)
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (AlgHom.mem_fieldRange).1 hx
    exact ⟨z, hz⟩
  · have h1 : ‖τ - x‖ ≤ c4 * s :=
      (norm_sub_le_max_norm_sub τ α x).trans (max_le (hα.trans (by nlinarith)) hαx)
    rw [hs, mul_div_assoc', le_div_iff₀ hΛ] at h1
    exact h1

end Desingularization.LogResolution.AlgClosedValuedFields
