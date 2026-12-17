import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.DifferenceBound
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.FarRootsEstimates
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.SmoothModelExistence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_henselian_lift {p : ℕ} (hp : p.Prime) {ϑ : ℝ≥0} (hϑ2 : ϑ < 1) (hRC : IsRamifiedReducible Ω w p)
    {l E : IntermediateField k Ω} (hlE : l ≤ E) (hd : ∀ T, dist w T E = dist w T l) {U c a : Ω} {j : ℕ}
    (hj : 0 < j) (hAD : affineData w p ϑ l U c a j (dist w U l)) :
    affineData w p ϑ E U c a j (dist w U E) := by
  obtain ⟨ha, hc, hadm, hs, hL⟩ := hAD
  rw [hd U]
  refine ⟨hlE ha, hlE hc, fun h => ⟨hlE hc, (hadm h).2⟩, hs, ?_⟩
  intro i hi c' hc' b hb
  by_contra hcon
  rw [not_le] at hcon
  have hci : IsAdmissible w p ϑ (dist w U l) l U c i :=
    Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.bound_mono w hp hi.le (FarRoots.dist_le U hc) (hadm hj)
  have h3 := hRC U c' c b i
  have h5 : w (p : Ω) * max (w (U - c')) (w (U - c)) ^ p ^ i < dist w U l ^ p ^ i := by
    rcases le_total (w (U - c')) (w (U - c)) with h | h
    · rw [max_eq_right h]; exact hci.2.trans_le (mul_le_of_le_one_left' hϑ2.le)
    · rw [max_eq_left h]; exact hc'.2.trans_le (mul_le_of_le_one_left' hϑ2.le)
  have h6 := h3.trans_lt (max_lt hcon h5)
  have h7 : dist w ((U - c) ^ p ^ i) l < dist w U l ^ p ^ i := by
    rw [← hd]
    exact (FarRoots.dist_le _ (E.add_mem hb (pow_mem (sub_mem hc'.1 (hlE hc)) _))).trans_lt h6
  obtain ⟨b', hb', h8⟩ := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.exists_lt_of_dist_lt w _ l h7
  exact absurd (hL i hi c hci b' hb') (not_le.2 h8)

theorem roots_far_zero {p : ℕ} (hp : p.Prime) {ϑ : ℝ≥0} (hϑ2 : ϑ < 1) (hRC : IsRamifiedReducible Ω w p)
    (hB : ValuedFieldExtensions.HenselizationUniversalProperty k Ω w) (hI : ValuedFieldExtensions.HenselizationHasIsomorphicValueGroup k Ω w) (h2 : IsAffineTwoReducible k Ω w p ϑ) {l : IntermediateField k Ω}
    {U c a : Ω} {j : ℕ} (hj : 0 < j) (hAD : affineData w p ϑ l U c a j (dist w U l)) (G : Polynomial Ω)
    (hG : G ≠ 0) (hcf : Coefficients l G) (hdeg : G.natDegree < p ^ j) (τ : Ω) (hτ : G.eval τ = 0) :
    dist w U l ≤ w (U - τ) := by
  obtain ⟨⟨E, hE⟩, hsub, -, h4⟩ := hB l
  obtain ⟨-, -, hd⟩ := h4 E hE
  have hlE : l ≤ E := fun x hx => by
    have := hsub hx
    rw [← hE] at this
    exact this
  rw [← hd U]
  exact h2 E U c a j (hI l E hE) (exists_henselian_lift hp hϑ2 hRC hlE hd hj hAD) G hG (fun i => hlE (hcf i))
    hdeg τ hτ

theorem far_zero {p : ℕ} {l : IntermediateField k Ω} {a b : Ω} {j : ℕ} {ρ : ℝ≥0} (hj : 0 < j)
    (h3 : ∀ e ∈ l, ρ ^ p ^ j ≤ w (a - e ^ p)) (hb : b ∈ l) (hb0 : b ≠ 0) :
    ∀ d ∈ l, (ρ / w b) ^ p ^ j ≤ w (a / b ^ p ^ j - d ^ p) := by
  intro d hd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hq : b ^ p ^ (i + 1) ≠ 0 := pow_ne_zero _ hb0
  have key : a / b ^ p ^ (i + 1) - d ^ p = (a - (b ^ p ^ i * d) ^ p) / b ^ p ^ (i + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_succ]
    field_simp
  rw [key, map_div₀, map_pow, div_pow]
  gcongr
  exact h3 _ (mul_mem (pow_mem hb _) hd)

theorem far_shift {p : ℕ} (hp : p.Prime) {l : IntermediateField k Ω} {a : Ω} {κ : ℝ≥0}
    (hpκ : w (p : Ω) < κ) (hκ1 : κ ≤ 1) (hfar : ∀ d ∈ l, κ ≤ w (a - d ^ p)) (e ν : k) (hν : ν ^ p = -e)
    (he : w (algebraMap k Ω e) ≤ 1) (ha1 : w (a + algebraMap k Ω e) ≤ 1) :
    ∀ d ∈ l, κ ≤ w (a + algebraMap k Ω e - d ^ p) := by
  intro d hd
  have hνe : algebraMap k Ω ν ^ p = -algebraMap k Ω e := by rw [← map_pow, hν, map_neg]
  rcases le_or_gt (w d) 1 with h | h
  · have hν1 : w (algebraMap k Ω ν) ≤ 1 := by
      refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
      rw [← map_pow, hνe, Valuation.map_neg, one_pow]; exact he
    have err := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_add_pow_le w hp 1 d (algebraMap k Ω ν) 1 h hν1
    simp only [pow_one, one_pow, mul_one] at err
    have hmem : d + algebraMap k Ω ν ∈ l := add_mem hd (l.algebraMap_mem ν)
    have e1 : a + algebraMap k Ω e - d ^ p = (a - (d + algebraMap k Ω ν) ^ p) +
        ((d + algebraMap k Ω ν) ^ p - d ^ p - algebraMap k Ω ν ^ p) := by rw [hνe]; ring
    rw [e1, Valuation.map_add_eq_of_lt_left _ (err.trans_lt (hpκ.trans_le (hfar _ hmem)))]
    exact hfar _ hmem
  · have h1 : 1 < w (d ^ p) := by rw [map_pow]; exact one_lt_pow₀ h hp.ne_zero
    rw [Valuation.map_sub_eq_of_lt_right _ (ha1.trans_lt h1)]
    exact hκ1.trans h1.le

theorem exists_center {l : IntermediateField k Ω} {U c : Ω} (hc : c ∈ l) (hConv : IsConvergent w U c) {r : ℝ≥0}
    (hr : dist w U l < r) :
    ∃ c'' ∈ l, w (U - c'') < r ∧ w (U - c'') ≤ w (U - c) ∧ IsConvergent w U c'' := by
  by_cases hRr : w (U - c) < r
  · exact ⟨c, hc, hRr, le_rfl, hConv⟩
  rw [not_lt] at hRr
  have hρU : dist w U l ≤ w U := by
    have := FarRoots.dist_le (w := w) U (zero_mem l)
    rwa [sub_zero] at this
  rcases hρU.eq_or_lt with h | h
  · exact ⟨0, zero_mem l, by rw [sub_zero, ← h]; exact hr, by rw [sub_zero, ← h]; exact hr.le.trans hRr,
      Or.inl rfl⟩
  · obtain ⟨c'', hc'', h1⟩ := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.exists_lt_of_dist_lt w U l (lt_min hr h)
    have h2 : w (U - c'') < w U := h1.trans_le (min_le_right _ _)
    refine ⟨c'', hc'', h1.trans_le (min_le_left _ _), (h1.le.trans (min_le_left _ _)).trans hRr,
      Or.inr ⟨?_, h2⟩⟩
    have : c'' = -(U - c'') + U := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg])]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
