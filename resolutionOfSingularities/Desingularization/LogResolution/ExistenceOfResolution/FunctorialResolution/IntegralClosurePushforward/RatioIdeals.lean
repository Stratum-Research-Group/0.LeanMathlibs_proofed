import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.RatioIdeals
open Polynomial

universe u

section

section

variable {D : Type u} [CommRing D] [IsDomain D]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions (J : Ideal D) : Submodule D (FractionRing D) :=
  Submodule.span D (algebraMap D (FractionRing D) '' (J : Set D))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan (J : Ideal D) (y : FractionRing D) : Submodule D (FractionRing D) :=
  Submodule.span D ((fun j => algebraMap D (FractionRing D) j / y) '' (J : Set D))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers (J : Ideal D) (y : FractionRing D) : Submodule D (FractionRing D) := ⨆ i : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ (i + 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_mem_pow_of_mem_idealSpanInFractions_pow (J : Ideal D) : ∀ m : ℕ, ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J ^ m, ∃ c ∈ J ^ m, algebraMap D (FractionRing D) c = z := by
  intro m
  induction m with
  | zero =>
    intro z hz
    rw [pow_zero, Submodule.mem_one] at hz
    obtain ⟨c, rfl⟩ := hz
    exact ⟨c, by simp, rfl⟩
  | succ m ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c, hc, rfl⟩ := ih a ha
      have hb' : ∃ c' ∈ J, algebraMap D (FractionRing D) c' = b := by
        refine Submodule.span_induction (fun w hw => ?_) ⟨0, J.zero_mem, map_zero _⟩
          (fun w1 w2 _ _ h1 h2 => ?_) (fun r w _ h => ?_) hb
        · obtain ⟨c', hc', rfl⟩ := hw; exact ⟨c', hc', rfl⟩
        · obtain ⟨c1, hc1, rfl⟩ := h1; obtain ⟨c2, hc2, rfl⟩ := h2
          exact ⟨c1 + c2, J.add_mem hc1 hc2, map_add _ _ _⟩
        · obtain ⟨c1, hc1, rfl⟩ := h
          exact ⟨r * c1, J.mul_mem_left r hc1, by rw [map_mul, Algebra.smul_def]⟩
      obtain ⟨c', hc', rfl⟩ := hb'
      exact ⟨c * c', by rw [pow_succ]; exact Ideal.mul_mem_mul hc hc', map_mul _ _ _⟩
    · obtain ⟨c1, hc1, rfl⟩ := ha; obtain ⟨c2, hc2, rfl⟩ := hb
      exact ⟨c1 + c2, Ideal.add_mem _ hc1 hc2, map_add _ _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mul_mem_pow_of_mem_ratioSpan_pow (J : Ideal D) {y : FractionRing D} (hy : y ≠ 0) :
    ∀ m : ℕ, ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ m, y ^ m * z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J ^ m := by
  intro m
  induction m with
  | zero => intro z hz; simpa using hz
  | succ m ih =>
    intro z hz
    rw [pow_succ] at hz
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J).comap (LinearMap.mulLeft D y) :=
      Submodule.span_le.2 fun w hw => by
        obtain ⟨j, hj, rfl⟩ := hw
        show y * (algebraMap D (FractionRing D) j / y) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J
        rw [mul_div_cancel₀ _ hy]; exact Submodule.subset_span ⟨j, hj, rfl⟩
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ m * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J ^ (m + 1)).comap (LinearMap.mulLeft D (y ^ (m + 1))) :=
      Submodule.mul_le.2 fun a ha b hb => by
        show y ^ (m + 1) * (a * b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J ^ (m + 1)
        have e : y ^ (m + 1) * (a * b) = (y ^ m * a) * (y * b) := by ring
        rw [e, pow_succ]
        exact Submodule.mul_mem_mul (ih a ha) (h1 hb)
    exact h2 hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan_le_ratioPowers (J : Ideal D) (y : FractionRing D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
  have := le_iSup (fun i : ℕ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ (i + 1)) 0
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers; simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers_mul_self_le (J : Ideal D) (y : FractionRing D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [← pow_add]
  exact le_iSup_of_le (i + j + 1) (by rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.one_sup_ratioPowers_mul_self_le (J : Ideal D) (y : FractionRing D) : (1 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y) * (1 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y) ≤ 1 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
  rw [Submodule.sup_mul, Submodule.mul_sup, Submodule.mul_sup, one_mul, one_mul, mul_one]
  exact sup_le le_rfl (sup_le le_sup_right ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers_mul_self_le J y).trans le_sup_right))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra (J : Ideal D) (y : FractionRing D) : Subalgebra D (FractionRing D) :=
  Algebra.adjoin D ((fun j => algebraMap D (FractionRing D) j / y) '' (J : Set D))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra_le_one_sup_ratioPowers (J : Ideal D) (y : FractionRing D) {z : FractionRing D} (hz : z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y) :
    z ∈ (1 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y : Submodule D (FractionRing D)) := by
  induction hz using Algebra.adjoin_induction with
  | mem w hw => exact Submodule.mem_sup_right (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan_le_ratioPowers J y (Submodule.subset_span hw))
  | algebraMap c => exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨c, rfl⟩)
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | mul a b _ _ ha hb => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.one_sup_ratioPowers_mul_self_le J y (Submodule.mul_mem_mul ha hb)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal (J : Ideal D) (y : FractionRing D) : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y) :=
  Ideal.span {z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y | (z : FractionRing D) ∈ (fun j => algebraMap D (FractionRing D) j / y) '' (J : Set D)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_ratioPowers_of_mem_ratioIdeal (J : Ideal D) (y : FractionRing D) {z : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y} (hz : z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal J y) :
    (z : FractionRing D) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
  induction hz using Submodule.span_induction with
  | mem w hw => exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan_le_ratioPowers J y (Submodule.subset_span hw)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul a w _ hw =>
    show (a : FractionRing D) * (w : FractionRing D) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra_le_one_sup_ratioPowers J y a.2
    have : (1 ⊔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
      rw [Submodule.sup_mul, one_mul]; exact sup_le le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers_mul_self_le J y)
    exact this (Submodule.mul_mem_mul h1 hw)

end

end

section

section

variable {D : Type u} [CommRing D] [IsDomain D]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_integral_equation (J : Ideal D) {y : FractionRing D} (hy : y ≠ 0) {q : FractionRing D} (hq : q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y) :
    ∃ n : ℕ, ∃ c : ℕ → FractionRing D, (∀ i, c i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.idealSpanInFractions J ^ i) ∧
      y ^ n * q = ∑ i ∈ Finset.range n, c (n - i) * y ^ i := by
  have hP : ∃ n : ℕ, ∃ g : ℕ → FractionRing D, (∀ i, g i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ (i + 1)) ∧ (∀ i, n ≤ i → g i = 0) ∧
      q = ∑ i ∈ Finset.range n, g i := by
    refine Submodule.iSup_induction (fun i : ℕ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ (i + 1))
      (motive := fun q => ∃ n : ℕ, ∃ g : ℕ → FractionRing D, (∀ i, g i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioSpan J y ^ (i + 1)) ∧
        (∀ i, n ≤ i → g i = 0) ∧ q = ∑ i ∈ Finset.range n, g i) hq ?_ ?_ ?_
    · intro m x hx
      refine ⟨m + 1, fun i => if i = m then x else 0, fun i => ?_, fun i hi => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; exact hx
        · exact Submodule.zero_mem _
      · dsimp only; rw [if_neg (by omega)]
      · simp
    · exact ⟨0, fun _ => 0, fun _ => Submodule.zero_mem _, fun _ _ => rfl, by simp⟩
    · rintro x z ⟨n1, g1, a1, b1, rfl⟩ ⟨n2, g2, a2, b2, rfl⟩
      refine ⟨max n1 n2, g1 + g2, fun i => Submodule.add_mem _ (a1 i) (a2 i), fun i hi => ?_, ?_⟩
      · simp [b1 i (by omega), b2 i (by omega)]
      · rw [Pi.add_def, Finset.sum_add_distrib]
        congr 1
        · exact Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi =>
            b1 i (by simpa using hi)
        · exact Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi =>
            b2 i (by simpa using hi)
  obtain ⟨n, g, hg, -, rfl⟩ := hP
  refine ⟨n, fun j => if j = 0 then 0 else y ^ j * g (j - 1), fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact Submodule.zero_mem _
    · have h' := hg (j - 1)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at h'
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mul_mem_pow_of_mem_ratioSpan_pow J hy j _ h'
  · rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    dsimp only
    rw [if_neg (by omega), show n - i - 1 = n - 1 - i by omega]
    rw [show y ^ n = y ^ (n - i) * y ^ i by rw [← pow_add, Nat.sub_add_cancel hi'.le]]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralOverIdeal_zero (J : Ideal D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal J 0 :=
  ⟨1, fun _ => 0, fun _ => zero_mem _, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal_ne_top (J : Ideal D) {x : D} (hx : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal J x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal J (algebraMap D (FractionRing D) x) ≠ ⊤ := by
  set y := algebraMap D (FractionRing D) x with hydef
  have hx0 : x ≠ 0 := fun e => hx (e ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralOverIdeal_zero J)
  have hy : y ≠ 0 := by
    rw [hydef]; exact (IsFractionRing.injective D (FractionRing D)).ne hx0 |>.trans_eq (map_zero _)
  intro htop
  have h1 : (1 : FractionRing D) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioPowers J y := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.mem_ratioPowers_of_mem_ratioIdeal J y (htop ▸ Submodule.mem_top : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal J y)
    simpa using this
  obtain ⟨n, c, hc, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_integral_equation J hy h1
  have hc' : ∀ i, ∃ c' ∈ J ^ i, algebraMap D (FractionRing D) c' = c i := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_mem_pow_of_mem_idealSpanInFractions_pow J i _ (hc i)
  choose c' hc'J hc'e using hc'
  apply hx
  refine ⟨n, fun i => - c' i, fun i => (Ideal.neg_mem_iff _).2 (hc'J i), ?_⟩
  apply IsFractionRing.injective D (FractionRing D)
  rw [map_zero, map_add, map_sum, map_pow, ← hydef]
  simp only [map_mul, map_neg, map_pow, hc'e, ← hydef]
  rw [mul_one] at heq
  rw [heq, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.exists_valuation_of_not_integral_domain (J : Ideal D) {x : D} (hx : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal J x) :
    ∃ V : ValuationSubring (FractionRing D), (∀ a : D, algebraMap D (FractionRing D) a ∈ V) ∧
      ∀ j ∈ J, V.valuation (algebraMap D (FractionRing D) j) < V.valuation (algebraMap D (FractionRing D) x) := by
  set y := algebraMap D (FractionRing D) x with hydef
  have hx0 : x ≠ 0 := fun e => hx (e ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.integralOverIdeal_zero J)
  have hy : y ≠ 0 := by
    rw [hydef]; exact (IsFractionRing.injective D (FractionRing D)).ne hx0 |>.trans_eq (map_zero _)
  obtain ⟨V, hCV, himg⟩ := Ideal.image_subset_nonunits_valuationSubring (A := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y).toSubring)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal J y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioIdeal_ne_top J hx)
  refine ⟨V, fun a => hCV ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y).algebraMap_mem a), fun j hj => ?_⟩
  have hmem : algebraMap D (FractionRing D) j / y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ratioAlgebra J y := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  have h1 : algebraMap D (FractionRing D) j / y ∈ V.nonunits :=
    himg ⟨⟨_, hmem⟩, Ideal.subset_span ⟨j, hj, rfl⟩, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff, map_div₀] at h1
  have hv : V.valuation y ≠ 0 := by simpa using hy
  calc V.valuation (algebraMap D (FractionRing D) j)
      = V.valuation (algebraMap D (FractionRing D) j) / V.valuation y * V.valuation y := by
        rw [div_mul_cancel₀ _ hv]
    _ < 1 * V.valuation y := by
        exact mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hv)
    _ = V.valuation y := one_mul _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.RatioIdeals
