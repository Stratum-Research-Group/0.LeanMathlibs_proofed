import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GeneratorSaturation
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

private def consCastAddHom (r : ℕ) : ℤ × (Fin r → ℤ) →+ (Fin (r + 1) → ℚ) where
  toFun q := Fin.cons (q.1 : ℚ) (fun i => (q.2 i : ℚ))
  map_zero' := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_add' a b := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp

private theorem ratCoords_zero {r : ℕ} (q : ℤ × (Fin r → ℤ)) : consCastAddHom r q 0 = (q.1 : ℚ) := rfl

private theorem ratCoords_succ {r : ℕ} (q : ℤ × (Fin r → ℤ)) (i : Fin r) :
    consCastAddHom r q i.succ = (q.2 i : ℚ) := rfl

private theorem ratCoords_injective (r : ℕ) : Function.Injective (consCastAddHom r) := by
  intro a b h
  refine Prod.ext ?_ (funext fun i => ?_)
  · have := congrFun h 0
    rw [ratCoords_zero, ratCoords_zero] at this
    exact_mod_cast this
  · have := congrFun h i.succ
    rw [ratCoords_succ, ratCoords_succ] at this
    exact_mod_cast this

private theorem exists_nsmul_mem_closure_iff_exists_nonneg_combination {r : ℕ} (S : Finset (ℤ × (Fin r → ℤ))) (q : ℤ × (Fin r → ℤ)) :
    (∃ n : ℕ, 0 < n ∧ n • q ∈ AddSubmonoid.closure (S : Set (ℤ × (Fin r → ℤ)))) ↔
      ∃ l : S → ℚ, (∀ g, 0 ≤ l g) ∧ ∑ g, l g • consCastAddHom r g.1 = consCastAddHom r q := by
  classical
  constructor
  · rintro ⟨n, hn, hq⟩
    obtain ⟨f, -, hf⟩ := AddSubmonoid.mem_closure_finset.1 hq
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    refine ⟨fun g => (f g.1 : ℚ) / n, fun g => div_nonneg (Nat.cast_nonneg _) hnq.le, ?_⟩
    have h1 := congrArg (consCastAddHom r) hf
    rw [map_sum, map_nsmul] at h1
    simp only [map_nsmul] at h1
    rw [Finset.sum_coe_sort S (fun g => ((f g : ℚ) / n) • consCastAddHom r g)]
    have h2 : (n : ℚ) • ∑ g ∈ S, ((f g : ℚ) / n) • consCastAddHom r g = (n : ℚ) • consCastAddHom r q := by
      rw [Finset.smul_sum, Nat.cast_smul_eq_nsmul ℚ n (consCastAddHom r q), ← h1]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hnq.ne', Nat.cast_smul_eq_nsmul]
    exact smul_right_injective _ hnq.ne' h2
  · rintro ⟨l, hl, hx⟩
    obtain ⟨D, hD, μ, hμ⟩ := exists_nat_mul_eq_of_nonneg l hl
    refine ⟨D, hD, ?_⟩
    have : D • q = ∑ g : S, μ g • g.1 := by
      apply ratCoords_injective r
      rw [map_nsmul, map_sum, ← hx, ← Nat.cast_smul_eq_nsmul ℚ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_nsmul, smul_smul, ← hμ, Nat.cast_smul_eq_nsmul]
    rw [this]
    exact AddSubmonoid.sum_mem _ fun g _ =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure g.2) _

theorem saturationIsPolytopeMonoid {kk : Type u} [Field kk] (g : RankOneBase kk) : SaturationIsPolytopeMonoid g := by
  intro B L r M hfg h1M hou hno
  classical
  have : IsAlgClosed g.Eb := g.ground.1
  obtain ⟨S, rfl, -⟩ := hfg.exists_minimal_closure_eq
  obtain ⟨U, hU⟩ := weyl_indexed_cone (fun s : S => consCastAddHom r s.1)
  have hsat : ∀ q : ℤ × (Fin r → ℤ),
      (∃ n : ℕ, 0 < n ∧ n • q ∈ AddSubmonoid.closure (S : Set (ℤ × (Fin r → ℤ)))) ↔
      ∀ u ∈ U, 0 ≤ u 0 * (q.1 : ℚ) + ∑ i : Fin r, u i.succ * (q.2 i : ℚ) := by
    intro q
    rw [exists_nsmul_mem_closure_iff_exists_nonneg_combination, hU]
    refine forall₂_congr fun u _ => ?_
    rw [Fin.sum_univ_succ]; rfl
  have hmem : ∀ q ∈ AddSubmonoid.closure (S : Set (ℤ × (Fin r → ℤ))), ∀ u ∈ U,
      0 ≤ u 0 * (q.1 : ℚ) + ∑ i : Fin r, u i.succ * (q.2 i : ℚ) := fun q hq =>
    (hsat q).1 ⟨1, one_pos, by rwa [one_smul]⟩
  have hu0 : ∀ u ∈ U, 0 ≤ u 0 := by
    intro u hu
    simpa using hmem _ h1M u hu
  have hzero : ∀ u ∈ U, u 0 = 0 → ∀ i : Fin r, u i.succ = 0 := by
    intro u hu h0 i
    have hlin : ∀ a : Fin r → ℤ, 0 ≤ ∑ j : Fin r, u j.succ * (a j : ℚ) := by
      intro a
      obtain ⟨n, hn⟩ := hou (0, a)
      have := hmem _ hn u hu
      simpa [h0] using this
    have h1 := hlin (Pi.single i 1)
    have h2 := hlin (Pi.single i (-1))
    simp only [Pi.single_apply] at h1 h2
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1 h2
    simp at h1 h2
    linarith
  have hϖ0 : L.ϖ ≠ 0 := L.ne
  set ε : ℚ := order g.vE L.ϖ with hε
  have hεpos : 0 < ε := by
    have h1 : ¬ (g.vE 1 ≤ g.vE L.ϖ) := by rw [map_one]; exact not_le.2 L.lt
    rw [valuation_le_iff_order_le one_ne_zero hϖ0, order_one] at h1
    exact not_le.1 h1
  set Up := U.filter (fun u => 0 < u 0) with hUp
  choose rt hrt0 hrt using fun β : ℚ => exists_order_eq (vk := g.vE) β
  let eU : Fin Up.card ≃ Up := Up.equivFin.symm
  let t' : Fin Up.card → Fin r → g.Ebˣ := fun s i =>
    Units.mk0 (rt (ε * ((eU s).1 i.succ / (eU s).1 0))) (hrt0 _)
  refine ⟨Up.card, t', ?_, fun w k a hw => ?_⟩
  · rw [Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ u ∈ U, u 0 = 0 := by
      intro u hu
      refine le_antisymm (not_lt.1 fun h => ?_) (hu0 u hu)
      have : u ∈ Up := Finset.mem_filter.2 ⟨hu, h⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
    obtain ⟨n, hn, hg⟩ := (hsat ((-1 : ℤ), (0 : Fin r → ℤ))).2 fun u hu => by
      rw [hall u hu]; simp
    exact hno n hn hg
  · rw [hsat (k, a)]
    have hw0 : (w : g.Eb) ≠ 0 := by
      intro h
      have : L.valuation w = g.vE (w : g.Eb) := rfl
      rw [this, h, map_zero] at hw
      exact zero_ne_one hw
    have hwo : order g.vE (w : g.Eb) = 0 := by
      have hw' : g.vE (w : g.Eb) = 1 := hw
      have a1 : g.vE (w : g.Eb) ≤ g.vE 1 := by rw [hw', map_one]
      have a2 : g.vE 1 ≤ g.vE (w : g.Eb) := by rw [hw', map_one]
      rw [valuation_le_iff_order_le hw0 one_ne_zero, order_one] at a1
      rw [valuation_le_iff_order_le one_ne_zero hw0, order_one] at a2
      exact le_antisymm a2 a1
    have hc : (((w * L.subfieldUniformizer ^ k : L.E) : L.E) : g.Eb) = (w : g.Eb) * L.ϖ ^ k := by
      push_cast; rfl
    have hc0 : (w : g.Eb) * L.ϖ ^ k ≠ 0 := mul_ne_zero hw0 (zpow_ne_zero _ hϖ0)
    have hco : order g.vE ((w : g.Eb) * L.ϖ ^ k) = k * ε := by
      rw [order_mul hw0 (zpow_ne_zero _ hϖ0), hwo, zero_add, order_zpow hϖ0]
    have hval : ∀ s : Fin Up.card,
        g.vE ((w : g.Eb) * L.ϖ ^ k * ((∏ i, t' s i ^ a i : g.Ebˣ) : g.Eb)) ≤ 1 ↔
        0 ≤ (eU s).1 0 * (k : ℚ) + ∑ i : Fin r, (eU s).1 i.succ * (a i : ℚ) := by
      intro s
      have hpos : 0 < (eU s).1 0 := (Finset.mem_filter.1 (eU s).2).2
      have hprod : ((∏ i, t' s i ^ a i : g.Ebˣ) : g.Eb) =
          ∏ i, rt (ε * ((eU s).1 i.succ / (eU s).1 0)) ^ a i := by
        simp only [t', Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hP0 : ((∏ i, t' s i ^ a i : g.Ebˣ) : g.Eb) ≠ 0 := Units.ne_zero _
      rw [valuation_le_one_iff_order_nonneg (mul_ne_zero hc0 hP0), order_mul hc0 hP0, hco, hprod,
        order_prod _ _ (fun i _ => zpow_ne_zero _ (hrt0 _))]
      simp only [order_zpow (hrt0 _), hrt]
      have e : (k : ℚ) * ε + ∑ i : Fin r, (a i : ℚ) * (ε * ((eU s).1 i.succ / (eU s).1 0)) =
          (ε / (eU s).1 0) *
            ((eU s).1 0 * (k : ℚ) + ∑ i : Fin r, (eU s).1 i.succ * (a i : ℚ)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · field_simp
        · exact Finset.sum_congr rfl fun i _ => by field_simp
      rw [e]
      exact mul_nonneg_iff_of_pos_left (div_pos hεpos hpos)
    have hmemiff : (w * L.subfieldUniformizer ^ k, a) ∈ polytopeMonoid L t' ↔
        ∀ s : Fin Up.card,
          g.vE ((w : g.Eb) * L.ϖ ^ k * ((∏ i, t' s i ^ a i : g.Ebˣ) : g.Eb)) ≤ 1 := by
      unfold polytopeMonoid Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid
      simp only [Set.mem_setOf_eq, hc]
    rw [hmemiff]
    constructor
    · intro hq u hu
      rcases (hu0 u hu).lt_or_eq with hpos | h0
      · have hmem' : u ∈ Up := Finset.mem_filter.2 ⟨hu, hpos⟩
        have := (hval (eU.symm ⟨u, hmem'⟩)).1 (hq _)
        simpa using this
      · rw [← h0, zero_mul, zero_add]
        exact Finset.sum_nonneg fun i _ => by rw [hzero u hu h0.symm i, zero_mul]
    · intro h s
      rw [hval]
      exact h (eU s).1 (Finset.mem_filter.1 (eU s).2).1

end Desingularization.SemistableReduction.LevelIdeals
