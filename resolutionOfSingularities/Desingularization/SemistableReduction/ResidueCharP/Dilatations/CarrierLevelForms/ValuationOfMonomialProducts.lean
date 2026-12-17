import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturatedLatticeEmbedding
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitFace
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TwistedNorm
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

noncomputable def valuationProdPow (g : RankOneBase kk) {r : ℕ} (u : Fin r → g.Ebˣ) (a : Fin r → ℤ) : ℝ≥0 := g.vE (((∏ i, u i ^ a i : g.Ebˣ) : g.Eb))

theorem valuationProdPow_add {r : ℕ} (u : Fin r → g.Ebˣ) (a b : Fin r → ℤ) : valuationProdPow g u (a + b) = valuationProdPow g u a * valuationProdPow g u b := by
  simp only [valuationProdPow, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, map_mul]

theorem valuationProdPow_nsmul {r : ℕ} (u : Fin r → g.Ebˣ) (n : ℕ) (a : Fin r → ℤ) : valuationProdPow g u (n • a) = valuationProdPow g u a ^ n := by
  induction n with
  | zero => simp [valuationProdPow]
  | succ n ih => rw [succ_nsmul, valuationProdPow_add, ih, pow_succ]

theorem valuationProdPow_ne_zero {r : ℕ} (u : Fin r → g.Ebˣ) (a : Fin r → ℤ) : valuationProdPow g u a ≠ 0 := (map_ne_zero _).2 (Units.ne_zero _)

theorem valuation_mul_prod_pow_eq {B : Subfield g.Eb} {L : DiscreteSubfieldOver g B} {r : ℕ} (u : Fin r → g.Ebˣ) (q : L.E × (Fin r → ℤ)) :
    g.vE ((q.1 : g.Eb) * ((∏ i, u i ^ q.2 i : g.Ebˣ) : g.Eb)) = g.vE (q.1 : g.Eb) * valuationProdPow g u q.2 := map_mul _ _ _

theorem valuationProdPow_pow_eq_valuation_pow {r N : ℕ} {P : Fin r → ℤ} (u : Fin r → g.Ebˣ) (π0 : g.Eb) (hπ0 : g.vE π0 ≠ 0)
    (hu : ∀ i, g.vE ((u i : g.Ebˣ) : g.Eb) ^ N = g.vE π0 ^ P i) (a : Fin r → ℤ) :
    valuationProdPow g u a ^ N = g.vE π0 ^ (∑ i, P i * a i) := by
  have e1 : ((∏ i, u i ^ a i : g.Ebˣ) : g.Eb) = ∏ i, ((u i : g.Ebˣ) : g.Eb) ^ a i := by
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]
  rw [valuationProdPow, e1, map_prod, ← Finset.prod_pow, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.zpow_sum_of_ne_zero _ hπ0]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu i, ← zpow_mul]

theorem exists_valuation_subfield_eq_uniformizer_zpow {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) (c : L.E) (hc : c ≠ 0) : ∃ n : ℤ, g.vE (c : g.Eb) = g.vE L.ϖ ^ n := by
  have key : ∀ d : L.E, d ≠ 0 → g.vE (d : g.Eb) ≤ 1 → ∃ n : ℕ, g.vE (d : g.Eb) = g.vE L.ϖ ^ n := by
    intro d hd0 hd1
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_valuation_eq_uniformizer_pow (vk := L.valuation) d trivial hd0 hd1
    exact ⟨n, hn⟩
  rcases le_or_gt (g.vE (c : g.Eb)) 1 with h | h
  · obtain ⟨n, hn⟩ := key c hc h
    exact ⟨n, by rw [hn, zpow_natCast]⟩
  · obtain ⟨n, hn⟩ := key c⁻¹ (inv_ne_zero hc) (by rw [Subfield.coe_inv, map_inv₀]; exact inv_le_one_of_one_le₀ h.le)
    refine ⟨-(n : ℤ), ?_⟩
    rw [Subfield.coe_inv, map_inv₀] at hn
    rw [zpow_neg, zpow_natCast, ← hn, inv_inv]
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem addSubmonoid_fg_of_face_exponents {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) (τ : Fin r → g.Ebˣ) (M : AddSubmonoid (Fin r → ℤ))
    (hM : ∀ a, a ∈ M ↔ ∃ c : L.E, c ≠ 0 ∧ (∀ s, g.vE (c : g.Eb) * valuationProdPow g (t s) a ≤ 1) ∧ g.vE (c : g.Eb) * valuationProdPow g τ a = 1) : M.FG := by
  classical
  set π0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ g.vE with hπ0def
  have hπ0 : g.vE π0 ≠ 0 := (Valuation.ne_zero_iff _).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := g.vE))
  have hπ1 : g.vE π0 < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := g.vE)
  have hπpos : 0 < g.vE π0 := pos_iff_ne_zero.2 hπ0
  obtain ⟨N, hN, p, hp⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_common_pow_valuation_eq_uniformizer_zpow (vk := g.vE)
    (fun x : (Fin m × Fin r) ⊕ (Fin r ⊕ Unit) => Sum.elim (fun si => t si.1 si.2) (Sum.elim τ (fun _ => Units.mk0 L.ϖ L.ne)) x)
  set w := p (Sum.inr (Sum.inr ()))
  have hw : g.vE L.ϖ ^ N = g.vE π0 ^ w := hp (Sum.inr (Sum.inr ()))
  have hVt : ∀ s a, valuationProdPow g (t s) a ^ N = g.vE π0 ^ (∑ i, p (Sum.inl (s, i)) * a i) := fun s a =>
    valuationProdPow_pow_eq_valuation_pow (t s) π0 hπ0 (fun i => hp (Sum.inl (s, i))) a
  have hVτ : ∀ a, valuationProdPow g τ a ^ N = g.vE π0 ^ (∑ i, p (Sum.inr (Sum.inl i)) * a i) := fun a =>
    valuationProdPow_pow_eq_valuation_pow τ π0 hπ0 (fun i => hp (Sum.inr (Sum.inl i))) a
  have hpowc : ∀ (c : L.E) (n : ℤ), g.vE (c : g.Eb) = g.vE L.ϖ ^ n → ∀ (V : ℝ≥0) (e : ℤ), V ^ N = g.vE π0 ^ e →
      (g.vE (c : g.Eb) * V) ^ N = g.vE π0 ^ (w * n + e) := by
    intro c n hc V e hV
    rw [mul_pow, hV, hc, ← zpow_natCast, ← zpow_mul, mul_comm (n : ℤ), zpow_mul, zpow_natCast, hw, ← zpow_mul, ← zpow_add₀ hπ0]
  have hle : ∀ (X : ℝ≥0) (e : ℤ), X ^ N = g.vE π0 ^ e → (X ≤ 1 ↔ 0 ≤ e) := by
    intro X e hX
    rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', hX, ← zpow_zero (g.vE π0), zpow_le_zpow_iff_right_of_lt_one₀ hπpos hπ1]
  have heq : ∀ (X : ℝ≥0) (e : ℤ), X ^ N = g.vE π0 ^ e → (X = 1 ↔ e = 0) := by
    intro X e hX
    rw [← pow_eq_one_iff_of_nonneg zero_le hN.ne', hX, ← zpow_zero (g.vE π0), zpow_right_inj₀ hπpos hπ1.ne]
  let av : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) :=
    { toFun := fun v i => v i.castSucc, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let rowS : Fin m → Fin (r + 1) → ℤ := fun s => Fin.lastCases w fun i => p (Sum.inl (s, i))
  let rowP : Fin (r + 1) → ℤ := Fin.lastCases w fun i => p (Sum.inr (Sum.inl i))
  have hlinS : ∀ s (v : Fin (r + 1) → ℤ), ∑ i, rowS s i * v i = w * v (Fin.last r) + ∑ i, p (Sum.inl (s, i)) * av v i := by
    intro s v
    rw [Fin.sum_univ_castSucc, add_comm]
    simp [rowS, av]
  have hlinP : ∀ v : Fin (r + 1) → ℤ, ∑ i, rowP i * v i = w * v (Fin.last r) + ∑ i, p (Sum.inr (Sum.inl i)) * av v i := by
    intro v
    rw [Fin.sum_univ_castSucc, add_comm]
    simp [rowP, av]
  let W : Fin (m + 2) → Fin (r + 1) → ℤ := fun j =>
    if h : (j : ℕ) < m then rowS ⟨j, h⟩ else if (j : ℕ) = m then rowP else -rowP
  have hW : ∀ v : Fin (r + 1) → ℤ, (∀ j, 0 ≤ ∑ i, W j i * v i) ↔
      (∀ s, 0 ≤ ∑ i, rowS s i * v i) ∧ ∑ i, rowP i * v i = 0 := by
    intro v
    constructor
    · intro h
      refine ⟨fun s => ?_, le_antisymm ?_ ?_⟩
      · have := h ⟨s, by omega⟩
        simpa [W, s.2] using this
      · have := h ⟨m + 1, by omega⟩
        simp only [W, show ¬ (m + 1 < m) by omega, show m + 1 ≠ m by omega, dif_neg, if_false, not_false_eq_true] at this
        simpa [Finset.sum_neg_distrib] using this
      · have := h ⟨m, by omega⟩
        simpa [W] using this
    · rintro ⟨hS, hP⟩ j
      by_cases h1 : (j : ℕ) < m
      · simpa [W, h1] using hS ⟨j, h1⟩
      · by_cases h2 : (j : ℕ) = m
        · simp [W, h1, h2, hP]
        · simp [W, h1, h2, Finset.sum_neg_distrib, hP]
  obtain ⟨G, hGc, hGa⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.gordan_cone_lattice_points_fg W
  have hcone : ∀ v : Fin (r + 1) → ℤ, (∀ j, 0 ≤ ∑ i, W j i * v i) → av v ∈ M := by
    intro v hv
    obtain ⟨hS, hP⟩ := (hW v).1 hv
    have hc0 : L.subfieldUniformizer ^ v (Fin.last r) ≠ 0 := zpow_ne_zero _ (fun h => L.ne (congrArg Subtype.val h))
    have hcv : g.vE ((L.subfieldUniformizer ^ v (Fin.last r) : L.E) : g.Eb) = g.vE L.ϖ ^ v (Fin.last r) := by
      rw [show ((L.subfieldUniformizer ^ v (Fin.last r) : L.E) : g.Eb) = L.ϖ ^ v (Fin.last r) from map_zpow₀ L.E.subtype L.subfieldUniformizer _, map_zpow₀]
    refine (hM _).2 ⟨_, hc0, fun s => ?_, ?_⟩
    · refine (hle _ _ (hpowc _ _ hcv _ _ (hVt s (av v)))).2 ?_
      rw [← hlinS]; exact hS s
    · refine (heq _ _ (hpowc _ _ hcv _ _ (hVτ (av v)))).2 ?_
      rw [← hlinP]; exact hP
  have hMeq : AddSubmonoid.closure ((G.image av : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) = M := by
    apply le_antisymm
    · rw [AddSubmonoid.closure_le]
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact hcone v (hGc v hv)
    · intro a ha
      obtain ⟨c, hc0, hs, hτ⟩ := (hM a).1 ha
      obtain ⟨n, hn⟩ := exists_valuation_subfield_eq_uniformizer_zpow L c hc0
      let v : Fin (r + 1) → ℤ := Fin.snoc a n
      have hva : av v = a := by funext i; simp [av, v]
      have hvn : v (Fin.last r) = n := by simp [v]
      have hv : ∀ j, 0 ≤ ∑ i, W j i * v i := by
        refine (hW v).2 ⟨fun s => ?_, ?_⟩
        · rw [hlinS, hva, hvn]
          exact (hle _ _ (hpowc _ _ hn _ _ (hVt s a))).1 (hs s)
        · rw [hlinP, hva, hvn]
          exact (heq _ _ (hpowc _ _ hn _ _ (hVτ a))).1 hτ
      obtain ⟨k, hk⟩ := hGa v hv
      rw [← hva, ← hk, map_sum]
      refine AddSubmonoid.sum_mem _ fun x hx => ?_
      rw [map_nsmul]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_image_of_mem _ hx)) _
  exact (AddSubmonoid.fg_iff M).2 ⟨_, hMeq, (G.image av).finite_toSet⟩
end

end Desingularization.SemistableReduction.LevelIdeals
