import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.ChartRingsInField.ChartRingInField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PartialDerivativeOption
open scoped NNReal BigOperators

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem aeval_lt_one_of_coeff_lt_one {ι : Type} (t : ι → Ω) (ht : ∀ i, w (t i) ≤ 1)
    (p : MvPolynomial ι k) (hp : ∀ d, w (algebraMap k Ω (p.coeff d)) < 1) : w (MvPolynomial.aeval t p) < 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine w.map_sum_lt one_ne_zero fun d _ => ?_
  rw [map_mul, map_prod]
  exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (hp d)
    (Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (ht i) _)

theorem aeval_mem_of_coeff_le_one (S : Subalgebra (groundValuationRing k w) Ω) {ι : Type} (t : ι → Ω) (ht : ∀ i, t i ∈ S) (p : MvPolynomial ι k)
    (hp : ∀ d, w (algebraMap k Ω (p.coeff d)) ≤ 1) : MvPolynomial.aeval t p ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (ht i) _)
  exact S.algebraMap_mem (⟨p.coeff d, hp d⟩ : groundValuationRing k w)

theorem valuation_natCast_add_one_le_one (n : ℕ) : w (algebraMap k Ω ((n : k) + 1)) ≤ 1 :=
  add_mem (natCast_mem (groundValuationRing k w) n) (one_mem (groundValuationRing k w))

theorem exists_separable_residue_polynomial_of_mem_ring {K : IntermediateField k Ω} (C : ValuationChart w K) {f : Ω} (hf : f ∈ C.R) :
    ∃ q : MvPolynomial (Option (Fin C.s)) k, (∀ n, w (algebraMap k Ω (q.coeff n)) ≤ 1) ∧
      (∃ n, w (algebraMap k Ω (q.coeff n)) = 1) ∧
      (∀ n, w (algebraMap k Ω ((MvPolynomial.pderiv none q).coeff n)) ≤ 1) ∧
      w (MvPolynomial.aeval (fun o => Option.elim o f C.W) q) < 1 ∧
      w (MvPolynomial.aeval (fun o => Option.elim o f C.W) (MvPolynomial.pderiv none q)) = 1 := by
  classical
  obtain ⟨G, h1, h2⟩ := C.res_sep f hf
  set G' : Polynomial (MvPolynomial (Fin C.s) k) := G.map (MvPolynomial.map (algebraMap (groundValuationRing k w) k)) with hG'
  have hGG : G'.map (MvPolynomial.aeval C.W : MvPolynomial (Fin C.s) k →ₐ[k] Ω).toRingHom =
      G.map (MvPolynomial.aeval C.W : MvPolynomial (Fin C.s) (groundValuationRing k w) →ₐ[groundValuationRing k w] Ω).toRingHom := by
    rw [hG', Polynomial.map_map]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp; rfl
    · intro i; simp
  set q := (MvPolynomial.optionEquivLeft k (Fin C.s)).symm G' with hq
  have hq1 : ∀ n, w (algebraMap k Ω (q.coeff n)) ≤ 1 := by
    intro n
    rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none, hq, AlgEquiv.apply_symm_apply, hG', Polynomial.coeff_map,
      MvPolynomial.coeff_map]
    exact (MvPolynomial.coeff n.some (G.coeff (n none))).2
  have hder : w (MvPolynomial.aeval (fun o => Option.elim o f C.W) (MvPolynomial.pderiv none q)) = 1 := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.aeval_optionElim_pderiv_none, hq, AlgEquiv.apply_symm_apply, hGG]; exact h2
  have ht : ∀ o : Option (Fin C.s), w (Option.elim o f C.W) ≤ 1 := by
    intro o; cases o
    · exact C.valuation_le_one hf
    · exact C.valuation_le_one (C.W_mem _)
  refine ⟨q, hq1, ?_, ?_, ?_, hder⟩
  · by_contra hne
    have hlt : ∀ n, w (algebraMap k Ω (q.coeff n)) < 1 := fun n => lt_of_le_of_ne (hq1 n) fun h => hne ⟨n, h⟩
    have hlt' : ∀ n, w (algebraMap k Ω ((MvPolynomial.pderiv none q).coeff n)) < 1 := by
      intro n
      rw [MvPolynomial.coeff_pderiv, map_mul, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (hlt _) (valuation_natCast_add_one_le_one _)
    exact absurd hder (ne_of_lt (aeval_lt_one_of_coeff_lt_one _ ht _ hlt'))
  · intro n
    rw [MvPolynomial.coeff_pderiv, map_mul, map_mul]
    exact mul_le_one' (hq1 _) (valuation_natCast_add_one_le_one _)
  · rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.aeval_optionElim_eq_eval_optionEquivLeft, hq, AlgEquiv.apply_symm_apply, hGG]; exact h1
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {Ω : Type u} [Field Ω] [Algebra g.Eb Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField g.Eb Ω} (C : ValuationChart w K)

noncomputable def boundaryCoordUnit (i : Fin C.r) : Kˣ :=
  Units.mk0 ⟨C.x i, C.mem_field_of_mem_ring (C.x_mem i).1⟩ fun h => C.boundaryCoord_ne_zero i (congrArg Subtype.val h)

def freeParameter (j : Fin C.c) : K := ⟨C.y j, C.mem_field_of_mem_ring (C.y_mem j).1⟩

def residueLift (l : Fin C.s) : K := ⟨C.W l, C.mem_field_of_mem_ring (C.W_mem l)⟩

noncomputable def simplexVertex (s : Fin (C.r + 1)) (i : Fin C.r) : g.Ebˣ := if s = i.succ then Units.mk0 C.π C.pi_ne else 1

theorem prod_simplexVertex_zero_zpow (a : Fin C.r → ℤ) : ((∏ i, simplexVertex C 0 i ^ a i : g.Ebˣ) : g.Eb) = 1 := by
  have h : ∀ i, simplexVertex C 0 i = 1 := fun i => by simp [simplexVertex, (Fin.succ_ne_zero i).symm]
  simp [h]

theorem prod_simplexVertex_succ_zpow (a : Fin C.r → ℤ) (j : Fin C.r) : ((∏ i, simplexVertex C j.succ i ^ a i : g.Ebˣ) : g.Eb) = C.π ^ a j := by
  rw [Finset.prod_eq_single j]
  · simp [simplexVertex]
  · intro i _ hij
    simp [simplexVertex, Fin.succ_inj, Ne.symm hij]
  · simp

theorem mem_polytopeMonoid_simplexVertex_iff (q : g.Eb × (Fin C.r → ℤ)) :
    q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C) ↔ g.vE q.1 ≤ 1 ∧ ∀ j, g.vE (q.1 * C.π ^ q.2 j) ≤ 1 := by
  change (∀ s, g.vE (q.1 * ((∏ i, simplexVertex C s i ^ q.2 i : g.Ebˣ) : g.Eb)) ≤ 1) ↔ _
  rw [Fin.forall_fin_succ]
  simp only [prod_simplexVertex_zero_zpow, prod_simplexVertex_succ_zpow, mul_one]

theorem coe_monomialTerm (q : g.Eb × (Fin C.r → ℤ)) :
    ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) q : K) : Ω) = algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  rw [Units.coe_prod]
  push_cast [Units.val_zpow_eq_zpow_val]
  rfl

theorem coe_monomialTerm_const (c : g.Eb) : ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) (c, 0) : K) : Ω) = algebraMap g.Eb Ω c := by
  rw [coe_monomialTerm]; simp

theorem coe_monomialTerm_eq_complementCoord : ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) (C.π, fun _ => -1) : K) : Ω) = C.x0 := by
  have h0 : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.boundaryCoord_ne_zero i
  rw [coe_monomialTerm]
  simp only [zpow_neg_one]
  rw [Finset.prod_inv_distrib, ← C.prod_eq, mul_inv_cancel_right₀ h0]

theorem coe_monomialTerm_single (i : Fin C.r) : ((Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) ((1 : g.Eb), (Pi.single i 1 : Fin C.r → ℤ)) : K) : Ω) = C.x i := by
  rw [coe_monomialTerm, map_one, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

section
variable (hw : w.comap (algebraMap g.Eb Ω) = g.vE)
include hw

theorem valuation_pi_lt_one : g.vE C.π < 1 := by rw [valuation_eq_valuation_algebraMap hw]; exact C.pi_lt

omit hw in
theorem valuation_pi_pos : 0 < g.vE C.π := pos_iff_ne_zero.2 (by simpa using C.pi_ne)

theorem algebraMap_mem_ring_of_valuation_le_one {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb Ω c ∈ C.R :=
  C.R.algebraMap_mem (⟨c, by
    change w (algebraMap g.Eb Ω c) ≤ 1
    rw [← valuation_eq_valuation_algebraMap hw]; exact hc⟩ : groundValuationRing g.Eb w)

theorem monomial_mem_ring_of_mem_polytopeMonoid {q : g.Eb × (Fin C.r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C)) :
    algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i ∈ C.R := by
  obtain ⟨h0, h1⟩ := (mem_polytopeMonoid_simplexVertex_iff C q).1 hq
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, g.vE q.1 ≤ g.vE C.π ^ n ∧ ∀ i, (- q.2 i).toNat ≤ n := by
    refine ⟨Finset.univ.sup fun i => (- q.2 i).toNat, ?_, fun i =>
      Finset.le_sup (f := fun i => (- q.2 i).toNat) (Finset.mem_univ i)⟩
    refine Finset.sup_induction (p := fun m : ℕ => g.vE q.1 ≤ g.vE C.π ^ m) (by simpa using h0) ?_ ?_
    · intro a ha b hb
      rcases le_total a b with h | h
      · rwa [sup_eq_right.2 h]
      · rwa [sup_eq_left.2 h]
    · intro i _
      rcases le_or_gt 0 (q.2 i) with h | h
      · have h3 : (- q.2 i).toNat = 0 := by omega
        rw [h3, pow_zero]; exact h0
      · have h2 := h1 i
        rw [map_mul, map_zpow₀] at h2
        have h3 : q.2 i = - ((- q.2 i).toNat : ℤ) := by omega
        have hb : 0 < g.vE C.π ^ (- q.2 i).toNat := pow_pos (valuation_pi_pos C) _
        rw [h3, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one₀ (by simpa using hb)] at h2
        simpa using h2
  have e1 : ∀ i, C.x i ^ (q.2 i + n).toNat = C.x i ^ n * C.x i ^ q.2 i := by
    intro i
    have hge := hn2 i
    have h3 : ((q.2 i + n).toNat : ℤ) = n + q.2 i := by omega
    rw [← zpow_natCast (C.x i) (q.2 i + n).toNat, h3, zpow_add₀ (C.boundaryCoord_ne_zero i), zpow_natCast]
  have e2 : algebraMap g.Eb Ω q.1 = algebraMap g.Eb Ω (q.1 / C.π ^ n) * (C.x0 * ∏ i, C.x i) ^ n := by
    rw [C.prod_eq, ← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero n C.pi_ne)]
  have e3 : algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i =
      algebraMap g.Eb Ω (q.1 / C.π ^ n) * C.x0 ^ n * ∏ i, C.x i ^ (q.2 i + n).toNat := by
    simp only [e1]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, e2, mul_pow]
    ring
  rw [e3]
  refine mul_mem (mul_mem (algebraMap_mem_ring_of_valuation_le_one C hw ?_) (pow_mem C.x0_mem.1 n)) (prod_mem fun i _ => pow_mem (C.x_mem i).1 _)
  rw [map_div₀, map_pow]
  exact div_le_one_of_le₀ hn1 zero_le

theorem valuation_monomial_lt_one_of_inv_notMem {q : g.Eb × (Fin C.r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C)) (h0 : q.1 ≠ 0)
    (hn : (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C)) : w (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i) < 1 := by
  refine lt_of_le_of_ne (C.valuation_le_one (monomial_mem_ring_of_mem_polytopeMonoid C hw hq)) fun h => hn ?_
  rw [map_mul, map_prod] at h
  simp only [map_zpow₀] at h
  have ha : q.2 = 0 := by
    refine C.valIndep.2 q.2 q.1⁻¹ (inv_ne_zero h0) ?_
    change _ = w (algebraMap g.Eb Ω q.1⁻¹)
    rw [map_inv₀, map_inv₀]
    exact eq_inv_of_mul_eq_one_right h
  have hc : g.vE q.1 = 1 := by
    rw [ha] at h
    rw [valuation_eq_valuation_algebraMap hw]
    simpa using h
  rw [mem_polytopeMonoid_simplexVertex_iff]
  refine ⟨by simp [hc], fun j => by simp [ha, hc]⟩

theorem eq_zero_of_mem_polytopeMonoid_of_inv_mem (q : g.Eb × (Fin C.r → ℤ)) (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C)) (h0 : q.1 ≠ 0)
    (hq' : (q.1⁻¹, -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C)) : q.2 = 0 := by
  by_contra hne
  have h1 := monomial_mem_ring_of_mem_polytopeMonoid C hw hq
  have h2 := monomial_mem_ring_of_mem_polytopeMonoid C hw hq'
  have hx : ∏ i, C.x i ^ q.2 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.boundaryCoord_ne_zero i)
  have hc0 : algebraMap g.Eb Ω q.1 ≠ 0 := by simpa using h0
  have hinv : algebraMap g.Eb Ω (q.1⁻¹, -q.2).1 * ∏ i, C.x i ^ (q.1⁻¹, -q.2).2 i =
      (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i)⁻¹ := by
    simp only [Pi.neg_apply, zpow_neg, map_inv₀]
    rw [Finset.prod_inv_distrib, mul_inv]
  rw [hinv] at h2
  have hp : w (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i) * w (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero hc0 hx), map_one]
  have h : w (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i) = 1 := by
    refine le_antisymm (C.valuation_le_one h1) ?_
    calc (1 : ℝ≥0) = _ := hp.symm
      _ ≤ w (algebraMap g.Eb Ω q.1 * ∏ i, C.x i ^ q.2 i) * 1 := mul_le_mul_of_nonneg_left (C.valuation_le_one h2) zero_le
      _ = _ := mul_one _
  rw [map_mul, map_prod] at h
  simp only [map_zpow₀] at h
  refine hne (C.valIndep.2 q.2 q.1⁻¹ (inv_ne_zero h0) ?_)
  change _ = w (algebraMap g.Eb Ω q.1⁻¹)
  rw [map_inv₀, map_inv₀]
  exact eq_inv_of_mul_eq_one_right h

theorem nonunitsIn_chartRingInField_eq_span : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (chartRingInField g w hw C) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (chartRingInField g w hw C)
    ({f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C), q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C) ∧
      f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) q} ∪ Set.range (freeParameter C)) := by
  set T : Set K := {f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C), q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE (simplexVertex C) ∧
      f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) q} ∪ Set.range (freeParameter C) with hT
  have hπ1 := valuation_pi_lt_one C hw
  have hπ0 := valuation_pi_pos C
  have key : ∀ (z : Ω) (hz : z ∈ C.R) (f' : K), f' ∈ Submodule.span (chartRingInField g w hw C) T →
      (⟨z, C.mem_field_of_mem_ring hz⟩ : K) * f' ∈ Submodule.span (chartRingInField g w hw C) T := by
    intro z hz f' hf'
    have := Submodule.smul_mem (Submodule.span (chartRingInField g w hw C) T) (⟨⟨z, C.mem_field_of_mem_ring hz⟩, hz⟩ : chartRingInField g w hw C) hf'
    simpa [Subalgebra.smul_def] using this
  ext f
  rw [mem_nonunitsIn_chartRingInField_iff]
  constructor
  · rintro ⟨hf, hl⟩
    obtain ⟨ϖ, a₀, a', a, b, hϖ, ha₀, ha', ha, hb, he⟩ := C.max_eq (f : Ω) hf hl
    have hf' : f = (⟨a₀, C.mem_field_of_mem_ring ha₀⟩ : K) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) (ϖ, 0) +
        (⟨a', C.mem_field_of_mem_ring ha'⟩ : K) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) (C.π, fun _ => -1) +
        ∑ i, (⟨a i, C.mem_field_of_mem_ring (ha i)⟩ : K) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) ((1 : g.Eb), (Pi.single i 1 : Fin C.r → ℤ)) +
        ∑ j, (⟨b j, C.mem_field_of_mem_ring (hb j)⟩ : K) * freeParameter C j := by
      apply Subtype.ext
      push_cast [coe_monomialTerm_const, coe_monomialTerm_eq_complementCoord, coe_monomialTerm_single]
      rw [he, mul_comm a₀]
      rfl
    change f ∈ Submodule.span (chartRingInField g w hw C) T
    rw [hf']
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.sum_mem _ fun i _ => ?_))
      (Submodule.sum_mem _ fun j _ => ?_)
    · refine key _ ha₀ _ ?_
      by_cases h0 : ϖ = 0
      · have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (boundaryCoordUnit C) (ϖ, 0) = 0 := by
          apply Subtype.ext
          rw [coe_monomialTerm_const, h0, map_zero]; rfl
        rw [this]; exact zero_mem _
      · have hv : g.vE ϖ < 1 := by rw [valuation_eq_valuation_algebraMap hw]; exact hϖ
        refine Submodule.subset_span (Or.inl ⟨(ϖ, 0), ?_, h0, ?_, rfl⟩)
        · rw [mem_polytopeMonoid_simplexVertex_iff]; exact ⟨hv.le, fun j => by simpa using hv.le⟩
        · rw [mem_polytopeMonoid_simplexVertex_iff]
          rintro ⟨h1, -⟩
          rw [map_inv₀] at h1
          exact absurd h1 (not_le.2 ((one_lt_inv₀ (pos_iff_ne_zero.2 (by simpa using h0))).2 hv))
    · refine key _ ha' _ (Submodule.subset_span (Or.inl ⟨(C.π, fun _ => -1), ?_, C.pi_ne, ?_, rfl⟩))
      · rw [mem_polytopeMonoid_simplexVertex_iff]
        refine ⟨hπ1.le, fun j => ?_⟩
        rw [zpow_neg_one, mul_inv_cancel₀ C.pi_ne, map_one]
      · rw [mem_polytopeMonoid_simplexVertex_iff]
        rintro ⟨h1, -⟩
        rw [map_inv₀] at h1
        exact absurd h1 (not_le.2 ((one_lt_inv₀ hπ0).2 hπ1))
    · refine key _ (ha i) _ (Submodule.subset_span (Or.inl ⟨((1 : g.Eb), (Pi.single i 1 : Fin C.r → ℤ)), ?_, one_ne_zero, ?_, rfl⟩))
      · rw [mem_polytopeMonoid_simplexVertex_iff]
        refine ⟨by simp, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simpa using hπ1.le
        · simp [Pi.single_eq_of_ne hj]
      · rw [mem_polytopeMonoid_simplexVertex_iff]
        rintro ⟨-, h1⟩
        have h2 := h1 i
        simp only [inv_one, one_mul, Pi.neg_apply, Pi.single_eq_same, zpow_neg_one, map_inv₀] at h2
        exact absurd h2 (not_le.2 ((one_lt_inv₀ hπ0).2 hπ1))
    · exact key _ (hb j) _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  · intro hf
    change f ∈ Submodule.span (chartRingInField g w hw C) T at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨q, hq, h0, hn, rfl⟩ | ⟨j, rfl⟩
      · rw [coe_monomialTerm]
        exact ⟨monomial_mem_ring_of_mem_polytopeMonoid C hw hq, valuation_monomial_lt_one_of_inv_notMem C hw hq h0 hn⟩
      · exact C.y_mem j
    | zero => exact ⟨zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      push_cast
      exact ⟨add_mem hx.1 hy.1, Valuation.map_add_lt _ hx.2 hy.2⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      push_cast
      refine ⟨mul_mem a.2 hx.1, ?_⟩
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (C.valuation_le_one a.2) (by positivity) hx.2

omit hw in
theorem coe_aeval_optionElim_residueLift (f : K) (q : MvPolynomial (Option (Fin C.s)) g.Eb) :
    ((MvPolynomial.aeval (fun o => Option.elim o f (residueLift C)) q : K) : Ω) =
      MvPolynomial.aeval (fun o => Option.elim o (f : Ω) C.W) q := by
  change K.val _ = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 2; funext o; cases o <;> rfl

omit hw in
theorem coe_aeval_residueLift (q : MvPolynomial (Fin C.s) g.Eb) :
    ((MvPolynomial.aeval (residueLift C) q : K) : Ω) = MvPolynomial.aeval C.W q := by
  change K.val _ = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem exists_separable_residue_polynomial_of_mem_chartRingInField (f : K) (hf : f ∈ chartRingInField g w hw C) : ∃ q : MvPolynomial (Option (Fin C.s)) g.Eb, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive g.vE q ∧
    MvPolynomial.aeval (fun o => Option.elim o f (residueLift C)) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (chartRingInField g w hw C) ∧
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (chartRingInField g w hw C) (MvPolynomial.aeval (fun o => Option.elim o f (residueLift C)) (MvPolynomial.pderiv none q)) := by
  obtain ⟨q, h1, ⟨n, h2⟩, h3, h4, h5⟩ := exists_separable_residue_polynomial_of_mem_ring C ((mem_chartRingInField_iff hw C f).1 hf)
  have ht : ∀ o : Option (Fin C.s), Option.elim o (f : Ω) C.W ∈ C.R := by
    intro o; cases o
    · exact hf
    · exact C.W_mem _
  refine ⟨q, ⟨fun m => by rw [valuation_eq_valuation_algebraMap hw]; exact h1 m, n, by rw [valuation_eq_valuation_algebraMap hw]; exact h2⟩, ?_, ?_⟩
  · rw [mem_nonunitsIn_chartRingInField_iff, coe_aeval_optionElim_residueLift]
    exact ⟨aeval_mem_of_coeff_le_one C.R _ ht q h1, h4⟩
  · rw [isUnitIn_chartRingInField_iff, coe_aeval_optionElim_residueLift]
    exact ⟨aeval_mem_of_coeff_le_one C.R _ ht _ h3, h5⟩

theorem isResidueTranscendenceBasis_residueLift : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis (chartRingInField g w hw C) (residueLift C) := by
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · rw [isUnitIn_chartRingInField_iff, coe_aeval_residueLift]
    refine ⟨aeval_mem_of_coeff_le_one C.R _ C.W_mem p fun d => by rw [← valuation_eq_valuation_algebraMap hw]; exact hp.1 d, ?_⟩
    obtain ⟨d, hd⟩ := hp.2
    exact C.resIndep p (fun d => by rw [hw]; exact hp.1 d) ⟨d, by rw [hw]; exact hd⟩
  · obtain ⟨q, h1, h2, -⟩ := exists_separable_residue_polynomial_of_mem_chartRingInField C hw f hf
    exact ⟨q, h1, h2⟩

omit hw in
theorem radical_span {K' : Type u} [Field K'] [Algebra g.Eb K'] (R : Subalgebra g.vE.integer K') (S : Set K') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R S := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  rw [Submodule.span_eq]

noncomputable def logCoord : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates (chartRingInField g w hw C) (groundConstantIdealOnBase g K (chartRingInField g w hw C)) where
  r := C.r
  c := C.c
  d := C.s
  m := C.r + 1
  e := boundaryCoordUnit C
  t := simplexVertex C
  y := freeParameter C
  W := residueLift C
  hor := fun h => absurd h (Nat.succ_ne_zero _)
  sharp := fun q hq h0 hq' => eq_zero_of_mem_polytopeMonoid_of_inv_mem C hw q hq h0 hq'
  maxl := nonunitsIn_chartRingInField_eq_span C hw
  res := isResidueTranscendenceBasis_residueLift C hw
  sep := fun f hf => by
    obtain ⟨q, h1, h2, h3⟩ := exists_separable_residue_polynomial_of_mem_chartRingInField C hw f hf
    exact ⟨q, h1.1, h2, h3⟩
  dim := C.dim_eq.symm
  bdry := ⟨g.π, g.π_ne, g.π_lt, radical_span _ _⟩

end

end Desingularization.SemistableReduction.LevelIdeals.LogCoordinates
