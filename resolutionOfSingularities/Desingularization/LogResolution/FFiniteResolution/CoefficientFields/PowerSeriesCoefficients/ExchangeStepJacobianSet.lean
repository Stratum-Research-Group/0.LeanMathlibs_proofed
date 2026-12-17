import Mathlib
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InvariantTransfer
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PurelyInseparablePolynomial

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [CommRing L] [CharP L p] {Ω : Type*} [Field Ω] [CharP Ω p]

theorem exists_pow_sub_C_mem_span_X_pow_sub_C (φ : L →+* Ω) (x : Ω) (c0 : L) (hc0 : φ c0 = x ^ p) (f : L[X]) :
    ∃ c : L, φ c = (f.eval₂ φ x) ^ p ∧ f ^ p - C c ∈ Ideal.span {(X ^ p - C c0 : L[X])} := by
  set g := f.map (frobenius L p) with hg
  refine ⟨g.eval c0, ?_, ?_⟩
  · rw [hg, eval_map, hom_eval₂, hc0]
    have e1 : (f.eval₂ φ x) ^ p = frobenius Ω p (f.eval₂ φ x) := rfl
    rw [e1, hom_eval₂]
    have e2 : φ.comp (frobenius L p) = (frobenius Ω p).comp φ := by
      ext a; simp [frobenius_def, map_pow]
    rw [e2]; rfl
  · rw [← map_frobenius_expand p f, map_expand, ← hg]
    refine Ideal.mem_span_singleton.2 ?_
    have h := sub_dvd_eval_sub (X ^ p : L[X]) (C c0) (g.map C)
    rwa [eval_map, eval_map, eval₂_at_apply, ← coe_expand] at h

theorem derivative_mem_span_X_pow_sub_C (c0 : L) {f : L[X]} (hf : f ∈ Ideal.span {(X ^ p - C c0 : L[X])}) :
    derivative f ∈ Ideal.span {(X ^ p - C c0 : L[X])} := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  have hd : derivative (X ^ p - C c0 : L[X]) = 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, CharP.cast_eq_zero, C_0, zero_mul]
  rw [derivative_mul, hd, mul_zero, add_zero]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem isUnit_natCast_add_one {m : ℕ} (hm : m + 1 < p) : IsUnit ((m : L) + 1) := by
  have h1 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; exact absurd (Nat.le_of_dvd (Nat.succ_pos m) hd) (by omega)
  have h2 : IsUnit ((m + 1 : ℕ) : ZMod p) := isUnit_iff_ne_zero.2 h1
  have h3 := h2.map (ZMod.castHom (dvd_refl p) L)
  simpa using h3

theorem exists_sub_C_mem_span_of_derivative_mem (c0 : L) {G : L[X]} (hG : derivative G ∈ Ideal.span {(X ^ p - C c0 : L[X])}) :
    ∃ l : L, G - C l ∈ Ideal.span {(X ^ p - C c0 : L[X])} := by
  haveI : Nontrivial L := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  set q : L[X] := X ^ p - C c0 with hq
  have hmon : q.Monic := monic_X_pow_sub_C c0 hp.out.ne_zero
  have hqd : q.natDegree = p := natDegree_X_pow_sub_C _
  have hd : derivative q = 0 := by
    rw [hq, derivative_sub, derivative_X_pow, derivative_C, sub_zero, CharP.cast_eq_zero, C_0, zero_mul]
  set r := G %ₘ q with hr
  have hsplit : G = r + q * (G /ₘ q) := (modByMonic_add_div G q).symm
  have hrdeg : r.natDegree < p := by
    have h1 := natDegree_modByMonic_lt G hmon (fun h => by rw [h, natDegree_one] at hqd; exact hp.out.ne_zero hqd.symm)
    rwa [hqd] at h1
  have hr' : derivative r ∈ Ideal.span {q} := by
    have e0 : derivative G = derivative r + q * derivative (G /ₘ q) := by
      conv_lhs => rw [hsplit]
      rw [derivative_add, derivative_mul, hd]; ring
    have e : derivative r = derivative G - q * derivative (G /ₘ q) := by rw [e0]; ring
    rw [e]; exact Ideal.sub_mem _ hG (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hr0 : derivative r = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hr'
    by_contra hne
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_mul] at ht; exact hne ht.symm
    have h1 : (derivative r).natDegree < p := lt_of_le_of_lt (natDegree_derivative_le r) (by omega)
    rw [← ht, mul_comm, hmon.natDegree_mul' ht0, hqd] at h1
    omega
  have hrc : r = C (r.coeff 0) := by
    ext n
    rcases n with _ | m
    · simp
    · rw [coeff_C, if_neg (Nat.succ_ne_zero m)]
      by_cases hm : m + 1 < p
      · have h1 := congrArg (fun f => f.coeff m) hr0
        simp only [coeff_derivative, coeff_zero] at h1
        obtain ⟨u, hu⟩ := isUnit_natCast_add_one (L := L) hm
        have h2 : r.coeff (m + 1) * ((m : L) + 1) * ((u⁻¹ : Lˣ) : L) = 0 := by rw [h1, zero_mul]
        rw [mul_assoc, ← hu, Units.mul_inv, mul_one] at h2
        exact h2
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨r.coeff 0, ?_⟩
  have e : G - C (r.coeff 0) = q * (G /ₘ q) := by
    conv_lhs => rw [hsplit]
    rw [← hrc]; ring
  rw [e]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem exists_eq_of_root_of_derivative_pow_isUnit (φ : L →+* Ω) (hφ : Function.Injective φ) (x : Ω) (c0 : L) (hc0 : φ c0 = x ^ p)
    (Q : L[X]) (hQ : Q.eval₂ φ x = 0) (v : L) (hv : φ v * ((derivative Q).eval₂ φ x) ^ p = 1) :
    ∃ l : L, φ l = x := by
  classical
  set I := Ideal.span {(X ^ p - C c0 : L[X])} with hI
  have hevI : ∀ f ∈ I, f.eval₂ φ x = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    simp [eval₂_mul, hc0]
  have hevcomp : ∀ (F G : L[X]), (F.comp G).eval₂ φ x = F.eval₂ φ (G.eval₂ φ x) := fun F G => eval₂_comp φ
  set d := derivative Q with hd
  let N : L[X] → L[X] := fun G => G - Q.comp G * C v * (d.comp G) ^ (p - 1)
  have hp1 : ∀ z : L[X], z ^ p = z ^ (p - 1) * z := fun z => by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  have hN1 : ∀ G : L[X], G.eval₂ φ x = x → (N G).eval₂ φ x = x := by
    intro G hG
    simp only [N, eval₂_sub, eval₂_mul, hevcomp, hG, hQ, zero_mul, sub_zero]
  have hunit : ∀ G : L[X], G.eval₂ φ x = x → 1 - C v * (d.comp G) ^ p ∈ I := by
    intro G hG
    obtain ⟨c, hc, hcI⟩ := exists_pow_sub_C_mem_span_X_pow_sub_C φ x c0 hc0 (d.comp G)
    rw [hevcomp, hG] at hc
    have hvc : v * c = 1 := hφ (by rw [map_mul, map_one, hc]; exact hv)
    have hvc' : C v * C c = (1 : L[X]) := by rw [← C_mul, hvc, C_1]
    have e : 1 - C v * (d.comp G) ^ p = -(C v) * ((d.comp G) ^ p - C c) := by
      linear_combination -hvc'
    rw [e]; exact I.mul_mem_left _ hcI
  have hN2 : ∀ G : L[X], ∃ k : L[X],
      Q.comp (N G) = Q.comp G * (1 - C v * (d.comp G) ^ p) + k * (Q.comp G) ^ 2 := by
    intro G
    obtain ⟨k, hk⟩ := binomExpansion (Q.map C) G (-(Q.comp G * C v * (d.comp G) ^ (p - 1)))
    refine ⟨k * (C v * (d.comp G) ^ (p - 1)) ^ 2, ?_⟩
    have e1 : ∀ H : L[X], (Q.map C).eval H = Q.comp H := fun H => by rw [eval_map]; rfl
    have e2 : (Q.map C).derivative.eval G = d.comp G := by rw [derivative_map, eval_map]; rfl
    have eN : N G = G + -(Q.comp G * C v * (d.comp G) ^ (p - 1)) := sub_eq_add_neg _ _
    rw [eN, ← e1, hk, e1, e2, hp1]; ring
  let Gs : ℕ → L[X] := fun k => N^[k] X
  have hGs : ∀ k, Gs (k + 1) = N (Gs k) := fun k => Function.iterate_succ_apply' N k X
  have hGx : ∀ k, (Gs k).eval₂ φ x = x := by
    intro k; induction k with
    | zero => simp [Gs]
    | succ k ih => rw [hGs]; exact hN1 _ ih
  have hGQ : ∀ k, Q.comp (Gs k) ∈ I ⊔ Ideal.span {Q ^ (2 ^ k)} := by
    intro k; induction k with
    | zero =>
      refine Ideal.mem_sup_right ?_
      simp [Gs]
    | succ k ih =>
      obtain ⟨kk, hkk⟩ := hN2 (Gs k)
      rw [hGs, hkk]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_left _ (hunit _ (hGx k)))) ?_
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ih
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hb
      have e : kk * (Q.comp (Gs k)) ^ 2 = kk * (a * (a + 2 * b)) + kk * t ^ 2 * Q ^ (2 ^ (k + 1)) := by
        rw [show Q ^ (2 ^ (k + 1)) = (Q ^ (2 ^ k)) ^ 2 by rw [pow_succ, pow_mul], ← hab, ← ht]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_left _ (I.mul_mem_right _ ha)))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  have hQp : Q ^ p ∈ I := by
    obtain ⟨c, hc, hcI⟩ := exists_pow_sub_C_mem_span_X_pow_sub_C φ x c0 hc0 Q
    rw [hQ, zero_pow hp.out.ne_zero] at hc
    have hc0' : c = 0 := hφ (by rw [hc, map_zero])
    simpa [hc0'] using hcI
  have hle : I ⊔ Ideal.span {Q ^ (2 ^ p)} ≤ I := by
    refine sup_le le_rfl ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have e : Q ^ (2 ^ p) = Q ^ (2 ^ p - p) * Q ^ p := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.lt_two_pow_self).le]
    rw [SetLike.mem_coe, e]; exact I.mul_mem_left _ hQp
  set G := Gs p with hG
  have hQG : Q.comp G ∈ I := hle (hGQ p)
  have hD : derivative G * d.comp G ∈ I := by
    have := derivative_mem_span_X_pow_sub_C c0 hQG
    rwa [derivative_comp] at this
  have hG' : derivative G ∈ I := by
    have e : derivative G = derivative G * (1 - C v * (d.comp G) ^ p) +
        C v * (d.comp G) ^ (p - 1) * (derivative G * d.comp G) := by
      rw [hp1]; ring
    rw [e]
    exact I.add_mem (I.mul_mem_left _ (hunit _ (hGx p))) (I.mul_mem_left _ hD)
  obtain ⟨l, hl⟩ := exists_sub_C_mem_span_of_derivative_mem c0 hG'
  refine ⟨l, ?_⟩
  have h1 := hevI _ hl
  rw [eval₂_sub, eval₂_C, hGx p] at h1
  exact (sub_eq_zero.1 h1).symm

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PurelyInseparablePolynomial


open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace ExchangeChartCoordinates
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem isUnitTimesMonomial_inv {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : Subalgebra κ l) {m : ℕ} (x : Fin m → S)
    {g : l} (h : Desingularization.IsUnitTimesMonomial S x g) : Desingularization.IsUnitTimesMonomial S x g⁻¹ := by
  obtain ⟨e, a, rfl⟩ := h
  refine ⟨e⁻¹, fun i => -a i, ?_⟩
  have he : (((e⁻¹ : Sˣ) : S) : l) = (((e : S)) : l)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have h1 : ((e⁻¹ : Sˣ) : S) * (e : S) = 1 := by simp
    show ((((e⁻¹ : Sˣ) : S) * (e : S) : S) : l) = 1
    rw [h1]; rfl
  rw [he, mul_inv, ← Finset.prod_inv_distrib]
  simp [zpow_neg]

omit [Fact p.Prime] in
theorem absoluteCoords_mem_ambientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) : S.absoluteCoords p w i ∈ S.ambientSubring := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, CoordinateChart.boundary]; exact Subalgebra.mem_map.mpr ⟨_, (S.x k).2, rfl⟩
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]; exact Subalgebra.mem_map.mpr ⟨_, (S.y k).2, rfl⟩
  · simp only [CoordinateChart.absoluteCoords, Fin.append_right]; exact Subalgebra.mem_map.mpr ⟨_, (S.W k).2, rfl⟩

omit [Fact p.Prime] in
theorem absoluteCoords_eq_boundary_or_param_or_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) :
    (∃ k, S.absoluteCoords p w i = S.boundary p w k) ∨ (∃ k, S.absoluteCoords p w i = ((S.y k : S.S) : Ω)) ∨
      ∃ k, S.absoluteCoords p w i = ((S.W k : S.S) : Ω) := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left]; exact Or.inl ⟨k, rfl⟩
    · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]; exact Or.inr (Or.inl ⟨k, rfl⟩)
  · simp only [CoordinateChart.absoluteCoords, Fin.append_right]; exact Or.inr (Or.inr ⟨k, rfl⟩)

theorem generators_mem_pPowerSpanLocalized_of_U_mem {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
    (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (c b : Ω) (wc : Sp.ambientSubring) (wlog : Bool)
    (DD : ℕ → Ω → Ω) (sig : Sp.ambientSubring →+* Ω) (δ₀ : Ω) {N : ℕ} (τ : Fin N → Ω) [IsLocalRing σ'.centerSubring]
    (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1))
    (h1 : (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring) (h8 : c = 0 ∨ IsMonomialInChart p w Sp c) (h9 : IsMonomialInChart p w Sp b)
    (h10 : IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD)
    (h14 : ∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g))
    (h19 : wlog = false → σ'.U = wc - sig wc) (h20 : wlog = true → σ'.U = wc / sig wc - 1)
    (h24 : ∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g))
    (h21 : Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω)) (hM : adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring)
    (hinv : IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ) (hτ : ∀ i, τ i ∈ adicCompletion w σ.centerSubring)
    (GU : σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) :
    (∀ g : Sp.ambientSubring, sig g ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ) ∧
    (σ.U - c) / b ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ ∧
      σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ := by
  set R' := σ'.centerSubring with hR'
  set Rp := refinedCenterRing p σ.toUniformizationState Sp with hRp
  set μ := ∏ i, Sp.boundary p w i with hμdef
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hCR' : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ R' := coe_mem_closure_centerLocalization σ'.ch σ'.U
  have hCR : ∀ s : Sp.S, ((s : σ.l) : Ω) ∈ Rp := coe_mem_closure_centerLocalization Sp σ.U
  have hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState
  have hUh : σ.U ∈ adicCompletion w R' := hM (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (MonomialCompletionOfClosure.U_mem_centerRing σ.toUniformizationState))
  have hRpH : (Rp : Set Ω) ⊆ adicCompletion w R' := by
    let H := StepCompletionInclusions.completionSubring w R'
    let T : Subalgebra σ.κ Ω := { H with algebraMap_mem' := fun x => h1 (StepCompletionInclusions.coe_mem_ambientSubring Sp x) }
    have hAT : Sp.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} ≤ T :=
      sup_le (fun y hy => h1 hy) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hUh))
    have hle : Rp ≤ H := by
      refine Subring.closure_le.mpr ?_
      rintro f ⟨g, hg, h, hh, hw1, rfl⟩
      have hgH : g ∈ H := hAT hg
      have hhH : h ∈ adicCompletion w R' := hAT hh
      rw [div_eq_mul_inv]
      exact H.mul_mem hgH (ClosedBallIdeal.inv_mem_adicCompletion w hunit hhH hw1)
    exact fun f hf => hle hf
  have hPH : adicCompletion w Rp ⊆ adicCompletion w R' := StepCompletionInclusions.adicCompletion_subset_of_subset w hRpH
  have hτ' : ∀ i, τ i ∈ adicCompletion w R' := fun i => hM (hτ i)
  have hμ'h : μ' ∈ adicCompletion w R' :=
    (completionSubring w R' hw').prod_mem fun i _ => AdicCompletionMembership.mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ R' → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 (m := 0) (by simpa using AdicCompletionMembership.mem_adicCompletion_of_mem w R' h)
  obtain ⟨H0, _, _, H4, H5, _, _⟩ := h10
  have hsig_t : ∀ t : Sp.ambientSubring, (t : Ω) ≠ wc → ((∃ i, (t : Ω) = Sp.boundary p w i) ∨ (∃ i, (t : Ω) = ((Sp.y i : Sp.S) : Ω)) ∨
      (∃ i, (t : Ω) = ((Sp.W i : Sp.S) : Ω))) → sig t = t := by
    intro t hne ht
    have htH : (t : Ω) ∈ adicCompletion w Sp.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem _ _ t.2
    have hser : ValuationHasSum w (fun j => DD j t * δ₀ ^ j) t := by
      have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => DD j t * δ₀ ^ j) (fun j hj => by
        show DD j t * δ₀ ^ j = 0
        rw [H5 j hj t hne ht, zero_mul])
      simpa [H0 t htH] using this
    exact ValuationSummation.valuationHasSum_unique w (h14 t) hser
  have hbdS : ∀ i, Sp.boundary p w i ∈ Sp.ambientSubring := fun i =>
    Subalgebra.mem_map.mpr ⟨((Sp.x i : Sp.S) : σ.l), (Sp.x i).2, rfl⟩
  have hmd : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → ∃ m : ℕ, μ' ^ m * g⁻¹ ∈ R' := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    exact exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR' hgl
  have hdi : ∀ i, ∃ m : ℕ, μ' ^ m * (Sp.boundary p w i)⁻¹ ∈ R' := by
    intro i
    set tg : Sp.ambientSubring := ⟨Sp.boundary p w i, hbdS i⟩ with htg
    have hmt := h24 tg (Or.inl ⟨i, rfl⟩)
    by_cases hwc : Sp.boundary p w i = (wc : Ω)
    · cases hwl : wlog
      · exfalso
        rcases H4 with ⟨h1', _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · rw [hwl] at h1'; exact Bool.false_ne_true h1'
        · exact StepCompletionInclusions.boundary_ne_param Sp i j (hwc.trans hj)
        · exact StepCompletionInclusions.boundary_ne_residueCoord Sp i j (hwc.trans hj)
      · have htw : tg = wc := Subtype.ext hwc
        have hU' : σ'.U = Sp.boundary p w i / sig tg - 1 := by rw [h20 hwl, htw, ← hwc]
        have hsig0 : sig tg ≠ 0 := by
          intro h0
          have := σ'.hU
          rw [hU', h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
          exact lt_irrefl _ this
        have ht : Sp.boundary p w i = sig tg * (1 + σ'.U) := by rw [hU']; field_simp; ring
        have hu : 1 + σ'.U ∈ R' := Subring.add_mem _ (Subring.one_mem _) (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
        have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
        have hui : (1 + σ'.U)⁻¹ ∈ R' := hunit ⟨_, hu⟩ hu1
        obtain ⟨m, hm⟩ := hmd hmt
        refine ⟨m, ?_⟩
        rw [ht, mul_inv, ← mul_assoc]
        exact R'.mul_mem hm hui
    · have hs : sig tg = Sp.boundary p w i := hsig_t tg hwc (Or.inl ⟨i, rfl⟩)
      rw [hs] at hmt
      exact hmd hmt
  have hden : ∃ k : ℕ, μ' ^ k * μ⁻¹ ∈ R' := by
    choose m hm using hdi
    refine ⟨∑ i, m i, ?_⟩
    have e : μ' ^ (∑ i, m i) * μ⁻¹ = ∏ i, (μ' ^ m i * (Sp.boundary p w i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμdef, Finset.prod_inv_distrib]
    rw [e]; exact R'.prod_mem fun i _ => hm i
  have hμ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero Sp i
  have hbdRp : ∀ i, Sp.boundary p w i ∈ Rp := fun i => boundary_mem_closure_centerLocalization w Sp σ.U i
  have hμRp : μ ∈ Rp := Rp.prod_mem fun i _ => hbdRp i
  have hμinv : μ⁻¹ ∈ L := by
    obtain ⟨m, hm⟩ := exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant hbdRp hinv
    obtain ⟨k, hk⟩ := hden
    have hy : μ ^ (p * m + 1) ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hPH τ hm)
    have hyinv : (μ ^ (p * m + 1))⁻¹ ∈ L := by
      refine inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy (pow_ne_zero _ hμ0) (m := k * (p * m + 1)) ?_
      have e : μ' ^ (k * (p * m + 1)) * (μ ^ (p * m + 1))⁻¹ = (μ' ^ k * μ⁻¹) ^ (p * m + 1) := by
        rw [mul_pow, pow_mul, inv_pow]
      rw [e]; exact AdicCompletionMembership.mem_adicCompletion_of_mem w R' (R'.pow_mem hk _)
    have hpow : (μ ^ m) ^ p ∈ L := by
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
      have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem)
        (hRpH (Rp.pow_mem hμRp m))
      simpa using this
    have e : μ⁻¹ = (μ ^ m) ^ p * (μ ^ (p * m + 1))⁻¹ := by
      rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm m p, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    rw [e]; exact L.mul_mem hpow hyinv
  have hPL : ∀ f ∈ Rp, f ∈ L := by
    intro f hf
    obtain ⟨K, a', ha', he⟩ := hinv f (AdicCompletionMembership.mem_adicCompletion_of_mem w Rp hf)
    have h1' : μ ^ (p * K) * f ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hPH τ ⟨a', ha', he⟩)
    have e : f = (μ⁻¹) ^ (p * K) * (μ ^ (p * K) * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv _) h1'
  have hmonoL : ∀ {g : Ω}, IsMonomialInChart p w Sp g → g ∈ L := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial Sp Rp hCR (isUnitTimesMonomial_inv Sp.S Sp.x hgl)
    rw [IntermediateField.coe_inv, inv_inv] at hm
    have e : (gl : Ω) = (μ⁻¹) ^ m * (μ ^ m * (gl : Ω)) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv _) (hPL _ hm)
  have hmonoInv : ∀ {g : Ω}, IsMonomialInChart p w Sp g → g⁻¹ ∈ L := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    have := hmonoL ⟨gl⁻¹, rfl, isUnitTimesMonomial_inv Sp.S Sp.x hgl⟩
    rwa [IntermediateField.coe_inv] at this
  have hwcL : (wc : Ω) ∈ L := hPL _ (mem_closure_centerLocalization_of_mem_ambientSubring Sp σ.U wc.2)
  have hsigwc : sig wc ∈ L := by
    cases hwl : wlog
    · have e : sig wc = (wc : Ω) - σ'.U := by rw [h19 hwl]; ring
      rw [e]; exact L.sub_mem hwcL GU
    · have hU' := h20 hwl
      have hsig0 : sig wc ≠ 0 := by
        intro h0
        have := σ'.hU
        rw [hU', h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
        exact lt_irrefl _ this
      have hwc0 : (wc : Ω) ≠ 0 := by
        rcases H4 with ⟨_, i, hi⟩ | ⟨hf, _⟩
        · rw [hi]; exact boundary_ne_zero Sp i
        · rw [hwl] at hf; exact absurd hf (by decide)
      have hu : 1 + σ'.U ∈ R' := Subring.add_mem _ (Subring.one_mem _) (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
      have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
      have hu0 : 1 + σ'.U ≠ 0 := fun h0 => by rw [h0, map_zero] at hu1; exact zero_ne_one hu1
      have huL : 1 + σ'.U ∈ L := L.add_mem L.one_mem GU
      have huiL : (1 + σ'.U)⁻¹ ∈ L := hinvL _ huL hu0 (hunit ⟨_, hu⟩ hu1)
      have h1u : 1 + σ'.U = (wc : Ω) / sig wc := by rw [hU']; ring
      have e : sig wc = (wc : Ω) * (1 + σ'.U)⁻¹ := by rw [h1u, inv_div]; field_simp
      rw [e]; exact L.mul_mem hwcL huiL
  have hB := chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp
  have hcL : ∀ i, sig ⟨Sp.absoluteCoords p w i, absoluteCoords_mem_ambientSubring Sp i⟩ ∈ L := by
    intro i
    by_cases hi : Sp.absoluteCoords p w i = (wc : Ω)
    · have : (⟨Sp.absoluteCoords p w i, absoluteCoords_mem_ambientSubring Sp i⟩ : Sp.ambientSubring) = wc := Subtype.ext hi
      rw [this]; exact hsigwc
    · rw [hsig_t _ hi (absoluteCoords_eq_boundary_or_param_or_residueCoord Sp i)]; exact hPL _ (mem_closure_centerLocalization_of_mem_ambientSubring Sp σ.U (absoluteCoords_mem_ambientSubring Sp i))
  have hpL : ∀ z : Sp.ambientSubring, sig z ^ p ∈ L := by
    intro z
    have hz : sig z ∈ R' := mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U (h21 ⟨z, rfl⟩)
    refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hz)
    simpa using this
  refine ⟨fun g => ?_, ?_, GU⟩
  · obtain ⟨a, ha, he⟩ := hB.1 (g : Ω) g.2
    have hg : g = ∑ I, (∏ i, (⟨Sp.absoluteCoords p w i, absoluteCoords_mem_ambientSubring Sp i⟩ : Sp.ambientSubring) ^ (I i : ℕ)) *
        (⟨a I, ha I⟩ : Sp.ambientSubring) ^ p := by
      apply Subtype.ext
      rw [he]; push_cast; rfl
    rw [hg, map_sum]
    refine L.sum_mem fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    exact L.mul_mem (L.prod_mem fun i _ => by rw [map_pow]; exact L.pow_mem (hcL i) _) (hpL _)
  · have hU : σ.U ∈ L := hPL _ (U_mem_closure_centerLocalization Sp σ.U)
    have hc : c ∈ L := by
      rcases h8 with rfl | hcm
      · exact L.zero_mem
      · exact hmonoL hcm
    rw [div_eq_mul_inv]
    exact L.mul_mem (L.sub_mem hU hc) (hmonoInv h9)

theorem U_mem_pPowerSpanLocalized {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
    (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (Sp : CoordinateChart p w σ.κ σ.l) (c b : Ω) (wc : Sp.ambientSubring) (wlog : Bool)
    (DD : ℕ → Ω → Ω) (sig : Sp.ambientSubring →+* Ω) (δ₀ : Ω) {N : ℕ} (τ : Fin N → Ω) [IsLocalRing σ'.centerSubring]
    (hdom : ∀ f : σ'.centerSubring, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal σ'.centerSubring ↔ w (f : Ω) < 1))
    (h1 : (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring) (h8 : c = 0 ∨ IsMonomialInChart p w Sp c) (h9 : IsMonomialInChart p w Sp b)
    (h10 : IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD) {a : Ω} {j : ℕ} {h : Ω}
    (h11 : (a - c ^ p ^ j) / b ^ p ^ j ∈ Sp.ambientSubring) (h12 : h = DD 1 ((a - c ^ p ^ j) / b ^ p ^ j))
    (h14 : ∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g))
    (h15 : ValuationHasSum w (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j) * δ₀ ^ i) (((σ.U - c) / b) ^ p ^ j))
    (h25 : ∃ hl : Sp.ambientSubring, (hl : Ω) = h ∧ IsMonomialInChart p w σ'.ch (sig hl))
    (h19 : wlog = false → σ'.U = wc - sig wc) (h20 : wlog = true → σ'.U = wc / sig wc - 1)
    (h24 : ∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g))
    (h21 : Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω)) (hM : adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring)
    (hinv : IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ) (hτ : ∀ i, τ i ∈ adicCompletion w σ.centerSubring)
    : σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ := by
  classical
  set R' := σ'.centerSubring with hR'
  set Rp := refinedCenterRing p σ.toUniformizationState Sp with hRp
  set μ := ∏ i, Sp.boundary p w i with hμdef
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hCR' : ∀ s : σ'.ch.S, ((s : σ'.l) : Ω) ∈ R' := coe_mem_closure_centerLocalization σ'.ch σ'.U
  have hCR : ∀ s : Sp.S, ((s : σ.l) : Ω) ∈ Rp := coe_mem_closure_centerLocalization Sp σ.U
  have hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState
  have hUh : σ.U ∈ adicCompletion w R' := hM (AdicCompletionMembership.mem_adicCompletion_of_mem w _ (MonomialCompletionOfClosure.U_mem_centerRing σ.toUniformizationState))
  have hRpH : (Rp : Set Ω) ⊆ adicCompletion w R' := by
    let H := StepCompletionInclusions.completionSubring w R'
    let T : Subalgebra σ.κ Ω := { H with algebraMap_mem' := fun x => h1 (StepCompletionInclusions.coe_mem_ambientSubring Sp x) }
    have hAT : Sp.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U} ≤ T :=
      sup_le (fun y hy => h1 hy) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hUh))
    have hle : Rp ≤ H := by
      refine Subring.closure_le.mpr ?_
      rintro f ⟨g, hg, h, hh, hw1, rfl⟩
      have hgH : g ∈ H := hAT hg
      have hhH : h ∈ adicCompletion w R' := hAT hh
      rw [div_eq_mul_inv]
      exact H.mul_mem hgH (ClosedBallIdeal.inv_mem_adicCompletion w hunit hhH hw1)
    exact fun f hf => hle hf
  have hPH : adicCompletion w Rp ⊆ adicCompletion w R' := StepCompletionInclusions.adicCompletion_subset_of_subset w hRpH
  have hτ' : ∀ i, τ i ∈ adicCompletion w R' := fun i => hM (hτ i)
  have hμ'h : μ' ∈ adicCompletion w R' :=
    (completionSubring w R' hw').prod_mem fun i _ => AdicCompletionMembership.mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → y⁻¹ ∈ R' → y⁻¹ ∈ L := fun y hy hy0 h =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 (m := 0) (by simpa using AdicCompletionMembership.mem_adicCompletion_of_mem w R' h)
  obtain ⟨H0, H1, H2, H4, H5, H6, _⟩ := h10
  have hsig_t : ∀ t : Sp.ambientSubring, (t : Ω) ≠ wc → ((∃ i, (t : Ω) = Sp.boundary p w i) ∨ (∃ i, (t : Ω) = ((Sp.y i : Sp.S) : Ω)) ∨
      (∃ i, (t : Ω) = ((Sp.W i : Sp.S) : Ω))) → sig t = t := by
    intro t hne ht
    have htH : (t : Ω) ∈ adicCompletion w Sp.ambientSubring := AdicCompletionMembership.mem_adicCompletion_of_mem _ _ t.2
    have hser : ValuationHasSum w (fun j => DD j t * δ₀ ^ j) t := by
      have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => DD j t * δ₀ ^ j) (fun j hj => by
        show DD j t * δ₀ ^ j = 0
        rw [H5 j hj t hne ht, zero_mul])
      simpa [H0 t htH] using this
    exact ValuationSummation.valuationHasSum_unique w (h14 t) hser
  have hbdS : ∀ i, Sp.boundary p w i ∈ Sp.ambientSubring := fun i =>
    Subalgebra.mem_map.mpr ⟨((Sp.x i : Sp.S) : σ.l), (Sp.x i).2, rfl⟩
  have hmd : ∀ {g : Ω}, IsMonomialInChart p w σ'.ch g → ∃ m : ℕ, μ' ^ m * g⁻¹ ∈ R' := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    exact exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' hCR' hgl
  have hdi : ∀ i, ∃ m : ℕ, μ' ^ m * (Sp.boundary p w i)⁻¹ ∈ R' := by
    intro i
    set tg : Sp.ambientSubring := ⟨Sp.boundary p w i, hbdS i⟩ with htg
    have hmt := h24 tg (Or.inl ⟨i, rfl⟩)
    by_cases hwc : Sp.boundary p w i = (wc : Ω)
    · cases hwl : wlog
      · exfalso
        rcases H4 with ⟨h1', _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · rw [hwl] at h1'; exact Bool.false_ne_true h1'
        · exact StepCompletionInclusions.boundary_ne_param Sp i j (hwc.trans hj)
        · exact StepCompletionInclusions.boundary_ne_residueCoord Sp i j (hwc.trans hj)
      · have htw : tg = wc := Subtype.ext hwc
        have hU' : σ'.U = Sp.boundary p w i / sig tg - 1 := by rw [h20 hwl, htw, ← hwc]
        have hsig0 : sig tg ≠ 0 := by
          intro h0
          have := σ'.hU
          rw [hU', h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
          exact lt_irrefl _ this
        have ht : Sp.boundary p w i = sig tg * (1 + σ'.U) := by rw [hU']; field_simp; ring
        have hu : 1 + σ'.U ∈ R' := Subring.add_mem _ (Subring.one_mem _) (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
        have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
        have hui : (1 + σ'.U)⁻¹ ∈ R' := hunit ⟨_, hu⟩ hu1
        obtain ⟨m, hm⟩ := hmd hmt
        refine ⟨m, ?_⟩
        rw [ht, mul_inv, ← mul_assoc]
        exact R'.mul_mem hm hui
    · have hs : sig tg = Sp.boundary p w i := hsig_t tg hwc (Or.inl ⟨i, rfl⟩)
      rw [hs] at hmt
      exact hmd hmt
  have hden : ∃ k : ℕ, μ' ^ k * μ⁻¹ ∈ R' := by
    choose m hm using hdi
    refine ⟨∑ i, m i, ?_⟩
    have e : μ' ^ (∑ i, m i) * μ⁻¹ = ∏ i, (μ' ^ m i * (Sp.boundary p w i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hμdef, Finset.prod_inv_distrib]
    rw [e]; exact R'.prod_mem fun i _ => hm i
  have hμ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => boundary_ne_zero Sp i
  have hbdRp : ∀ i, Sp.boundary p w i ∈ Rp := fun i => boundary_mem_closure_centerLocalization w Sp σ.U i
  have hμRp : μ ∈ Rp := Rp.prod_mem fun i _ => hbdRp i
  have hμinv : μ⁻¹ ∈ L := by
    obtain ⟨m, hm⟩ := exists_prod_pow_mem_pPowerSpan_of_isPPowerInvariant hbdRp hinv
    obtain ⟨k, hk⟩ := hden
    have hy : μ ^ (p * m + 1) ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hPH τ hm)
    have hyinv : (μ ^ (p * m + 1))⁻¹ ∈ L := by
      refine inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy (pow_ne_zero _ hμ0) (m := k * (p * m + 1)) ?_
      have e : μ' ^ (k * (p * m + 1)) * (μ ^ (p * m + 1))⁻¹ = (μ' ^ k * μ⁻¹) ^ (p * m + 1) := by
        rw [mul_pow, pow_mul, inv_pow]
      rw [e]; exact AdicCompletionMembership.mem_adicCompletion_of_mem w R' (R'.pow_mem hk _)
    have hpow : (μ ^ m) ^ p ∈ L := by
      refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
      have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem)
        (hRpH (Rp.pow_mem hμRp m))
      simpa using this
    have e : μ⁻¹ = (μ ^ m) ^ p * (μ ^ (p * m + 1))⁻¹ := by
      rw [← pow_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm m p, mul_inv_cancel₀ (pow_ne_zero _ hμ0), one_mul]
    rw [e]; exact L.mul_mem hpow hyinv
  have hPL : ∀ f ∈ Rp, f ∈ L := by
    intro f hf
    obtain ⟨K, a', ha', he⟩ := hinv f (AdicCompletionMembership.mem_adicCompletion_of_mem w Rp hf)
    have h1' : μ ^ (p * K) * f ∈ L := mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ (pPowerSpan_mono hPH τ ⟨a', ha', he⟩)
    have e : f = (μ⁻¹) ^ (p * K) * (μ ^ (p * K) * f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv _) h1'
  have hmonoL : ∀ {g : Ω}, IsMonomialInChart p w Sp g → g ∈ L := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial Sp Rp hCR (isUnitTimesMonomial_inv Sp.S Sp.x hgl)
    rw [IntermediateField.coe_inv, inv_inv] at hm
    have e : (gl : Ω) = (μ⁻¹) ^ m * (μ ^ m * (gl : Ω)) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
    rw [e]; exact L.mul_mem (L.pow_mem hμinv _) (hPL _ hm)
  have hmonoInv : ∀ {g : Ω}, IsMonomialInChart p w Sp g → g⁻¹ ∈ L := by
    intro g hg
    obtain ⟨gl, rfl, hgl⟩ := hg
    have := hmonoL ⟨gl⁻¹, rfl, isUnitTimesMonomial_inv Sp.S Sp.x hgl⟩
    rwa [IntermediateField.coe_inv] at this
  have hwcL : (wc : Ω) ∈ L := hPL _ (mem_closure_centerLocalization_of_mem_ambientSubring Sp σ.U wc.2)
  have hT : (σ.U - c) / b ∈ L := by
    have hU : σ.U ∈ L := hPL _ (U_mem_closure_centerLocalization Sp σ.U)
    have hc : c ∈ L := by
      rcases h8 with rfl | hcm
      · exact L.zero_mem
      · exact hmonoL hcm
    rw [div_eq_mul_inv]
    exact L.mul_mem (L.sub_mem hU hc) (hmonoInv h9)
  set Hs := StepCompletionInclusions.completionSubring w Sp.ambientSubring with hHs
  have hHsR : ∀ z : Sp.ambientSubring, (z : Ω) ∈ Hs := fun z => AdicCompletionMembership.mem_adicCompletion_of_mem _ _ z.2
  have D_mul : ∀ f ∈ Hs, ∀ g ∈ Hs, DD 1 (f * g) = f * DD 1 g + DD 1 f * g := by
    intro f hf g hg
    rw [(H1 1 f hf g hg).2, Finset.sum_range_succ, Finset.sum_range_one, H0 f hf,
      show (1 - 1 : ℕ) = 0 from rfl, H0 g hg]
  have D_one : DD 1 1 = 0 := by
    have h1' := D_mul 1 Hs.one_mem 1 Hs.one_mem
    simp only [one_mul, mul_one] at h1'
    linear_combination -h1'
  have D_pow : ∀ f ∈ Hs, ∀ n : ℕ, DD 1 (f ^ n) = (n : Ω) * f ^ (n - 1) * DD 1 f := by
    intro f hf n
    induction n with
    | zero => simp [D_one]
    | succ n ih =>
      rw [pow_succ, D_mul _ (Hs.pow_mem hf n) _ hf, ih]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have D_sum : ∀ (s : Finset ((Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s)) → Fin p)) (F : _ → Ω),
      (∀ I ∈ s, F I ∈ Hs) → DD 1 (∑ I ∈ s, F I) = ∑ I ∈ s, DD 1 (F I) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using (show DD 1 0 = 0 by
        have h0 := (H1 1 0 Hs.zero_mem 0 Hs.zero_mem).1; simp only [add_zero] at h0; linear_combination -h0)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, (H1 1 _ (hF i (Finset.mem_insert_self _ _)) _
        (Hs.sum_mem fun I hI => hF I (Finset.mem_insert_of_mem hI))).1,
        ih fun I hI => hF I (Finset.mem_insert_of_mem hI)]
  have D_prod0 : ∀ (s : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s))) (F : _ → Ω),
      (∀ i ∈ s, F i ∈ Hs ∧ DD 1 (F i) = 0) → DD 1 (∏ i ∈ s, F i) = 0 := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using D_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, D_mul _ (hF i (Finset.mem_insert_self _ _)).1 _
        (Hs.prod_mem fun k hk => (hF k (Finset.mem_insert_of_mem hk)).1),
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk), (hF i (Finset.mem_insert_self _ _)).2]
      ring
  have hB := chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff Sp
  set t := Sp.absoluteCoords p w with ht
  set tS : _ → Sp.ambientSubring := fun i => (⟨t i, absoluteCoords_mem_ambientSubring Sp i⟩ : Sp.ambientSubring) with htS
  set a'S : Sp.ambientSubring := ⟨(a - c ^ p ^ j) / b ^ p ^ j, h11⟩ with ha'S
  obtain ⟨cc, hcc, hea⟩ := hB.1 _ h11
  set ccS : _ → Sp.ambientSubring := fun I => (⟨cc I, hcc I⟩ : Sp.ambientSubring) with hccS
  set ne := Finset.univ.filter (fun i => t i ≠ (wc : Ω)) with hne
  set eq := Finset.univ.filter (fun i => t i = (wc : Ω)) with heq
  set eI : ((Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s)) → Fin p) → ℕ := fun I => ∑ i ∈ eq, (I i : ℕ) with heI
  set kS : ((Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + Sp.c + Sp.s)) → Fin p) → Sp.ambientSubring :=
    fun I => (∏ i ∈ ne, tS i ^ (I i : ℕ)) * ccS I ^ p with hkS
  have hpm : ∀ I, PBasisAndFrobeniusFiniteness.pMonomial p t I = (∏ i ∈ ne, t i ^ (I i : ℕ)) * (wc : Ω) ^ eI I := by
    intro I
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => t i = (wc : Ω)), mul_comm]
    congr 1
    rw [heI, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hkS_coe : ∀ I, (kS I : Ω) = (∏ i ∈ ne, t i ^ (I i : ℕ)) * cc I ^ p := fun I => by
    simp [hkS, htS, hccS]
  rw [← ht] at hea
  have hexpΩ : (a - c ^ p ^ j) / b ^ p ^ j = ∑ I, (kS I : Ω) * (wc : Ω) ^ eI I := by
    rw [hea]
    exact Finset.sum_congr rfl fun I _ => by rw [hpm, hkS_coe]; ring
  have hexp : a'S = ∑ I, kS I * wc ^ eI I := by
    apply Subtype.ext
    show (a - c ^ p ^ j) / b ^ p ^ j = ((∑ I, kS I * wc ^ eI I : Sp.ambientSubring) : Ω)
    push_cast; exact hexpΩ
  have hkD : ∀ I, DD 1 (kS I : Ω) = 0 ∧ (kS I : Ω) ∈ Hs := by
    intro I
    have hc1 : cc I ∈ Hs := hHsR (ccS I)
    have htH : ∀ i, t i ∈ Hs := fun i => hHsR (tS i)
    refine ⟨?_, hHsR _⟩
    rw [hkS_coe]
    rw [D_mul _ (Hs.prod_mem fun i _ => Hs.pow_mem (htH i) _) _ (Hs.pow_mem hc1 _), D_pow _ hc1,
      CharP.cast_eq_zero, zero_mul, zero_mul, mul_zero, D_prod0]
    · ring
    · intro i hi
      refine ⟨Hs.pow_mem (htH i) _, ?_⟩
      rw [D_pow _ (htH i), H5 1 le_rfl (t i) (Finset.mem_filter.1 hi).2 (absoluteCoords_eq_boundary_or_param_or_residueCoord Sp i), mul_zero]
  obtain ⟨hl, hhl, hmh⟩ := h25
  set DwS : Sp.ambientSubring := if wlog then wc else 1 with hDwS
  have hDw : DD 1 (wc : Ω) = (DwS : Ω) := by
    rw [H6, hDwS]; split_ifs <;> rfl
  have hhl' : hl = ∑ I, kS I * ((eI I : Sp.ambientSubring) * wc ^ (eI I - 1)) * DwS := by
    apply Subtype.ext
    rw [hhl, h12, show (a - c ^ p ^ j) / b ^ p ^ j = ((a'S : Sp.ambientSubring) : Ω) from rfl, hexp]
    push_cast
    rw [D_sum _ _ fun I _ => Hs.mul_mem (hkD I).2 (Hs.pow_mem (hHsR wc) _)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [D_mul _ (hkD I).2 _ (Hs.pow_mem (hHsR wc) _), (hkD I).1, D_pow _ (hHsR wc), hDw]
    ring
  set x := sig wc with hx
  have hxR : x ∈ R' := mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U (h21 ⟨wc, rfl⟩)
  have hxp : x ^ p ∈ L := by
    refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hxR)
    simpa using this
  have hpL : ∀ z : Sp.ambientSubring, sig z ^ p ∈ L := by
    intro z
    have hz : sig z ∈ R' := mem_closure_centerLocalization_of_mem_ambientSubring σ'.ch σ'.U (h21 ⟨z, rfl⟩)
    refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hz)
    simpa using this
  have hkL : ∀ I, sig (kS I) ∈ L := by
    intro I
    simp only [hkS, map_mul, map_prod, map_pow]
    refine L.mul_mem (L.prod_mem fun i hi => L.pow_mem ?_ _) (hpL _)
    rw [hsig_t _ (Finset.mem_filter.1 hi).2 (absoluteCoords_eq_boundary_or_param_or_residueCoord Sp i)]
    exact hPL _ (mem_closure_centerLocalization_of_mem_ambientSubring Sp σ.U (absoluteCoords_mem_ambientSubring Sp i))
  have hTq : ((σ.U - c) / b) ^ p ^ j ∈ L := L.pow_mem hT _
  have hsa : sig a'S = ((σ.U - c) / b) ^ p ^ j := ValuationSummation.valuationHasSum_unique w (h14 a'S) h15
  let kL : _ → L := fun I => ⟨sig (kS I), hkL I⟩
  let Q : Polynomial L := ∑ I, Polynomial.C (kL I) * Polynomial.X ^ eI I - Polynomial.C ⟨_, hTq⟩
  have hQ : Q.eval₂ L.subtype x = 0 := by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Subring.coe_subtype]
    rw [← hsa, hexp, map_sum]
    simp only [map_mul, map_pow, kL]
    ring
  have hdQ : (Polynomial.derivative Q).eval₂ L.subtype x = ∑ I, sig (kS I) * ((eI I : Ω) * x ^ (eI I - 1)) := by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_sum,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Subring.coe_subtype, map_mul, map_natCast, kL]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Polynomial.eval₂_natCast]; ring
  have hsh : sig hl = (Polynomial.derivative Q).eval₂ L.subtype x * sig DwS := by
    rw [hdQ, hhl', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [map_mul, map_pow, map_natCast]; ring
  have hsh0 : sig hl ≠ 0 := AdicCompletionMembership.ne_zero_of_isMonomialInCompletion w _ _ (fun i => boundary_ne_zero σ'.ch i)
    (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart σ'.ch (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf) hmh)
  obtain ⟨m, hm⟩ := hmd hmh
  have hshp : (sig hl)⁻¹ ^ p ∈ L := by
    refine ⟨m, ?_⟩
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hm)
    rw [mul_one, mul_pow, ← pow_mul, mul_comm m p] at this
    exact this
  have hx0 : wlog = true → x ≠ 0 := by
    intro hwl h0
    have := σ'.hU
    rw [h20 hwl, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hxL : x ∈ L := by
    have hvL : (if wlog then x ^ p else 1) * (sig hl)⁻¹ ^ p ∈ L := by
      refine L.mul_mem ?_ hshp
      split_ifs
      · exact hxp
      · exact L.one_mem
    obtain ⟨l, hl'⟩ := PurelyInseparablePolynomial.exists_eq_of_root_of_derivative_pow_isUnit L.subtype Subtype.val_injective x ⟨x ^ p, hxp⟩ rfl Q hQ
      ⟨_, hvL⟩ (by
        show ((if wlog then x ^ p else 1) * (sig hl)⁻¹ ^ p) * _ = 1
        have hsD : sig DwS = if wlog then x else 1 := by
          rw [hDwS]; split_ifs <;> simp [hx]
        rw [hsD] at hsh
        cases hwl : wlog
        · simp only [hwl, if_false, mul_one, Bool.false_eq_true] at hsh ⊢
          rw [← hsh, one_mul, ← mul_pow, inv_mul_cancel₀ hsh0, one_pow]
        · simp only [hwl, if_true] at hsh ⊢
          have hx0' := hx0 hwl
          have e : (Polynomial.derivative Q).eval₂ L.subtype x = sig hl / x := by
            rw [hsh]; field_simp
          have key : x * (sig hl)⁻¹ * (sig hl / x) = 1 := by field_simp
          rw [e, ← mul_pow, ← mul_pow, key, one_pow])
    rw [← hl']; exact l.2
  cases hwl : wlog
  · rw [h19 hwl]; exact L.sub_mem hwcL hxL
  · rw [h20 hwl]
    obtain ⟨i, hi⟩ : ∃ i, (wc : Ω) = Sp.boundary p w i := by
      rcases H4 with ⟨_, hi⟩ | ⟨hf, _⟩
      · exact hi
      · rw [hwl] at hf; exact absurd hf (by decide)
    obtain ⟨m', hm'⟩ := hmd (h24 wc (Or.inl ⟨i, hi⟩))
    have hinv' : x⁻¹ ∈ L := inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hxL (hx0 hwl) (AdicCompletionMembership.mem_adicCompletion_of_mem w R' hm')
    rw [div_eq_mul_inv]; exact L.sub_mem (L.mul_mem hwcL hinv') L.one_mem

end ExchangeChartCoordinates

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis

variable (p : ℕ) [Fact p.Prime]

def ExchangeNextCoordInInvariantSet : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
      (Sp : CoordinateChart p w σ.κ σ.l) (c b a : Ω) (j : ℕ) (wc : Sp.ambientSubring) (wlog : Bool) (DD : ℕ → Ω → Ω)
      (sig : Sp.ambientSubring →+* Ω) (δ₀ h : Ω) {N : ℕ} (τ : Fin N → Ω),
      (Sp.ambientSubring : Set Ω) ⊆ adicCompletion w σ'.centerSubring → RefinesMonomially p w σ.ch Sp → a ∈ σ.l → 1 ≤ j →
      c ∈ σ.l → b ∈ σ.l → b ≠ 0 → (c = 0 ∨ IsMonomialInChart p w Sp c) → IsMonomialInChart p w Sp b →
      IsHasseDerivationAlong p w Sp (wc : Ω) wlog DD →
      (a - c ^ p ^ j) / b ^ p ^ j ∈ Sp.ambientSubring → h = DD 1 ((a - c ^ p ^ j) / b ^ p ^ j) → h ≠ 0 →
      (∀ g : Sp.ambientSubring, ValuationHasSum w (fun i => DD i g * δ₀ ^ i) (sig g)) →
      ValuationHasSum w (fun i => DD i ((a - c ^ p ^ j) / b ^ p ^ j) * δ₀ ^ i) (((σ.U - c) / b) ^ p ^ j) →
      w δ₀ < w h →
      (∀ x : Ω, x ∈ σ'.κ ↔ ∃ g : Sp.ambientSubring, (g : Ω) ∈ σ.κ ∧ sig g = x) →
      (σ'.l : Set Ω) = (IntermediateField.adjoin σ'.κ (Set.range sig ∪ {(σ.U - c) / b}) : Set Ω) →
      (wlog = false → σ'.U = wc - sig wc) → (wlog = true → σ'.U = wc / sig wc - 1) →
      Set.range sig ⊆ (σ'.ch.ambientSubring : Set Ω) → (σ.U - c) / b ∈ σ'.ch.ambientSubring →
      BaseLeMonomialFractionRing p w ({x | ∃ g : Sp.ambientSubring, (g : Ω) ∈ ((Sp.B.map σ.l.val : Subalgebra σ.κ Ω) : Set Ω) ∧
        sig g = x} ∪ {(σ.U - c) / b}) σ'.ch →
      (∀ g : Sp.ambientSubring, ((∃ i, (g : Ω) = Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((Sp.y i : Sp.S) : Ω)) →
        IsMonomialInChart p w σ'.ch (sig g)) →
      (∃ hl : Sp.ambientSubring, (hl : Ω) = h ∧ IsMonomialInChart p w σ'.ch (sig hl)) →
      adicCompletion w σ.centerSubring ⊆ adicCompletion w σ'.centerSubring →
      IsPPowerInvariant (p := p) w (refinedCenterRing p σ.toUniformizationState Sp) (Sp.boundary p w) τ → (∀ i, τ i ∈ adicCompletion w σ.centerSubring) →
      σ'.U ∈ pPowerSpanLocalized (p := p) (w := w) σ'.centerSubring (∏ i, σ'.ch.boundary p w i) τ

variable {p}

theorem generatorsMemJacobianSet_of_exchangeNextCoordInInvariantSet (hCenterRingLocalNoetherianAdic : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) (hU : ExchangeNextCoordInInvariantSet.{u} p) : GeneratorsMemJacobianSet.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ σ' Sp c b a j wc wlog DD sig δ₀ h N τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 hM hinv hτ
  have GU := hU Ω w hc σ σ' Sp c b a j wc wlog DD sig δ₀ h τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 hM hinv hτ
  obtain ⟨_i1, _i2, hdom, _⟩ := hCenterRingLocalNoetherianAdic Ω w hc σ'
  exact ExchangeChartCoordinates.generators_mem_pPowerSpanLocalized_of_U_mem σ σ' Sp c b wc wlog DD sig δ₀ τ hdom h1 h8 h9 h10 h14 h19 h20 h24 h21 hM hinv hτ GU

theorem exchangeNextCoordInInvariantSet_of_localDominatedStateRing (hCenterRingLocalNoetherianAdic : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) : ExchangeNextCoordInInvariantSet.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ σ' Sp c b a j wc wlog DD sig δ₀ h N τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 hM hinv hτ
  obtain ⟨_i1, _i2, hdom, _⟩ := hCenterRingLocalNoetherianAdic Ω w hc σ'
  exact ExchangeChartCoordinates.U_mem_pPowerSpanLocalized σ σ' Sp c b wc wlog DD sig δ₀ τ hdom h1 h8 h9 h10 h11 h12 h14 h15 h25 h19 h20 h24 h21
    hM hinv hτ

theorem generatorsMemJacobianSet_of_localDominatedStateRing (hCenterRingLocalNoetherianAdic : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) : GeneratorsMemJacobianSet.{u} p := generatorsMemJacobianSet_of_exchangeNextCoordInInvariantSet hCenterRingLocalNoetherianAdic (exchangeNextCoordInInvariantSet_of_localDominatedStateRing hCenterRingLocalNoetherianAdic)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
