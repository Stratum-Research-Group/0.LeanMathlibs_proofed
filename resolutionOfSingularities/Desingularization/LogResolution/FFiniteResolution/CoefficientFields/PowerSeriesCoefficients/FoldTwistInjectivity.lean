import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
open scoped IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.InjectivityOnChart

variable {Ω : Type u} [Field Ω]

section
variable {A : Subring Ω} {s : Ω → Ω}

theorem map_zero (hm : ∀ f ∈ A, ∀ g ∈ A, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) : s 0 = 0 := by
  have h := (hm 0 A.zero_mem 0 A.zero_mem).2
  rw [add_zero] at h
  linear_combination -h

theorem map_sub_of_mem (hm : ∀ f ∈ A, ∀ g ∈ A, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) {f g : Ω}
    (hf : f ∈ A) (hg : g ∈ A) : s (f - g) = s f - s g := by
  have h := (hm (f - g) (A.sub_mem hf hg) g hg).2
  rw [sub_add_cancel] at h
  linear_combination -h

variable {k k' : Subfield Ω}

theorem aeval_mem_and_apply_aeval_eq_aeval_map {ι : Type*} (σk : k →+* k') (hσ : ∀ c : k, ((σk c : k') : Ω) = s c) (hkA : ∀ x ∈ k, x ∈ A)
    (hm : ∀ f ∈ A, ∀ g ∈ A, s (f * g) = s f * s g ∧ s (f + g) = s f + s g)
    (a : ι → Ω) (ha : ∀ i, a i ∈ A) (P : MvPolynomial ι k) :
    MvPolynomial.aeval a P ∈ A ∧
      s (MvPolynomial.aeval a P) = MvPolynomial.aeval (fun i => s (a i)) (P.map σk) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.map_C, MvPolynomial.aeval_C]
    exact ⟨hkA _ c.2, (hσ c).symm⟩
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact ⟨A.add_mem hp.1 hq.1, by rw [(hm _ hp.1 _ hq.1).2, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.aeval_X]
    exact ⟨A.mul_mem hp.1 (ha i), by rw [(hm _ hp.1 _ (ha i)).1, hp.2]⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.InjectivityOnChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.InjectivityOnChart

variable {Ω : Type u} [Field Ω]

theorem coe_aeval {k : Subfield Ω} {L : IntermediateField k Ω} {ι : Type*} (a' : ι → L) (P : MvPolynomial ι k) :
    ((MvPolynomial.aeval a' P : L) : Ω) = MvPolynomial.aeval (fun i => ((a' i : L) : Ω)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, IntermediateField.coe_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem injOn_of_trdeg_le_trdeg_adjoin {A : Subring Ω} {s : Ω → Ω} {k k' : Subfield Ω} {L : IntermediateField k Ω}
    {E : IntermediateField k' Ω}
    (hm : ∀ f ∈ A, ∀ g ∈ A, s (f * g) = s f * s g ∧ s (f + g) = s f + s g) (h1 : s 1 = 1)
    (hkA : ∀ x ∈ k, x ∈ A) (hAL : ∀ x ∈ A, x ∈ L) (hk' : ∀ x ∈ k, s x ∈ k')
    {ζ a1 : Ω} {N : ℕ} (hN : 0 < N) (ha1 : a1 ∈ A) (hζ : ζ ^ N = s a1)
    (hE : (E : Set Ω) = (IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) : Set Ω))
    {n : ℕ} (htrE : Algebra.trdeg k' E = n) (htrL : Algebra.trdeg k L ≤ n) :
    Set.InjOn s (A : Set Ω) := by
  classical
  let σ0 : k →+* Ω := NextChart.twistOnGround k A s hkA hm h1
  let σk : k →+* k' := σ0.codRestrict k' (fun x => hk' x x.2)
  have hσ : ∀ c : k, ((σk c : k') : Ω) = s c := fun c => rfl
  have hmemE : ∀ z ∈ s '' (A : Set Ω) ∪ {ζ}, z ∈ E := fun z hz => by
    have : z ∈ (IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) : Set Ω) :=
      IntermediateField.subset_adjoin _ _ hz
    rw [← hE] at this; exact this
  let t : Set E := {y | (y : Ω) ∈ s '' (A : Set Ω)}
  let K : IntermediateField k' E := IntermediateField.adjoin k' t
  have halg : Algebra.IsAlgebraic K E := by
    let Cl := algebraicClosure K E
    have hle : IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) ≤ (Cl.restrictScalars k').map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      refine (IntermediateField.mem_map _).2 ⟨⟨z, hmemE z hz⟩, (IntermediateField.mem_restrictScalars _).2 ?_, rfl⟩
      rw [mem_algebraicClosure_iff]
      rcases hz with hz | hz
      · exact isAlgebraic_algebraMap (⟨⟨z, hmemE z (Or.inl hz)⟩, IntermediateField.subset_adjoin _ _ hz⟩ : K)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        have hsa : (⟨s a1, hmemE _ (Or.inl ⟨a1, ha1, rfl⟩)⟩ : E) ∈ K :=
          IntermediateField.subset_adjoin _ _ ⟨a1, ha1, rfl⟩
        refine ⟨X ^ N - Polynomial.C (⟨_, hsa⟩ : K), X_pow_sub_C_ne_zero hN _, ?_⟩
        rw [map_sub, map_pow, aeval_X, aeval_C]
        apply Subtype.ext
        exact sub_eq_zero.2 hζ
    constructor
    intro x
    have hx : (x : Ω) ∈ IntermediateField.adjoin k' (s '' (A : Set Ω) ∪ {ζ}) := by
      have : (x : Ω) ∈ (E : Set Ω) := x.2
      rw [hE] at this; exact this
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 (hle hx)
    have hyx' : y = x := Subtype.ext hyx
    subst hyx'
    exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hy)
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin k' t) E :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).1 halg
  have : FaithfulSMul k' E := (faithfulSMul_iff_algebraMap_injective k' E).2 (algebraMap k' E).injective
  obtain ⟨u, hut, hu⟩ := exists_isTranscendenceBasis_subset (R := k') t
  have hcard : Cardinal.mk u = n := hu.cardinalMk_eq_trdeg.trans htrE
  have hyind : AlgebraicIndependent k' (fun i : u => ((i : E) : Ω)) := hu.1.map' (f := E.val) Subtype.val_injective
  have hex : ∀ i : u, ∃ x, x ∈ (A : Set Ω) ∧ s x = ((i : E) : Ω) := fun i => hut i.2
  choose a ha hsa using hex
  have hyind' : AlgebraicIndependent k' (fun i : u => s (a i)) := by
    have e : (fun i : u => s (a i)) = fun i : u => ((i : E) : Ω) := funext hsa
    rw [e]; exact hyind
  have hσinj : Function.Injective (MvPolynomial.map (σ := u) σk) := MvPolynomial.map_injective _ σk.injective
  have hkey := aeval_mem_and_apply_aeval_eq_aeval_map (A := A) σk hσ hkA hm a (fun i => ha i)
  have haind : AlgebraicIndependent k a := algebraicIndependent_iff.2 fun P hP => by
    have h0 : s (MvPolynomial.aeval a P) = 0 := by rw [hP, map_zero hm]
    rw [(hkey P).2] at h0
    exact hσinj (by rw [(algebraicIndependent_iff.1 hyind') _ h0, _root_.map_zero])
  intro f hf g hg hfg
  by_contra hne
  have hd : f - g ∈ A := A.sub_mem hf hg
  have hd0 : f - g ≠ 0 := sub_ne_zero.2 hne
  have hsd : s (f - g) = 0 := by rw [map_sub_of_mem hm hf hg, hfg, sub_self]
  let a' : u → L := fun i => ⟨a i, hAL _ (ha i)⟩
  let d' : L := ⟨f - g, hAL _ hd⟩
  have ha'ind : AlgebraicIndependent k a' := AlgebraicIndependent.of_comp L.val (by exact haind)
  have hnot : ¬ AlgebraicIndependent k (fun o : Option u => o.elim d' a') := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [Cardinal.mk_option, hcard] at h1
    have h2 : ((n + 1 : ℕ) : Cardinal.{u}) ≤ n := by exact_mod_cast h1.trans htrL
    have := Nat.cast_le.1 h2
    omega
  have halgd : IsAlgebraic (Algebra.adjoin k (Set.range a')) d' := by
    by_contra htr
    exact hnot (AlgebraicIndependent.option_iff.2 ⟨ha'ind, htr⟩)
  have hd'0 : d' ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
  obtain ⟨q, hq0, hq⟩ := halgd.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hd'0)
  have hR0 : ∀ r : Algebra.adjoin k (Set.range a'),
      ((r : L) : Ω) ∈ A ∧ ((r : L) ≠ 0 → s ((r : L) : Ω) ≠ 0) := by
    intro r
    obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.aeval a' P = (r : L) := by
      have hle : Algebra.adjoin k (Set.range a') ≤ (MvPolynomial.aeval (R := k) a').range :=
        le_of_eq (by rw [Algebra.adjoin_range_eq_range_aeval])
      exact hle r.2
    have hc : ((r : L) : Ω) = MvPolynomial.aeval a P := by rw [← hP, coe_aeval]
    refine ⟨hc ▸ (hkey P).1, fun hr0 h0 => ?_⟩
    rw [hc, (hkey P).2] at h0
    have hP0 : P = 0 := hσinj (by rw [(algebraicIndependent_iff.1 hyind') _ h0, _root_.map_zero])
    apply hr0
    rw [← hP, hP0, _root_.map_zero]
  have hpolyA : ∀ Q : (Algebra.adjoin k (Set.range a'))[X], ((aeval d' Q : L) : Ω) ∈ A := by
    intro Q
    induction Q using Polynomial.induction_on with
    | C r => rw [aeval_C]; exact (hR0 r).1
    | add P Q hP hQ => rw [map_add, IntermediateField.coe_add]; exact A.add_mem hP hQ
    | monomial m r hm' =>
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X, IntermediateField.coe_mul]
      exact A.mul_mem hm' hd
  have hdec := Polynomial.X_mul_divX_add q
  have h0 : ((aeval d' q : L) : Ω) = (f - g) * ((aeval d' q.divX : L) : Ω) + ((q.coeff 0 : L) : Ω) := by
    conv_lhs => rw [← hdec]
    rw [map_add, map_mul, aeval_X, aeval_C, IntermediateField.coe_add, IntermediateField.coe_mul]
    rfl
  have hs0 : s ((aeval d' q : L) : Ω) = s ((q.coeff 0 : L) : Ω) := by
    rw [h0, (hm _ (A.mul_mem hd (hpolyA _)) _ (hR0 _).1).2, (hm _ hd _ (hpolyA _)).1, hsd, zero_mul, zero_add]
  have hc0 : s ((q.coeff 0 : L) : Ω) = 0 := by
    rw [← hs0, hq, IntermediateField.coe_zero, map_zero hm]
  exact (hR0 (q.coeff 0)).2 (fun h => hq0 (by exact_mod_cast h)) hc0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.InjectivityOnChart

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [Fact p.Prime]

private theorem eq_of_valuationHasSum {Ω : Type u} [Field Ω] {w : Valuation Ω NNReal} {a : ℕ → Ω} {s t : Ω}
    (hs : ValuationHasSum w a s) (ht : ValuationHasSum w a t) : s = t := by
  by_contra hne
  have hpos : 0 < w (s - t) := (Valuation.pos_iff w).2 (sub_ne_zero.2 hne)
  obtain ⟨N1, h1⟩ := hs _ hpos
  obtain ⟨N2, h2⟩ := ht _ hpos
  have e : s - t = (s - ∑ j ∈ Finset.range (max N1 N2), a j) - (t - ∑ j ∈ Finset.range (max N1 N2), a j) := by
    ring
  have hle := Valuation.map_sub w (s - ∑ j ∈ Finset.range (max N1 N2), a j)
    (t - ∑ j ∈ Finset.range (max N1 N2), a j)
  rw [← e] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle (max_lt (h1 _ (le_max_left _ _)) (h2 _ (le_max_right _ _))))

variable (p) in
def TrdegLeOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState),
    letI : Algebra rc.κ1 rc.l1 := rc.l1.toSubalgebra.algebra
    StepHypotheses σ j a rc → rc.fold = true → Algebra.trdeg rc.κ1 rc.l1 ≤ (n : Cardinal.{u})

variable (p) in
theorem twistInjective_of_trdegLeOfFold (hL : TrdegLeOfFold.{u} p) : TwistInjective.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hFC hf S1p hS1p
  have htrL := hL Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hEL hK σ j a rc hH hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S1, -, -, -, -, hfd⟩ :=
    hH.2.2.1.1
  obtain ⟨S1p', hS1p', -, -, -, -, r5, -, -, -, -, -, -, -, r13, hmul, hs1, r16, -, -⟩ := hfd hf
  obtain rfl : S1p' = S1p := Option.some_injective _ (hS1p'.symm.trans hS1p)
  obtain ⟨-, -, f3, -⟩ := hFC
  have htrE : Algebra.trdeg (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) = (n : Cardinal) := by
    rw [Nat.cast_succ] at f3; exact Cardinal.add_one_inj.1 f3
  have hζ : rc.ζ ^ p ^ rc.j1 = rc.sig1 rc.a1 := eq_of_valuationHasSum r16 (r13 _ r5)
  have hk' : ∀ x ∈ rc.κ1, rc.sig1 x ∈ nextGround σ.toUniformizationState rc := fun x hx => by
    rw [nextGround, if_pos hf]; exact Subfield.subset_closure ⟨x, hx, rfl⟩
  have hAL : ∀ x ∈ S1p'.ambientSubring, x ∈ rc.l1 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := (show x ∈ S1p'.S.map rc.l1.val from hx)
    exact y.2
  have hE : ((nextField σ.toUniformizationState rc : IntermediateField _ Ω) : Set Ω) =
      (IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (rc.sig1 '' (S1p'.ambientSubring : Set Ω) ∪ {rc.ζ}) : Set Ω) := by
    show ((IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (nextFieldGenerators σ.toUniformizationState rc) : IntermediateField _ Ω) :
      Set Ω) = _
    rw [nextFieldGenerators, if_pos hf, hS1p']
    rfl
  exact InjectivityOnChart.injOn_of_trdeg_le_trdeg_adjoin (A := S1p'.ambientSubring) hmul hs1 (fun g hg => ground_mem_ambientSubring S1p' ⟨g, hg⟩) hAL hk'
    (pow_pos (Fact.out : p.Prime).pos _) r5 hζ hE htrE htrL

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart
