import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.WeightedSupNorm.NewtonIteration
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClosureOfImmediateSeparable
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

namespace IntegerMonomialGaussPBasis

structure GaussPBasisData (p : ℕ) (E : Type u) [NormedField E] where
  κ : Subfield E
  es : ℕ
  d : ℕ
  r : ℕ
  s : Fin es → κ
  W : Fin d → E
  x : Fin r → E
  hκ : ∀ y ∈ κ, y ≠ 0 → ‖y‖ = 1
  hs : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p s
  ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim (fun i => (s i : E)) (Sum.elim W x))
  horth : ∀ (a : (Fin es ⊕ Fin d ⊕ Fin r → Fin p) → E) (J : Fin es ⊕ Fin d ⊕ Fin r → Fin p),
    ‖monomial p (Sum.elim (fun i => (s i : E)) (Sum.elim W x)) J‖ * ‖a J‖ ^ p ≤
      ‖∑ I, monomial p (Sum.elim (fun i => (s i : E)) (Sum.elim W x)) I * a I ^ p‖
  hind : ∀ b : Fin r → ℤ, ‖intMonomial x b‖ = 1 → b = 0
  hgauss : ∀ (N : ℕ) (cf : Fin N → κ) (a : Fin N → Fin d → ℕ) (b : Fin N → Fin r → ℕ),
    Function.Injective (fun i => (a i, b i)) →
      ‖∑ i, (cf i : E) * (∏ l, W l ^ a i l) * ∏ l, x l ^ b i l‖ = ⨆ i, ‖(cf i : E)‖ * ‖∏ l, x l ^ b i l‖

variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] (D : GaussPBasisData p E)

namespace GaussPBasisData

noncomputable def evalGenerators (P : MvPolynomial (Fin D.d ⊕ Fin D.r) D.κ) : E := MvPolynomial.aeval (Sum.elim D.W D.x) P

noncomputable def valueMonomial (m : Fin D.d ⊕ Fin D.r →₀ ℕ) : E := ∏ l, D.x l ^ m (Sum.inr l)

theorem evalGenerators_eq_sum (P : MvPolynomial (Fin D.d ⊕ Fin D.r) D.κ) :
    D.evalGenerators P = ∑ m ∈ P.support, ((P.coeff m : D.κ) : E) * (∏ l, D.W l ^ m (Sum.inl l)) * D.valueMonomial m := by
  classical
  rw [evalGenerators, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.prod_sum_type, mul_assoc]
  rfl

theorem exists_norm_sum_eq_valueMonomial (S : Finset (Fin D.d ⊕ Fin D.r →₀ ℕ)) (c : (Fin D.d ⊕ Fin D.r →₀ ℕ) → D.κ)
    (hc : ∀ m ∈ S, c m ≠ 0) (hS : S.Nonempty) :
    ∃ m ∈ S, ‖∑ m ∈ S, ((c m : D.κ) : E) * (∏ l, D.W l ^ m (Sum.inl l)) * D.valueMonomial m‖ = ‖D.valueMonomial m‖ ∧
      ∀ m' ∈ S, ‖D.valueMonomial m'‖ ≤ ‖D.valueMonomial m‖ := by
  classical
  set N := S.card
  let e := S.equivFin
  let mm : Fin N → (Fin D.d ⊕ Fin D.r →₀ ℕ) := fun i => (e.symm i : _)
  have hmm : Function.Injective mm := fun i j h => e.symm.injective (Subtype.ext h)
  have hinj : Function.Injective (fun i => ((fun l => mm i (Sum.inl l)), (fun l => mm i (Sum.inr l)))) := by
    intro i j h
    apply hmm
    simp only [Prod.mk.injEq] at h
    ext l
    cases l with
    | inl l => exact congrFun h.1 l
    | inr l => exact congrFun h.2 l
  have hG := D.hgauss N (fun i => c (mm i)) (fun i l => mm i (Sum.inl l)) (fun i l => mm i (Sum.inr l)) hinj
  have hsum : ∑ m ∈ S, ((c m : D.κ) : E) * (∏ l, D.W l ^ m (Sum.inl l)) * D.valueMonomial m =
      ∑ i, ((c (mm i) : D.κ) : E) * (∏ l, D.W l ^ mm i (Sum.inl l)) * ∏ l, D.x l ^ mm i (Sum.inr l) := by
    rw [← Finset.sum_coe_sort S]
    exact Fintype.sum_equiv e _ _ (fun m => by simp [mm, valueMonomial])
  have hne : Nonempty (Fin N) := ⟨e ⟨_, hS.choose_spec⟩⟩
  have hcf : ∀ i, ‖((c (mm i) : D.κ) : E)‖ = 1 := fun i =>
    D.hκ _ (c (mm i)).2 (fun h => hc _ (e.symm i).2 (Subtype.ext h))
  simp only [hcf, one_mul] at hG
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖∏ l, D.x l ^ mm i (Sum.inr l)‖)
  refine ⟨mm i0, (e.symm i0).2, ?_, ?_⟩
  · rw [hsum, hG, ← hi0]; rfl
  · intro m' hm'
    have : m' = mm (e ⟨m', hm'⟩) := by simp [mm]
    rw [this]
    exact (le_ciSup (f := fun i => ‖∏ l, D.x l ^ mm i (Sum.inr l)‖) (Set.finite_range _).bddAbove _).trans
      (le_of_eq hi0.symm)

theorem exists_norm_evalGenerators_eq_valueMonomial (P : MvPolynomial (Fin D.d ⊕ Fin D.r) D.κ) (hP : P ≠ 0) :
    ∃ m ∈ P.support, ‖D.evalGenerators P‖ = ‖D.valueMonomial m‖ ∧ ∀ m' ∈ P.support, ‖D.valueMonomial m'‖ ≤ ‖D.valueMonomial m‖ := by
  rw [evalGenerators_eq_sum]
  exact D.exists_norm_sum_eq_valueMonomial _ _ (fun m hm => MvPolynomial.mem_support_iff.1 hm) (MvPolynomial.support_nonempty.2 hP)

def groundField : Subfield E := Subfield.closure ((D.κ : Set E) ∪ Set.range D.W)

def generatedField : Subfield E := Subfield.closure ((D.κ : Set E) ∪ Set.range D.W ∪ Set.range D.x)

omit [IsUltrametricDist E] in
theorem valueGenerators_ne_zero (l : Fin D.r) : D.x l ≠ 0 := by
  classical
  intro h0
  obtain ⟨a, -, hu⟩ := D.ht 0
  let J : Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p := fun i =>
    if i = Sum.inr (Sum.inr l) then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  have h1 := hu 0 (by simp [zero_pow hp.out.ne_zero])
  have h2 := hu (fun I => if I = J then 1 else 0) (by
    beta_reduce
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hI : I = J
    · subst hI
      simp only [if_true, one_pow, mul_one]
      refine Finset.prod_eq_zero (i := Sum.inr (Sum.inr l)) (Finset.mem_univ _) ?_
      simp [J, h0]
    · simp [hI, zero_pow hp.out.ne_zero])
  have := congrFun (h2.trans h1.symm) J
  simp at this

omit [IsUltrametricDist E] in
theorem prod_valueGenerators_pow_ne_zero (a : Fin D.r → ℕ) : ∏ l, D.x l ^ a l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (D.valueGenerators_ne_zero l)

omit [IsUltrametricDist E] in
theorem intMonomial_natCast_sub (a b : Fin D.r → ℕ) :
    intMonomial D.x (fun l => (a l : ℤ) - b l) = (∏ l, D.x l ^ a l) / ∏ l, D.x l ^ b l := by
  rw [intMonomial, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [zpow_sub₀ (D.valueGenerators_ne_zero l), zpow_natCast, zpow_natCast]

omit [IsUltrametricDist E] in
theorem eq_of_norm_prod_valueGenerators_pow_eq {a b : Fin D.r → ℕ} (h : ‖∏ l, D.x l ^ a l‖ = ‖∏ l, D.x l ^ b l‖) : a = b := by
  have h1 := D.hind (fun l => (a l : ℤ) - b l) (by
    rw [intMonomial_natCast_sub, norm_div, h, div_self (norm_ne_zero_iff.2 (D.prod_valueGenerators_pow_ne_zero b))])
  funext l
  have := congrFun h1 l
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

theorem norm_add_eq_of_norm_lt {x y : E} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_sub_eq_of_norm_lt {x y : E} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]; exact norm_add_eq_of_norm_lt (by rwa [norm_neg])

omit [IsUltrametricDist E] in
theorem unitGenerators_mem_groundField (l : Fin D.d) : D.W l ∈ D.groundField :=
  Subfield.subset_closure (Or.inr ⟨l, rfl⟩)

omit [IsUltrametricDist E] in
theorem mem_groundField_of_mem_residueSubfield {y : E} (hy : y ∈ D.κ) : y ∈ D.groundField := Subfield.subset_closure (Or.inl hy)

theorem exists_leadingTerm_evalGenerators (P : MvPolynomial (Fin D.d ⊕ Fin D.r) D.κ) (hP : P ≠ 0) :
    ∃ (β : Fin D.r → ℕ) (f : E), f ∈ D.groundField ∧ ‖f‖ = 1 ∧ ‖D.evalGenerators P‖ = ‖∏ l, D.x l ^ β l‖ ∧
      ‖D.evalGenerators P - f * ∏ l, D.x l ^ β l‖ < ‖D.evalGenerators P‖ := by
  classical
  obtain ⟨m0, hm0, hn0, hmax⟩ := D.exists_norm_evalGenerators_eq_valueMonomial P hP
  set β : Fin D.r → ℕ := fun l => m0 (Sum.inr l) with hβ
  set q : (Fin D.d ⊕ Fin D.r →₀ ℕ) → Prop := fun m => ∀ l, m (Sum.inr l) = β l with hq
  set f : E := ∑ m ∈ P.support.filter q, ((P.coeff m : D.κ) : E) * ∏ l, D.W l ^ m (Sum.inl l) with hf
  have hxm : ∀ m, q m → D.valueMonomial m = ∏ l, D.x l ^ β l := fun m hm => by
    simp only [valueMonomial]; exact Finset.prod_congr rfl fun l _ => by rw [hm l]
  set Sr := P.support.filter (fun m => ¬ q m) with hSr
  set rest : E := ∑ m ∈ Sr, ((P.coeff m : D.κ) : E) * (∏ l, D.W l ^ m (Sum.inl l)) * D.valueMonomial m with hrestd
  have hsplit : D.evalGenerators P = f * (∏ l, D.x l ^ β l) + rest := by
    rw [D.evalGenerators_eq_sum P, ← Finset.sum_filter_add_sum_filter_not P.support q, hf, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun m hm => by rw [hxm m (Finset.mem_filter.1 hm).2]
  have hxb : 0 < ‖∏ l, D.x l ^ β l‖ := norm_pos_iff.2 (D.prod_valueGenerators_pow_ne_zero β)
  have hn0' : ‖D.evalGenerators P‖ = ‖∏ l, D.x l ^ β l‖ := by rw [hn0]; rfl
  have hrest : ‖rest‖ < ‖∏ l, D.x l ^ β l‖ := by
    by_cases hSr0 : Sr = ∅
    · rw [hrestd, hSr0, Finset.sum_empty, norm_zero]; exact hxb
    · obtain ⟨m1, hm1, hn1, -⟩ := D.exists_norm_sum_eq_valueMonomial Sr (fun m => P.coeff m)
        (fun m hm => MvPolynomial.mem_support_iff.1 (Finset.mem_filter.1 hm).1) (Finset.nonempty_iff_ne_empty.2 hSr0)
      rw [Finset.mem_filter] at hm1
      rw [hrestd, hn1]
      refine lt_of_le_of_ne ((hmax m1 hm1.1).trans (le_of_eq rfl)) fun heq => hm1.2 ?_
      have := D.eq_of_norm_prod_valueGenerators_pow_eq (a := fun l => m1 (Sum.inr l)) (b := β) heq
      exact fun l => congrFun this l
  refine ⟨β, f, ?_, ?_, hn0', ?_⟩
  · refine Subfield.sum_mem _ fun m _ => Subfield.mul_mem _ (D.mem_groundField_of_mem_residueSubfield (P.coeff m).2) ?_
    exact Subfield.prod_mem _ fun l _ => Subfield.pow_mem _ (D.unitGenerators_mem_groundField l) _
  · have h1 : ‖f * ∏ l, D.x l ^ β l‖ = ‖∏ l, D.x l ^ β l‖ := by
      have : f * ∏ l, D.x l ^ β l = D.evalGenerators P - rest := by rw [hsplit]; ring
      rw [this, norm_sub_eq_of_norm_lt (by rwa [hn0']), hn0']
    rw [norm_mul] at h1
    exact (mul_eq_right₀ hxb.ne').1 h1
  · have : D.evalGenerators P - f * ∏ l, D.x l ^ β l = rest := by rw [hsplit]; ring
    rw [this, hn0']; exact hrest

omit [IsUltrametricDist E] in
theorem closure_residueSubfield_generators_le_range :
    Subring.closure ((D.κ : Set E) ∪ Set.range D.W ∪ Set.range D.x) ≤
      (MvPolynomial.aeval (R := D.κ) (Sum.elim D.W D.x)).range.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro y ((hy | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · exact ⟨MvPolynomial.C ⟨y, hy⟩, by simp; rfl⟩
  · exact ⟨MvPolynomial.X (Sum.inl l), by simp⟩
  · exact ⟨MvPolynomial.X (Sum.inr l), by simp⟩

omit [IsUltrametricDist E] in
theorem closure_residueSubfield_unitGenerators_le_range :
    Subring.closure ((D.κ : Set E) ∪ Set.range D.W) ≤
      (MvPolynomial.aeval (R := D.κ) D.W).range.toSubring := by
  refine Subring.closure_le.2 ?_
  rintro y (hy | ⟨l, rfl⟩)
  · exact ⟨MvPolynomial.C ⟨y, hy⟩, by simp; rfl⟩
  · exact ⟨MvPolynomial.X l, by simp⟩

theorem norm_aeval_unitGenerators (Q : MvPolynomial (Fin D.d) D.κ) (hQ : Q ≠ 0) : ‖MvPolynomial.aeval D.W Q‖ = 1 := by
  classical
  have he : MvPolynomial.aeval D.W Q = D.evalGenerators (MvPolynomial.rename (Sum.inl : Fin D.d → Fin D.d ⊕ Fin D.r) Q) := by
    rw [evalGenerators, MvPolynomial.aeval_rename]; rfl
  have hQ' : MvPolynomial.rename (Sum.inl : Fin D.d → Fin D.d ⊕ Fin D.r) Q ≠ 0 := fun h =>
    hQ (MvPolynomial.rename_injective _ Sum.inl_injective (by rw [h, map_zero]))
  obtain ⟨m, hm, hn, -⟩ := D.exists_norm_evalGenerators_eq_valueMonomial _ hQ'
  rw [MvPolynomial.support_rename_of_injective Sum.inl_injective, Finset.mem_image] at hm
  obtain ⟨m', -, rfl⟩ := hm
  have h0 : ∀ l : Fin D.r, (Finsupp.mapDomain Sum.inl m') (Sum.inr l) = 0 := fun l =>
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha)
  rw [he, hn, valueMonomial]
  simp [h0]

theorem norm_eq_one_of_mem_groundField {f : E} (hf : f ∈ D.groundField) (hf0 : f ≠ 0) : ‖f‖ = 1 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hf
  obtain ⟨P, rfl⟩ := D.closure_residueSubfield_unitGenerators_le_range ha
  obtain ⟨Q, rfl⟩ := D.closure_residueSubfield_unitGenerators_le_range hb
  have e1 : ∀ R, (MvPolynomial.aeval (R := D.κ) D.W).toRingHom R = MvPolynomial.aeval D.W R := fun _ => rfl
  rw [e1, e1] at hf0 ⊢
  have hQ : Q ≠ 0 := by rintro rfl; simp at hf0
  have hP : P ≠ 0 := by rintro rfl; simp at hf0
  rw [norm_div, D.norm_aeval_unitGenerators P hP, D.norm_aeval_unitGenerators Q hQ, div_one]

theorem exists_leadingTerm_of_mem_generatedField {z : E} (hz : z ∈ D.generatedField) (hz0 : z ≠ 0) :
    ∃ (β : Fin D.r → ℤ) (f : E), f ∈ D.groundField ∧ ‖f‖ = 1 ∧ ‖z‖ = ‖intMonomial D.x β‖ ∧ ‖z - f * intMonomial D.x β‖ < ‖z‖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hz
  obtain ⟨P, rfl⟩ := D.closure_residueSubfield_generators_le_range ha
  obtain ⟨Q, rfl⟩ := D.closure_residueSubfield_generators_le_range hb
  have e1 : ∀ R, (MvPolynomial.aeval (R := D.κ) (Sum.elim D.W D.x)).toRingHom R = D.evalGenerators R := fun _ => rfl
  rw [e1, e1] at hz0 ⊢
  have hQ : Q ≠ 0 := by rintro rfl; simp [evalGenerators] at hz0
  have hP : P ≠ 0 := by rintro rfl; simp [evalGenerators] at hz0
  obtain ⟨βa, fa, hfa, hfa1, hna, hla⟩ := D.exists_leadingTerm_evalGenerators P hP
  obtain ⟨βb, fb, hfb, hfb1, hnb, hlb⟩ := D.exists_leadingTerm_evalGenerators Q hQ
  change ‖D.evalGenerators P - _‖ < _ at hla
  change ‖D.evalGenerators Q - _‖ < _ at hlb
  change ‖D.evalGenerators P‖ = _ at hna
  change ‖D.evalGenerators Q‖ = _ at hnb
  set a := D.evalGenerators P
  set b := D.evalGenerators Q
  set xa := ∏ l, D.x l ^ βa l
  set xb := ∏ l, D.x l ^ βb l
  have hxa : xa ≠ 0 := D.prod_valueGenerators_pow_ne_zero βa
  have hxb : xb ≠ 0 := D.prod_valueGenerators_pow_ne_zero βb
  have hfb0 : fb ≠ 0 := by rintro rfl; simp at hfb1
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hnb; exact hxb (norm_eq_zero.1 hnb.symm)
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at hna; exact hxa (norm_eq_zero.1 hna.symm)
  refine ⟨fun l => (βa l : ℤ) - βb l, fa / fb, Subfield.div_mem _ hfa hfb, by rw [norm_div, hfa1, hfb1, div_one],
    ?_, ?_⟩
  · rw [D.intMonomial_natCast_sub, norm_div, norm_div, hna, hnb]
  · rw [D.intMonomial_natCast_sub]
    have : a / b - fa / fb * (xa / xb) = ((a - fa * xa) * (fb * xb) - (b - fb * xb) * (fa * xa)) / (b * (fb * xb)) := by
      field_simp
      ring
    rw [this, norm_div, norm_mul b, norm_mul fb, hfb1, one_mul, ← hnb, norm_div]
    have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb0
    rw [div_lt_div_iff₀ (by positivity) hbpos]
    have h1 : ‖(a - fa * xa) * (fb * xb)‖ < ‖a‖ * ‖b‖ := by
      rw [norm_mul, norm_mul fb, hfb1, one_mul, ← hnb]
      exact mul_lt_mul_of_pos_right hla hbpos
    have h2 : ‖(b - fb * xb) * (fa * xa)‖ < ‖a‖ * ‖b‖ := by
      rw [norm_mul, norm_mul fa, hfa1, one_mul, ← hna, mul_comm ‖a‖]
      exact mul_lt_mul_of_pos_right hlb (norm_pos_iff.2 ha0)
    calc ‖(a - fa * xa) * (fb * xb) - (b - fb * xb) * (fa * xa)‖ * ‖b‖
        ≤ max ‖(a - fa * xa) * (fb * xb)‖ ‖(b - fb * xb) * (fa * xa)‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_right (by
            rw [sub_eq_add_neg, ← norm_neg ((b - fb * xb) * (fa * xa))]
            exact IsUltrametricDist.norm_add_le_max _ _) (norm_nonneg _)
      _ < ‖a‖ * ‖b‖ * ‖b‖ := mul_lt_mul_of_pos_right (max_lt h1 h2) hbpos
      _ = ‖a‖ * (‖b‖ * ‖b‖) := by ring

theorem exists_leadingTerm_of_mem_closure_generatedField {z : E} (hz : z ∈ closure (D.generatedField : Set E)) (hz0 : z ≠ 0) :
    ∃ (β : Fin D.r → ℤ) (f : E), f ∈ D.groundField ∧ ‖f‖ = 1 ∧ ‖z‖ = ‖intMonomial D.x β‖ ∧ ‖z - f * intMonomial D.x β‖ < ‖z‖ := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨y, hyL, hy⟩ := Metric.mem_closure_iff.1 hz ‖z‖ hzp
  rw [dist_eq_norm] at hy
  have hyz : ‖y‖ = ‖z‖ := by
    have : y = z - (z - y) := by ring
    rw [this, norm_sub_eq_of_norm_lt hy]
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hyz; exact hz0 (norm_eq_zero.1 hyz.symm)
  obtain ⟨β, f, hf, hf1, hn, hl⟩ := D.exists_leadingTerm_of_mem_generatedField hyL hy0
  refine ⟨β, f, hf, hf1, hyz ▸ hn, ?_⟩
  have : z - f * intMonomial D.x β = (z - y) + (y - f * intMonomial D.x β) := by ring
  rw [this]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hy (hyz ▸ hl))

end GaussPBasisData
end IntegerMonomialGaussPBasis

namespace IntegerMonomialGaussPBasis
namespace GaussPBasisData
variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] (D : GaussPBasisData p E)

def relativeAlgebraicClosure : Subfield E := (algebraicClosure D.groundField E).toSubfield

theorem mem_relativeAlgebraicClosure_iff {y : E} : y ∈ D.relativeAlgebraicClosure ↔ IsIntegral D.groundField y := by
  rw [relativeAlgebraicClosure, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff, isAlgebraic_iff_isIntegral]

theorem norm_le_one_of_isIntegral {y : E} (hy : IsIntegral D.groundField y) : ‖y‖ ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨g, hm, hg⟩ := hy
  have hc : ∀ i, ‖(algebraMap D.groundField E) (g.coeff i)‖ ≤ 1 := fun i => by
    by_cases h0 : g.coeff i = 0
    · rw [h0, map_zero, norm_zero]; exact zero_le_one
    · exact le_of_eq (D.norm_eq_one_of_mem_groundField (g.coeff i).2 (fun h' => h0 (Subtype.ext h')))
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one, one_mul] at hg
  have hlt : ‖∑ i ∈ Finset.range g.natDegree, (algebraMap D.groundField E) (g.coeff i) * y ^ i‖ < ‖y ^ g.natDegree‖ := by
    have hn : 0 < g.natDegree := by
      rcases Nat.eq_zero_or_pos g.natDegree with h0 | h0
      · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hg; exact absurd hg one_ne_zero
      · exact h0
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖y‖ ^ (g.natDegree - 1)) (by positivity) fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      have hi' : i ≤ g.natDegree - 1 := by have := Finset.mem_range.1 hi; omega
      calc ‖(algebraMap D.groundField E) (g.coeff i)‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ (g.natDegree - 1) :=
            mul_le_mul (hc i) (pow_le_pow_right₀ h.le hi') (by positivity) zero_le_one
        _ = _ := one_mul _
    · rw [norm_pow]
      exact pow_lt_pow_right₀ h (by omega)
  have : ‖y ^ g.natDegree‖ = ‖∑ i ∈ Finset.range g.natDegree, (algebraMap D.groundField E) (g.coeff i) * y ^ i‖ := by
    rw [add_eq_zero_iff_eq_neg.1 hg, norm_neg]
  exact absurd this (ne_of_gt hlt)

theorem norm_eq_one_of_mem_relativeAlgebraicClosure {y : E} (hy : y ∈ D.relativeAlgebraicClosure) (hy0 : y ≠ 0) : ‖y‖ = 1 := by
  have h1 := D.norm_le_one_of_isIntegral (D.mem_relativeAlgebraicClosure_iff.1 hy)
  have h2 := D.norm_le_one_of_isIntegral (D.mem_relativeAlgebraicClosure_iff.1 (D.relativeAlgebraicClosure.inv_mem hy))
  rw [norm_inv] at h2
  have hp0 : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have : 1 ≤ ‖y‖ := by rwa [inv_le_one₀ hp0] at h2
  linarith

theorem groundField_le_relativeAlgebraicClosure : D.groundField ≤ D.relativeAlgebraicClosure := fun y hy => D.mem_relativeAlgebraicClosure_iff.2 (isIntegral_algebraMap (x := (⟨y, hy⟩ : D.groundField)))

theorem mem_relativeAlgebraicClosure_of_pow_mem {y : E} {N : ℕ} (hN : 0 < N) (h : y ^ N ∈ D.relativeAlgebraicClosure) : y ∈ D.relativeAlgebraicClosure :=
  D.mem_relativeAlgebraicClosure_iff.2 (IsIntegral.of_pow hN (D.mem_relativeAlgebraicClosure_iff.1 h))

def groundPBasis : Fin D.es ⊕ Fin D.d → E := Sum.elim (fun i => (D.s i : E)) D.W

omit [IsUltrametricDist E] in
theorem exists_sum_groundPBasis_monomial_of_mem_groundField [CharP E p] {y : E} (hy : y ∈ D.groundField) :
    ∃ c : (Fin D.es ⊕ Fin D.d → Fin p) → E, (∀ I, c I ∈ D.groundField) ∧ y = ∑ I, monomial p D.groundPBasis I * c I ^ p := by
  classical
  have : CharP D.groundField p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff E p, ← map_natCast D.groundField.subtype n, map_eq_zero_iff _ Subtype.val_injective]⟩
  let t : Fin D.es ⊕ Fin D.d → D.groundField :=
    Sum.elim (fun i => ⟨D.s i, D.mem_groundField_of_mem_residueSubfield (D.s i).2⟩) (fun j => ⟨D.W j, D.unitGenerators_mem_groundField j⟩)
  have htE : ∀ i, ((t i : D.groundField) : E) = D.groundPBasis i := fun i => by cases i <;> rfl
  have ht_mem : ∀ i, t i ∈ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pMonomialSubfield p t := fun i => by
    have : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p t (fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩) = t i := by
      simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [← this]; exact Submodule.subset_span ⟨_, rfl⟩
  have hκ : ∀ z : D.κ, (⟨(z : E), D.mem_groundField_of_mem_residueSubfield z.2⟩ : D.groundField) ∈ Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pMonomialSubfield p t := by
    intro z
    obtain ⟨a, ha, -⟩ := D.hs z
    let φ : D.κ →+* D.groundField := Subfield.inclusion (fun y hy => D.mem_groundField_of_mem_residueSubfield hy)
    have hz : (⟨(z : E), D.mem_groundField_of_mem_residueSubfield z.2⟩ : D.groundField) = φ z := rfl
    rw [hz, ha, map_sum]
    refine Subfield.sum_mem _ fun I _ => ?_
    rw [map_mul, map_prod, map_pow]
    refine Subfield.mul_mem _ (Subfield.prod_mem _ fun i _ => ?_) ?_
    · rw [map_pow]; refine Subfield.pow_mem _ ?_ _
      exact ht_mem (Sum.inl i)
    · exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.mem_span_pMonomial_of_mem_frobeniusFieldRange p t (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pow_mem_frobeniusFieldRange p _)
  have hall : D.groundField ≤ (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pMonomialSubfield p t).map D.groundField.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro z (hz | ⟨j, rfl⟩)
    · exact ⟨_, hκ ⟨z, hz⟩, rfl⟩
    · exact ⟨_, ht_mem (Sum.inr j), rfl⟩
  obtain ⟨z, hzV, hzy⟩ := hall hy
  obtain ⟨a, ha⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.mem_span_pMonomial_iff_exists_sum p z).1 hzV
  refine ⟨fun I => (a I : E), fun I => (a I).2, ?_⟩
  rw [← hzy, Subfield.coe_subtype, ha]
  push_cast
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, monomial]
  push_cast
  simp only [htE]

omit [IsUltrametricDist E] in
theorem residuePBasis_ne_zero (i : Fin D.es) : (D.s i : E) ≠ 0 := by
  classical
  intro h0
  have h0' : D.s i = 0 := Subtype.ext h0
  obtain ⟨a, -, hu⟩ := D.hs 0
  let J : Fin D.es → Fin p := fun j => if j = i then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  have h1 := hu 0 (by simp [zero_pow hp.out.ne_zero])
  have h2 := hu (fun I => if I = J then 1 else 0) (by
    beta_reduce
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    by_cases hI : I = J
    · subst hI
      simp only [if_true, one_pow, mul_one]
      refine Finset.prod_eq_zero (i := i) (Finset.mem_univ _) ?_
      simp [J, h0']
    · simp [hI, zero_pow hp.out.ne_zero])
  have := congrFun (h2.trans h1.symm) J
  simp at this

omit [IsUltrametricDist E] in
theorem norm_unitGenerators (l : Fin D.d) : ‖D.W l‖ = 1 := by
  classical
  have h := D.hgauss 1 (fun _ => 1) (fun _ j => if j = l then 1 else 0) (fun _ _ => 0)
    (fun i j _ => Subsingleton.elim i j)
  simp only [Finset.univ_unique, Finset.sum_singleton, OneMemClass.coe_one, one_mul, pow_zero,
    Finset.prod_const_one, mul_one, norm_one, ciSup_const] at h
  rwa [Finset.prod_eq_single l (fun j _ hj => by simp [hj]) (by simp), if_pos rfl, pow_one] at h

omit [IsUltrametricDist E] in
theorem norm_groundPBasis (i : Fin D.es ⊕ Fin D.d) : ‖D.groundPBasis i‖ = 1 := by
  cases i with
  | inl i => exact D.hκ _ (D.s i).2 (D.residuePBasis_ne_zero i)
  | inr j => exact D.norm_unitGenerators j

omit [IsUltrametricDist E] in
theorem norm_monomial_groundPBasis (I : Fin D.es ⊕ Fin D.d → Fin p) : ‖monomial p D.groundPBasis I‖ = 1 := by
  simp [monomial, norm_prod, D.norm_groundPBasis]

def pBasis : Fin D.es ⊕ Fin D.d ⊕ Fin D.r → E := Sum.elim (fun i => (D.s i : E)) (Sum.elim D.W D.x)

def extendExponent (I : Fin D.es ⊕ Fin D.d → Fin p) : Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p :=
  Sum.elim (fun i => I (Sum.inl i)) (Sum.elim (fun j => I (Sum.inr j)) (fun _ => ⟨0, hp.out.pos⟩))

omit [IsUltrametricDist E] in
theorem extendExponent_injective : Function.Injective (D.extendExponent (p := p)) := by
  intro I J h
  funext i
  cases i with
  | inl i => exact congrFun h (Sum.inl i)
  | inr j => exact congrFun h (Sum.inr (Sum.inl j))

omit [IsUltrametricDist E] in
theorem monomial_pBasis_extendExponent (I : Fin D.es ⊕ Fin D.d → Fin p) : monomial p D.pBasis (D.extendExponent I) = monomial p D.groundPBasis I := by
  simp only [monomial, Fintype.prod_sum_type, pBasis, groundPBasis, extendExponent, Sum.elim_inl, Sum.elim_inr, pow_zero,
    Finset.prod_const_one, mul_one]

omit [IsUltrametricDist E] in
theorem exists_sum_pBasis_monomial_of_mem_groundField [CharP E p] {y : E} (hy : y ∈ D.groundField) :
    ∃ c : (Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p) → E, (∀ J, c J ∈ D.groundField) ∧
      (∀ J, J ∉ Set.range (D.extendExponent (p := p)) → c J = 0) ∧ y = ∑ J, monomial p D.pBasis J * c J ^ p := by
  classical
  obtain ⟨c, hc, hy⟩ := D.exists_sum_groundPBasis_monomial_of_mem_groundField hy
  let c' : (Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p) → E := fun J =>
    if h : ∃ I, D.extendExponent I = J then c h.choose else 0
  have hc'e : ∀ I, c' (D.extendExponent I) = c I := fun I => by
    have h : ∃ I', D.extendExponent I' = D.extendExponent I := ⟨I, rfl⟩
    simp only [c', dif_pos h, D.extendExponent_injective h.choose_spec]
  refine ⟨c', fun J => ?_, fun J hJ => ?_, ?_⟩
  · simp only [c']; split_ifs with h
    · exact hc _
    · exact D.groundField.zero_mem
  · simp only [c']; rw [dif_neg (fun h => hJ (by obtain ⟨I, hI⟩ := h; exact ⟨I, hI⟩))]
  · rw [hy]
    refine Fintype.sum_of_injective D.extendExponent D.extendExponent_injective _ _ (fun J hJ => ?_) (fun I => ?_)
    · simp only [c']; rw [dif_neg (fun h => hJ (by obtain ⟨I, hI⟩ := h; exact ⟨I, hI⟩)),
        zero_pow hp.out.ne_zero, mul_zero]
    · rw [D.monomial_pBasis_extendExponent, hc'e]

omit [IsUltrametricDist E] in
theorem eq_of_norm_intMonomial_eq {a b : Fin D.r → ℤ} (h : ‖intMonomial D.x a‖ = ‖intMonomial D.x b‖) : a = b := by
  have hb : intMonomial D.x b ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (D.valueGenerators_ne_zero l)
  have h1 : intMonomial D.x (a - b) = intMonomial D.x a / intMonomial D.x b := by
    rw [intMonomial, intMonomial, intMonomial, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun l _ => by rw [Pi.sub_apply, zpow_sub₀ (D.valueGenerators_ne_zero l)]
  have := D.hind (a - b) (by rw [h1, norm_div, h, div_self (norm_ne_zero_iff.2 hb)])
  exact sub_eq_zero.1 this

def IsSmallMonicAt (u : E) (g : E[X]) : Prop := g.Monic ∧ (∀ i, g.coeff i ∈ D.groundField) ∧ ‖g.eval u‖ < 1

theorem exists_isSmallMonicAt (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) [FiniteDimensional B E]
    {u : E} (hu : ‖u‖ = 1) : ∃ g, D.IsSmallMonicAt u g := by
  classical
  set n := Module.finrank B E
  have hnli : ¬ LinearIndependent B (fun i : Fin (n + 1) => u ^ (i : ℕ)) := fun h => by
    have := h.fintype_card_le_finrank; simp at this; exact lt_irrefl _ this
  obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.1 hnli
  set c : Fin (n + 1) → E := fun i => (g i : E) with hcdef
  have hcsum : ∑ i, c i * u ^ (i : ℕ) = 0 := by
    rw [← hg]; exact Finset.sum_congr rfl fun i _ => rfl
  have hcB : ∀ i, c i ∈ closure (D.generatedField : Set E) := fun i => hB ▸ (g i).2
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
  set M := ‖c i0‖ with hM
  have hc1 : c i1 ≠ 0 := fun h => hi1 (Subtype.ext h)
  have hMpos : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 hc1) (hi0 i1 (Finset.mem_univ _))
  have hc0 : c i0 ≠ 0 := norm_pos_iff.1 hMpos
  obtain ⟨β0, f0, -, -, hn0, -⟩ := D.exists_leadingTerm_of_mem_closure_generatedField (hcB i0) hc0
  set Xm := intMonomial D.x β0 with hX
  have hXM : ‖Xm‖ = M := hn0.symm
  have hf : ∀ i, ∃ fi ∈ D.groundField, ‖c i - fi * Xm‖ < M := by
    intro i
    by_cases htop : ‖c i‖ = M
    · have hci : c i ≠ 0 := fun h => by rw [h, norm_zero] at htop; exact hMpos.ne htop
      obtain ⟨βi, fi, hfi, -, hni, hli⟩ := D.exists_leadingTerm_of_mem_closure_generatedField (hcB i) hci
      have : βi = β0 := D.eq_of_norm_intMonomial_eq (by rw [← hni, htop, ← hXM])
      subst this
      exact ⟨fi, hfi, htop ▸ hli⟩
    · exact ⟨0, D.groundField.zero_mem, by
        rw [zero_mul, sub_zero]; exact lt_of_le_of_ne (hi0 i (Finset.mem_univ _)) htop⟩
  choose f hfK hfc using hf
  have hui : ∀ i : ℕ, ‖u ^ i‖ = 1 := fun i => by rw [norm_pow, hu, one_pow]
  set G : E[X] := ∑ i : Fin (n + 1), C (f i) * X ^ (i : ℕ) with hG
  have hGeval : G.eval u = ∑ i, f i * u ^ (i : ℕ) := by simp [hG, eval_finsetSum]
  have hGcoeff : ∀ k, G.coeff k = ∑ i : Fin (n + 1), if k = (i : ℕ) then f i else 0 := fun k => by
    simp [hG, finsetSum_coeff, coeff_C_mul_X_pow]
  have hsmall : ‖G.eval u‖ < 1 := by
    have he : Xm * G.eval u = ∑ i, (f i * Xm - c i) * u ^ (i : ℕ) := by
      rw [hGeval, Finset.mul_sum]
      have : ∑ i, (f i * Xm - c i) * u ^ (i : ℕ) = ∑ i, Xm * (f i * u ^ (i : ℕ)) - ∑ i, c i * u ^ (i : ℕ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hcsum, sub_zero]
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(f i * Xm - c i) * u ^ (i : ℕ)‖)
      ⟨i0, Finset.mem_univ _⟩
    have hle : ‖Xm * G.eval u‖ ≤ ‖(f j * Xm - c j) * u ^ (j : ℕ)‖ := by
      rw [he]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
        fun i _ => hj i (Finset.mem_univ _)
    have hlt : ‖(f j * Xm - c j) * u ^ (j : ℕ)‖ < M := by
      rw [norm_mul, hui, mul_one, norm_sub_rev]; exact hfc j
    have := lt_of_le_of_lt hle hlt
    rw [norm_mul, hXM] at this
    exact (mul_lt_iff_lt_one_right hMpos).1 this
  have hf0 : f i0 ≠ 0 := fun h => by
    have := hfc i0; rw [h, zero_mul, sub_zero] at this; exact lt_irrefl _ this
  have hGne : G ≠ 0 := fun h => hf0 (by
    have := hGcoeff i0; rw [h, coeff_zero] at this
    rw [this, Finset.sum_eq_single i0 (fun j _ hj => if_neg (fun h' => hj (Fin.ext h'.symm))) (by simp),
      if_pos rfl])
  have hcoefK : ∀ k, G.coeff k ∈ D.groundField := fun k => by
    rw [hGcoeff]; exact Subfield.sum_mem _ fun i _ => by split_ifs; exacts [hfK i, D.groundField.zero_mem]
  set l := G.leadingCoeff with hl
  have hl0 : l ≠ 0 := leadingCoeff_ne_zero.2 hGne
  have hlK : l ∈ D.groundField := hcoefK _
  have hl1 : ‖l‖ = 1 := D.norm_eq_one_of_mem_groundField hlK hl0
  refine ⟨G * C l⁻¹, monic_mul_leadingCoeff_inv hGne, fun k => ?_, ?_⟩
  · rw [coeff_mul_C]; exact Subfield.mul_mem _ (hcoefK k) (Subfield.inv_mem _ hlK)
  · rw [eval_mul, eval_C, norm_mul, norm_inv, hl1, inv_one, mul_one]; exact hsmall

theorem isSmallMonicAt_mul_inv_leadingCoeff {u : E} (G : E[X]) (hG : G ≠ 0) (hK : ∀ i, G.coeff i ∈ D.groundField) (hs : ‖G.eval u‖ < 1) :
    D.IsSmallMonicAt u (G * C G.leadingCoeff⁻¹) ∧ (G * C G.leadingCoeff⁻¹).natDegree = G.natDegree := by
  have hl0 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  have hl1 : ‖G.leadingCoeff‖ = 1 := D.norm_eq_one_of_mem_groundField (hK _) hl0
  refine ⟨⟨monic_mul_leadingCoeff_inv hG, fun k => ?_, ?_⟩, natDegree_mul_C (inv_ne_zero hl0)⟩
  · rw [coeff_mul_C]; exact Subfield.mul_mem _ (hK k) (Subfield.inv_mem _ (hK _))
  · rw [eval_mul, eval_C, norm_mul, norm_inv, hl1, inv_one, mul_one]; exact hs

theorem norm_coeff_le_one {g : E[X]} (hK : ∀ i, g.coeff i ∈ D.groundField) (i : ℕ) : ‖g.coeff i‖ ≤ 1 := by
  by_cases h0 : g.coeff i = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · exact le_of_eq (D.norm_eq_one_of_mem_groundField (hK i) h0)

theorem norm_eval_le_one {g : E[X]} (hK : ∀ i, g.coeff i ∈ D.groundField) {u : E} (hu : ‖u‖ = 1) : ‖g.eval u‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow, hu, one_pow, mul_one]; exact D.norm_coeff_le_one hK i

theorem norm_eval_derivative_eq_one [CharP E p] {u : E} (hu : ‖u‖ = 1) {g : E[X]} (hg : D.IsSmallMonicAt u g)
    (hmin : ∀ g', D.IsSmallMonicAt u g' → g.natDegree ≤ g'.natDegree) : ‖(derivative g).eval u‖ = 1 := by
  classical
  obtain ⟨hgm, hgK, hgs⟩ := hg
  have hm0 : g.natDegree ≠ 0 := fun h => by
    have hc := hgm.coeff_natDegree
    rw [h] at hc
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, eval_C, norm_one] at hgs; exact lt_irrefl _ hgs
  have hdK : ∀ i, (derivative g).coeff i ∈ D.groundField := fun i => by
    rw [coeff_derivative]
    exact Subfield.mul_mem _ (hgK _) (by
      have : ((i : E) + 1) = ((i + 1 : ℕ) : E) := by push_cast; ring
      rw [this]; exact natCast_mem D.groundField (i + 1))
  refine le_antisymm (D.norm_eval_le_one hdK hu) (not_lt.1 fun hlt => ?_)
  by_cases hd0 : derivative g = 0
  · set h := contract p g with hh
    have hexp : expand E p h = g := expand_contract p hd0 hp.out.ne_zero
    have hhK : ∀ j, h.coeff j ∈ D.groundField := fun j => by rw [hh, coeff_contract hp.out.ne_zero]; exact hgK _
    have hdeg : g.natDegree = h.natDegree * p := by rw [← hexp, natDegree_expand]
    have hh1 : h.coeff h.natDegree = 1 := by
      have := hgm.coeff_natDegree
      rw [hdeg, ← hexp, coeff_expand_mul hp.out.pos] at this
      exact this
    choose c hcK hc0 hcsum using fun j => D.exists_sum_pBasis_monomial_of_mem_groundField (hhK j)
    set n := h.natDegree
    let G : (Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p) → E[X] := fun J =>
      ∑ j ∈ Finset.range (n + 1), C (c j J) * X ^ j
    have hGe : ∀ J, (G J).eval u = ∑ j ∈ Finset.range (n + 1), c j J * u ^ j := fun J => by
      simp [G, eval_finsetSum]
    have hgu : g.eval u = ∑ J, monomial p D.pBasis J * ((G J).eval u) ^ p := by
      rw [← hexp, expand_eval, eval_eq_sum_range]
      simp_rw [hGe, sum_pow_char, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcsum j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j p]; ring
    obtain ⟨J, hJ⟩ : ∃ J, c n J ≠ 0 := by
      by_contra hall; push Not at hall
      have := hcsum n
      rw [hh1] at this
      simp [hall, zero_pow hp.out.ne_zero] at this
    have hJr : J ∈ Set.range (D.extendExponent (p := p)) := by
      by_contra hJr; exact hJ (hc0 n J hJr)
    obtain ⟨I, rfl⟩ := hJr
    have hor := D.horth (fun J => (G J).eval u) (D.extendExponent I)
    have htt : Sum.elim (fun i => (D.s i : E)) (Sum.elim D.W D.x) = D.pBasis := rfl
    rw [htt, ← hgu, D.monomial_pBasis_extendExponent, D.norm_monomial_groundPBasis, one_mul] at hor
    have hGs : ‖(G (D.extendExponent I)).eval u‖ < 1 := by
      by_contra hge; push Not at hge
      have : (1 : ℝ) ≤ ‖(G (D.extendExponent I)).eval u‖ ^ p := one_le_pow₀ hge
      linarith
    have hGK : ∀ k, (G (D.extendExponent I)).coeff k ∈ D.groundField := fun k => by
      simp only [G, finsetSum_coeff, coeff_C_mul_X_pow]
      exact Subfield.sum_mem _ fun j _ => by split_ifs; exacts [hcK _ _, D.groundField.zero_mem]
    have hGc : (G (D.extendExponent I)).coeff n = c n (D.extendExponent I) := by
      simp only [G, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single n (fun j _ hj => if_neg (Ne.symm hj)) (by simp), if_pos rfl]
    have hGne : G (D.extendExponent I) ≠ 0 := fun h0 => hJ (by rw [← hGc, h0, coeff_zero])
    have hGdeg : (G (D.extendExponent I)).natDegree ≤ n := by
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    obtain ⟨hsm, hdg⟩ := D.isSmallMonicAt_mul_inv_leadingCoeff _ hGne hGK hGs
    have := hmin _ hsm
    rw [hdg, hdeg] at this
    have hn0 : n ≠ 0 := fun h0 => hm0 (by rw [hdeg, h0, zero_mul])
    have : n * p ≤ n := this.trans hGdeg
    have : n * 2 ≤ n * p := Nat.mul_le_mul_left _ hp.out.two_le
    omega
  · obtain ⟨hsm, hdg⟩ := D.isSmallMonicAt_mul_inv_leadingCoeff _ hd0 hdK hlt
    have := hmin _ hsm
    rw [hdg] at this
    exact absurd this (not_le.2 (natDegree_derivative_lt hm0))

theorem exists_mem_relativeAlgebraicClosure_norm_sub_lt_one [CompleteSpace E] [CharP E p] (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E))
    [FiniteDimensional B E] {u : E} (hu : ‖u‖ = 1) : ∃ θ ∈ D.relativeAlgebraicClosure, ‖u - θ‖ < 1 := by
  classical
  have hex : ∃ m, ∃ g, D.IsSmallMonicAt u g ∧ g.natDegree = m := by
    obtain ⟨g, hg⟩ := D.exists_isSmallMonicAt B hB hu; exact ⟨_, g, hg, rfl⟩
  obtain ⟨g, hg, hgm⟩ := Nat.find_spec hex
  have hmin : ∀ g', D.IsSmallMonicAt u g' → g.natDegree ≤ g'.natDegree := fun g' hg' => by
    rw [hgm]; exact Nat.find_min' hex ⟨g', hg', rfl⟩
  have hd := D.norm_eval_derivative_eq_one hu hg hmin
  obtain ⟨hmo, hK, hs⟩ := hg
  obtain ⟨b, -, hb0, hba, -, -⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_root_of_norm_eval_lt_sq (⊤ : Subfield E) (by simp) g (D.norm_coeff_le_one hK)
    (fun _ => trivial) u hu.le trivial (by rw [hd, one_pow]; exact hs)
  refine ⟨b, D.mem_relativeAlgebraicClosure_iff.2 ?_, by rw [norm_sub_rev]; rwa [hd] at hba⟩
  have hl : g ∈ Polynomial.lifts (algebraMap D.groundField E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hK n⟩, rfl⟩
  obtain ⟨g0, hg0, -, hm0⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hmo
  exact ⟨g0, hm0, by rw [← Polynomial.eval_map, hg0]; exact hb0⟩

end GaussPBasisData
end IntegerMonomialGaussPBasis

namespace IntegerMonomialGaussPBasis
namespace GaussPBasisData
variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E] (D : GaussPBasisData p E)

noncomputable def valueGroup (E : Type u) [NormedField E] : AddSubgroup ℝ where
  carrier := {t | ∃ e : E, e ≠ 0 ∧ Real.log ‖e‖ = t}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, by
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [norm_inv, Real.log_inv]⟩

omit [IsUltrametricDist E] in
theorem log_norm_mem_valueGroup {e : E} (he : e ≠ 0) : Real.log ‖e‖ ∈ valueGroup E := ⟨e, he, rfl⟩

noncomputable def logNormMonomial : (Fin D.r → ℤ) →+ ℝ where
  toFun b := ∑ l, (b l : ℝ) * Real.log ‖D.x l‖
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

omit [IsUltrametricDist E] in
theorem log_norm_intMonomial_eq_logNormMonomial (b : Fin D.r → ℤ) : Real.log ‖intMonomial D.x b‖ = D.logNormMonomial b := by
  simp only [intMonomial, norm_prod, norm_zpow, logNormMonomial, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Real.log_prod (fun l _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (D.valueGenerators_ne_zero l)))]
  exact Finset.sum_congr rfl fun l _ => Real.log_zpow _ _

omit [IsUltrametricDist E] in
theorem intMonomial_valueGenerators_ne_zero (b : Fin D.r → ℤ) : intMonomial D.x b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (D.valueGenerators_ne_zero l)

omit [IsUltrametricDist E] in
theorem logNormMonomial_injective : Function.Injective D.logNormMonomial := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  apply D.hind b
  rw [← D.log_norm_intMonomial_eq_logNormMonomial] at hb
  rcases Real.log_eq_zero.1 hb with h | h | h
  · exact absurd (norm_eq_zero.1 h) (D.intMonomial_valueGenerators_ne_zero b)
  · exact h
  · linarith [norm_nonneg (intMonomial D.x b)]

noncomputable def generatedValueGroup : AddSubgroup ℝ := D.logNormMonomial.range

theorem log_norm_mem_generatedValueGroup_of_mem_closure {z : E} (hz : z ∈ closure (D.generatedField : Set E)) (hz0 : z ≠ 0) : Real.log ‖z‖ ∈ D.generatedValueGroup := by
  obtain ⟨β, -, -, -, hn, -⟩ := D.exists_leadingTerm_of_mem_closure_generatedField hz hz0
  exact ⟨β, by rw [← D.log_norm_intMonomial_eq_logNormMonomial, hn]⟩

theorem norm_sum_eq_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → E) {i0 : ι} (hi0 : i0 ∈ s)
    (h : ∀ i ∈ s, i ≠ i0 → ‖f i‖ < ‖f i0‖) : ‖∑ i ∈ s, f i‖ = ‖f i0‖ := by
  classical
  rw [← Finset.add_sum_erase s f hi0]
  rcases (s.erase i0).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  · refine norm_add_eq_of_norm_lt ?_
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (s.erase i0) (fun i => ‖f i‖) hne
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hjmax) ?_
    exact h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

theorem log_norm_mem_generatedValueGroup (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) {b : E} (hb : b ∈ B) (hb0 : b ≠ 0) :
    Real.log ‖b‖ ∈ D.generatedValueGroup := D.log_norm_mem_generatedValueGroup_of_mem_closure (hB ▸ hb) hb0

theorem linearIndependent_of_distinct_value_classes (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) {m : ℕ} (e : Fin m → E)
    (he : ∀ i, e i ≠ 0) (hcl : ∀ i j, Real.log ‖e i‖ - Real.log ‖e j‖ ∈ D.generatedValueGroup → i = j) :
    LinearIndependent B e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne; push Not at hne
  set s := Finset.univ.filter (fun i => g i ≠ 0)
  have hsne : s.Nonempty := by obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i0, hi0s, hi0⟩ := Finset.exists_max_image s (fun i => ‖(g i : E) * e i‖) hsne
  have hg0 : ∀ i ∈ s, (g i : E) ≠ 0 := fun i hi h => (Finset.mem_filter.1 hi).2 (Subtype.ext h)
  have hsum : ∑ i ∈ s, (g i : E) * e i = 0 := by
    have : ∑ i ∈ s, (g i : E) * e i = ∑ i, g i • e i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have : g i = 0 := by simpa [s] using hi
      rw [this]; simp
    rw [this, hg]
  have hstrict : ∀ i ∈ s, i ≠ i0 → ‖(g i : E) * e i‖ < ‖(g i0 : E) * e i0‖ := by
    intro i hi hii
    refine lt_of_le_of_ne (hi0 i hi) fun heq => hii (hcl i i0 ?_)
    rw [norm_mul, norm_mul] at heq
    have hpos : ∀ j ∈ s, 0 < ‖(g j : E)‖ := fun j hj => norm_pos_iff.2 (hg0 j hj)
    have h1 := congrArg Real.log heq
    rw [Real.log_mul (hpos i hi).ne' (norm_ne_zero_iff.2 (he i)),
      Real.log_mul (hpos i0 hi0s).ne' (norm_ne_zero_iff.2 (he i0))] at h1
    have : Real.log ‖e i‖ - Real.log ‖e i0‖ = Real.log ‖(g i0 : E)‖ - Real.log ‖(g i : E)‖ := by linarith
    rw [this]
    exact D.generatedValueGroup.sub_mem (D.log_norm_mem_generatedValueGroup B hB (g i0).2 (hg0 i0 hi0s)) (D.log_norm_mem_generatedValueGroup B hB (g i).2 (hg0 i hi))
  have := norm_sum_eq_of_forall_lt s _ hi0s hstrict
  rw [hsum, norm_zero, norm_mul] at this
  exact (mul_ne_zero (norm_ne_zero_iff.2 (hg0 i0 hi0s)) (norm_ne_zero_iff.2 (he i0))) this.symm

abbrev ValueGroupQuotient : Type := valueGroup E ⧸ D.generatedValueGroup.addSubgroupOf (valueGroup E)

theorem finite_valueGroupQuotient (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) [FiniteDimensional B E] :
    Finite D.ValueGroupQuotient := by
  classical
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  set n := Module.finrank B E
  let f : Fin (n + 1) ↪ D.ValueGroupQuotient := (Fin.valEmbedding).trans (Infinite.natEmbedding D.ValueGroupQuotient)
  have hrep : ∀ i, ∃ (e : E) (he : e ≠ 0), QuotientAddGroup.mk (⟨Real.log ‖e‖, log_norm_mem_valueGroup he⟩ : valueGroup E) = f i := by
    intro i
    obtain ⟨⟨t, e, he, rfl⟩, hq⟩ := QuotientAddGroup.mk_surjective (f i)
    exact ⟨e, he, hq⟩
  choose e he hq using hrep
  have hli := D.linearIndependent_of_distinct_value_classes B hB e he fun i j hij => f.injective (by
    rw [← hq i, ← hq j, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have : -Real.log ‖e i‖ + Real.log ‖e j‖ = -(Real.log ‖e i‖ - Real.log ‖e j‖) := by ring
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [this]; exact D.generatedValueGroup.neg_mem hij)
  have := hli.fintype_card_le_finrank
  simp at this
  exact lt_irrefl _ this

omit [IsUltrametricDist E] in
theorem norm_monomial_pBasis (J : Fin D.es ⊕ Fin D.d ⊕ Fin D.r → Fin p) :
    ‖monomial p D.pBasis J‖ = ‖intMonomial D.x (fun l => ((J (Sum.inr (Sum.inr l)) : ℕ) : ℤ))‖ := by
  simp only [monomial, pBasis, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, norm_mul, norm_prod, norm_pow, intMonomial,
    norm_zpow, zpow_natCast]
  have h1 : ∀ i, ‖(D.s i : E)‖ = 1 := fun i => D.hκ _ (D.s i).2 (D.residuePBasis_ne_zero i)
  simp [h1, D.norm_unitGenerators]

theorem exists_log_norm_eq_logNormMonomial_add_mul {e : E} (he : e ≠ 0) : ∃ a : E, a ≠ 0 ∧ ∃ β : Fin D.r → ℤ,
    Real.log ‖e‖ = D.logNormMonomial β + p * Real.log ‖a‖ := by
  classical
  obtain ⟨a, ha, -⟩ := D.ht e
  have htt : Sum.elim (fun i => (D.s i : E)) (Sum.elim D.W D.x) = D.pBasis := rfl
  rw [htt] at ha
  replace ha : e = ∑ I, monomial p D.pBasis I * a I ^ p := ha
  obtain ⟨J, -, hJ⟩ := Finset.exists_max_image Finset.univ (fun I => ‖monomial p D.pBasis I * a I ^ p‖)
    ⟨0, Finset.mem_univ _⟩
  have hle : ‖e‖ ≤ ‖monomial p D.pBasis J * a J ^ p‖ := by
    conv_lhs => rw [ha]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hJ
  have hge := D.horth a J
  rw [htt] at hge
  rw [← ha] at hge
  have heq : ‖e‖ = ‖monomial p D.pBasis J‖ * ‖a J‖ ^ p := by
    rw [norm_mul, norm_pow] at hle; exact le_antisymm hle hge
  have ha0 : a J ≠ 0 := fun h => by
    rw [h, norm_zero, zero_pow hp.out.ne_zero, mul_zero] at heq; exact he (norm_eq_zero.1 heq)
  refine ⟨a J, ha0, fun l => ((J (Sum.inr (Sum.inr l)) : ℕ) : ℤ), ?_⟩
  rw [heq, D.norm_monomial_pBasis, Real.log_mul (norm_ne_zero_iff.2 (D.intMonomial_valueGenerators_ne_zero _))
    (pow_ne_zero _ (norm_ne_zero_iff.2 ha0)), Real.log_pow, D.log_norm_intMonomial_eq_logNormMonomial]

theorem exists_coprime_mul_mem_generatedValueGroup (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) [FiniteDimensional B E] :
    ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ ∀ t ∈ valueGroup E, (N : ℝ) * t ∈ D.generatedValueGroup := by
  classical
  have := D.finite_valueGroupQuotient B hB
  set N := Nat.card D.ValueGroupQuotient
  have hsurj : Function.Surjective (fun g : D.ValueGroupQuotient => p • g) := by
    intro g
    obtain ⟨⟨t, e, he, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨a, ha, β, hβ⟩ := D.exists_log_norm_eq_logNormMonomial_add_mul he
    refine ⟨QuotientAddGroup.mk (⟨Real.log ‖a‖, log_norm_mem_valueGroup ha⟩ : valueGroup E), ?_⟩
    simp only
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_nsmul, nsmul_eq_mul]
    rw [hβ]
    have : -(↑p * Real.log ‖a‖) + (D.logNormMonomial β + ↑p * Real.log ‖a‖) = D.logNormMonomial β := by ring
    rw [this]; exact ⟨β, rfl⟩
  have hinj := Finite.injective_iff_surjective.2 hsurj
  refine ⟨N, Nat.card_pos, fun hpN => ?_, fun t ht => ?_⟩
  · obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := D.ValueGroupQuotient) p hpN
    have h1 : addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero g
    rw [hg] at h1
    have : g = 0 := hinj (h1.trans (smul_zero p).symm)
    rw [this, addOrderOf_zero] at hg
    exact hp.out.one_lt.ne' hg.symm
  · have h0 := card_nsmul_eq_zero' (G := D.ValueGroupQuotient) (x := QuotientAddGroup.mk (⟨t, ht⟩ : valueGroup E))
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    simpa [nsmul_eq_mul] using h0

omit [IsUltrametricDist E] in
theorem log_norm_intMonomial_eq_sum {m : ℕ} (z : Fin m → E) (hz : ∀ j, z j ≠ 0) (c : Fin m → ℤ) :
    Real.log ‖intMonomial z c‖ = ∑ j, (c j : ℝ) * Real.log ‖z j‖ := by
  simp only [intMonomial, norm_prod, norm_zpow]
  rw [Real.log_prod (fun j _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hz j)))]
  exact Finset.sum_congr rfl fun j _ => Real.log_zpow _ _

omit [IsUltrametricDist E] in
theorem intMonomial_ne_zero_of_forall_ne_zero {m : ℕ} (z : Fin m → E) (hz : ∀ j, z j ≠ 0) (c : Fin m → ℤ) : intMonomial z c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hz j)

theorem exists_valueGroup_basis (B : Subfield E) (hB : (B : Set E) = closure (D.generatedField : Set E)) [FiniteDimensional B E] :
    ∃ (r' : ℕ) (z : Fin r' → E) (N : ℕ), (∀ j, z j ≠ 0) ∧ 0 < N ∧ ¬ p ∣ N ∧
      (∀ c : Fin r' → ℤ, ‖intMonomial z c‖ = 1 → c = 0) ∧ (∀ e : E, e ≠ 0 → ∃ c : Fin r' → ℤ, ‖e‖ = ‖intMonomial z c‖) ∧
      (∀ j, ∃ β : Fin D.r → ℤ, ‖z j‖ ^ N = ‖intMonomial D.x β‖) := by
  classical
  obtain ⟨N, hN0, hpN, hNU⟩ := D.exists_coprime_mul_mem_generatedValueGroup B hB
  let ψ' := AddMonoidHom.ofInjective D.logNormMonomial_injective
  let m : valueGroup E →+ D.generatedValueGroup :=
    { toFun := fun v => ⟨(N : ℝ) * v, hNU v v.2⟩
      map_zero' := by ext; simp
      map_add' := fun v w => by ext; simp [mul_add] }
  let φ : valueGroup E →+ (Fin D.r → ℤ) := ψ'.symm.toAddMonoidHom.comp m
  have hφ : ∀ v : valueGroup E, D.logNormMonomial (φ v) = (N : ℝ) * v := fun v => by
    have h1 : ((ψ' (φ v) : D.logNormMonomial.range) : ℝ) = D.logNormMonomial (φ v) := AddMonoidHom.ofInjective_apply _
    rw [← h1]
    have h2 : ψ' (φ v) = m v := ψ'.apply_symm_apply (m v)
    rw [h2]; rfl
  have hφinj : Function.Injective φ := fun v w h => by
    have := congrArg D.logNormMonomial h
    rw [hφ, hφ] at this
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hN0.ne') this)
  let S : Submodule ℤ (Fin D.r → ℤ) := (φ.range).toIntSubmodule
  obtain ⟨r', b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.r)) S
  have hbS : ∀ j, ∃ v : valueGroup E, φ v = (b j : Fin D.r → ℤ) := fun j => (b j).2
  choose v hv using hbS
  have hz : ∀ j, ∃ e : E, e ≠ 0 ∧ Real.log ‖e‖ = (v j : ℝ) := fun j => (v j).2
  choose z hz0 hzv using hz
  have hφsum : ∀ c : Fin r' → ℤ, φ (∑ j, c j • v j) = ∑ j, c j • (b j : Fin D.r → ℤ) := fun c => by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, hv]
  have hlogz : ∀ c : Fin r' → ℤ, Real.log ‖intMonomial z c‖ = ((∑ j, c j • v j : valueGroup E) : ℝ) := fun c => by
    rw [log_norm_intMonomial_eq_sum z hz0, AddSubgroup.val_finsetSum]
    exact Finset.sum_congr rfl fun j _ => by rw [AddSubgroup.coe_zsmul, zsmul_eq_mul, hzv]
  refine ⟨r', z, N, hz0, hN0, hpN, fun c hc => ?_, fun e he => ?_, fun j => ?_⟩
  · have h1 : (∑ j, c j • v j : valueGroup E) = 0 := by
      apply Subtype.ext
      rw [← hlogz, hc, Real.log_one]; rfl
    have h2 : ∑ j, c j • b j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [← hφsum, h1, map_zero]; rfl
    exact funext fun j => (Fintype.linearIndependent_iff.1 b.linearIndependent c h2 j)
  · have hvS : φ ⟨Real.log ‖e‖, log_norm_mem_valueGroup he⟩ ∈ S := ⟨_, rfl⟩
    set w : S := ⟨_, hvS⟩
    have hw := b.sum_repr w
    refine ⟨fun j => b.repr w j, ?_⟩
    have h3 : φ ⟨Real.log ‖e‖, log_norm_mem_valueGroup he⟩ = φ (∑ j, (b.repr w j) • v j) := by
      rw [hφsum]
      have := congrArg Subtype.val hw
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    have h4 := congrArg Subtype.val (hφinj h3)
    simp only at h4
    rw [← hlogz] at h4
    exact Real.log_injOn_pos (norm_pos_iff.2 he) (norm_pos_iff.2 (intMonomial_ne_zero_of_forall_ne_zero z hz0 _)) h4
  · refine ⟨φ (v j), ?_⟩
    apply Real.log_injOn_pos (pow_pos (norm_pos_iff.2 (hz0 j)) N) (norm_pos_iff.2 (D.intMonomial_valueGenerators_ne_zero _))
    change Real.log (‖z j‖ ^ N) = Real.log ‖intMonomial D.x (φ (v j))‖
    rw [Real.log_pow, D.log_norm_intMonomial_eq_logNormMonomial, hφ, hzv]

end GaussPBasisData
end IntegerMonomialGaussPBasis

section
namespace IntegerMonomialGaussPBasis
variable {p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [IsUltrametricDist E]

omit [IsUltrametricDist E] in
theorem norm_natCast_of_not_dvd [CharP E p] {N : ℕ} (hN : ¬ p ∣ N) : ‖(N : E)‖ = 1 := by
  have h0 : ((N : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hN
  have h1 : (N : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
  have h2 : (N : E) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) E) h1
    rwa [map_pow, map_natCast, map_one] at this
  have h3 : ‖(N : E)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.out.two_le; omega)).1 h3

theorem exists_pow_eq_of_norm_sub_one_lt_one [CompleteSpace E] [CharP E p] {N : ℕ} (hN0 : 0 < N) (hN : ¬ p ∣ N) {v : E}
    (hv : ‖v - 1‖ < 1) : ∃ w : E, w ^ N = v ∧ ‖w - 1‖ < 1 := by
  have hv1 : ‖v‖ = 1 := by
    have : v = 1 + (v - 1) := by ring
    rw [this, GaussPBasisData.norm_add_eq_of_norm_lt (by rwa [norm_one]), norm_one]
  set f : E[X] := X ^ N - C v with hf
  have hfc : ∀ i, ‖f.coeff i‖ ≤ 1 := fun i => by
    rw [hf, coeff_sub, coeff_X_pow, coeff_C]
    rcases eq_or_ne i N with rfl | h1
    · simp [hN0.ne']
    · rw [if_neg h1, zero_sub, norm_neg]
      split_ifs <;> simp [hv1]
  have hd : f.derivative.eval 1 = (N : E) := by simp [f, derivative_X_pow]
  obtain ⟨w, -, hw0, hw1, -, -⟩ := Desingularization.PowerSeriesHomomorphisms.UnramifiedExtensions.exists_root_of_norm_eval_lt_sq (⊤ : Subfield E) (by simp) f hfc (fun _ => trivial) 1
    (by simp) trivial (by
      rw [hd, norm_natCast_of_not_dvd hN, one_pow]
      simp only [f, eval_sub, eval_pow, eval_X, one_pow, eval_C]
      rwa [norm_sub_rev])
  refine ⟨w, ?_, by rwa [hd, norm_natCast_of_not_dvd hN] at hw1⟩
  simp only [f, eval_sub, eval_pow, eval_X, eval_C] at hw0
  exact sub_eq_zero.1 hw0

omit [IsUltrametricDist E] in
theorem intMonomial_sub {m : ℕ} (z : Fin m → E) (hz : ∀ j, z j ≠ 0) (a b : Fin m → ℤ) :
    intMonomial z (a - b) = intMonomial z a / intMonomial z b := by
  simp only [intMonomial, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.sub_apply, zpow_sub₀ (hz j)]

omit [IsUltrametricDist E] in
theorem intMonomial_zero {m : ℕ} (z : Fin m → E) : intMonomial z 0 = 1 := by simp [intMonomial]

omit [IsUltrametricDist E] in
theorem intMonomial_nsmul_single {m : ℕ} (z : Fin m → E) (a : Fin m) (N : ℕ) :
    intMonomial z ((N : ℤ) • Pi.single a 1) = z a ^ N := by
  classical
  simp only [intMonomial]
  rw [Finset.prod_eq_single a (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp

omit [IsUltrametricDist E] in
theorem zpow_sum_of_ne_zero {ι : Type*} {a : E} (ha : a ≠ 0) (s : Finset ι) (n : ι → ℤ) :
    a ^ (∑ i ∈ s, n i) = ∏ i ∈ s, a ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

omit [IsUltrametricDist E] in
theorem prod_intMonomial_zpow {m r : ℕ} (x : Fin r → E) (hx : ∀ l, x l ≠ 0) (β : Fin m → Fin r → ℤ) (c : Fin m → ℤ) :
    ∏ j, intMonomial x (β j) ^ c j = intMonomial x (∑ j, c j • β j) := by
  simp only [intMonomial, ← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.sum_apply, zpow_sum_of_ne_zero (hx l)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [IsUltrametricDist E] in
theorem norm_intMonomial_congr {m : ℕ} {a b : Fin m → E} (h : ∀ j, ‖a j‖ = ‖b j‖) (c : Fin m → ℤ) :
    ‖intMonomial a c‖ = ‖intMonomial b c‖ := by
  simp [intMonomial, norm_prod, norm_zpow, h]

theorem norm_sum_mul_intMonomial_eq_iSup {m : ℕ} (z : Fin m → E) (hz : ∀ j, z j ≠ 0) (hind : ∀ c, ‖intMonomial z c‖ = 1 → c = 0)
    (F : Subfield E) (hF : ∀ f ∈ F, f ≠ 0 → ‖f‖ = 1) (N : ℕ) (f : Fin N → F) (b : Fin N → Fin m → ℤ)
    (hb : Function.Injective b) :
    ‖∑ i, (f i : E) * intMonomial z (b i)‖ = ⨆ i, ‖(f i : E)‖ * ‖intMonomial z (b i)‖ := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set g : Fin N → ℝ := fun i => ‖(f i : E)‖ * ‖intMonomial z (b i)‖ with hg
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ g ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsup : (⨆ i, g i) = g i0 :=
    le_antisymm (ciSup_le fun i => hi0 i (Finset.mem_univ _)) (le_ciSup (Set.finite_range g).bddAbove i0)
  change _ = ⨆ i, g i
  rw [hsup]
  have hgi : ∀ i, ‖(f i : E) * intMonomial z (b i)‖ = g i := fun i => norm_mul _ _
  by_cases h0 : g i0 = 0
  · rw [h0]
    refine le_antisymm ?_ (norm_nonneg _)
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg le_rfl fun i _ => ?_)
    rw [hgi, ← h0]; exact hi0 i (Finset.mem_univ _)
  · rw [← hgi i0]
    refine GaussPBasisData.norm_sum_eq_of_forall_lt _ _ (Finset.mem_univ _) fun i _ hii => ?_
    rw [hgi, hgi]
    refine lt_of_le_of_ne (hi0 i (Finset.mem_univ _)) fun heq => hii (hb ?_)
    have hpos : 0 < g i0 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hfi : (f i : E) ≠ 0 := fun h => by
      have : g i = 0 := by simp [hg, h]
      linarith
    have hfi0 : (f i0 : E) ≠ 0 := fun h => by
      have : g i0 = 0 := by simp [hg, h]
      exact h0 this
    simp only [hg, hF _ (f i).2 hfi, hF _ (f i0).2 hfi0, one_mul] at heq
    have := hind (b i - b i0) (by
      rw [intMonomial_sub z hz, norm_div, heq, div_self (norm_ne_zero_iff.2 (GaussPBasisData.intMonomial_ne_zero_of_forall_ne_zero z hz _))])
    exact sub_eq_zero.1 this

end IntegerMonomialGaussPBasis

variable {p : ℕ} [hp : Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.IntegerMonomialGaussPBasis in
theorem existsResidueValueBasisOfOrthogonalMonomials_of_closureEqOfImmediateSeparable (hS : ClosureEqOfImmediateSeparable.{u} p) : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p := by
  intro K₂ _ _ _ _ κ es d r s W x' hκ hs ht horth hind hgauss B hB hfin hsep
  let D : GaussPBasisData p K₂ := ⟨κ, es, d, r, s, W, x', hκ, hs, ht, horth, hind, hgauss⟩
  have hBL : (B : Set K₂) = closure (D.generatedField : Set K₂) := hB
  obtain ⟨r', z, N, hz0, hN0, hpN, hzind, hzgen, hzN⟩ := D.exists_valueGroup_basis B hBL
  choose β hβ using hzN
  have hZ0 : ∀ j, intMonomial x' (β j) ≠ 0 := fun j => D.intMonomial_valueGenerators_ne_zero (β j)
  set u : Fin r' → K₂ := fun j => z j ^ N / intMonomial x' (β j) with hudef
  have hu : ∀ j, ‖u j‖ = 1 := fun j => by
    rw [hudef, norm_div, norm_pow, hβ j, div_self (norm_ne_zero_iff.2 (hZ0 j))]
  choose θ hθF hθ using fun j => D.exists_mem_relativeAlgebraicClosure_norm_sub_lt_one B hBL (hu j)
  have hθn : ∀ j, ‖θ j‖ = 1 := fun j => by
    have : θ j = u j - (u j - θ j) := by ring
    rw [this, GaussPBasisData.norm_sub_eq_of_norm_lt (by rw [hu j]; exact hθ j), hu j]
  have hθ0 : ∀ j, θ j ≠ 0 := fun j h => by have := hθn j; rw [h, norm_zero] at this; exact zero_ne_one this
  have hv : ∀ j, ‖u j / θ j - 1‖ < 1 := fun j => by
    have : u j / θ j - 1 = (u j - θ j) / θ j := by field_simp [hθ0 j]
    rw [this, norm_div, hθn j, div_one]; exact hθ j
  choose w hwN hw1 using fun j => exists_pow_eq_of_norm_sub_one_lt_one hN0 hpN (hv j)
  have hwn : ∀ j, ‖w j‖ = 1 := fun j => by
    have : w j = 1 + (w j - 1) := by ring
    rw [this, GaussPBasisData.norm_add_eq_of_norm_lt (by rw [norm_one]; exact hw1 j), norm_one]
  have hw0 : ∀ j, w j ≠ 0 := fun j h => by have := hwn j; rw [h, norm_zero] at this; exact zero_ne_one this
  set x'' : Fin r' → K₂ := fun j => z j / w j with hx''
  have hx0 : ∀ j, x'' j ≠ 0 := fun j => div_ne_zero (hz0 j) (hw0 j)
  have hxn : ∀ j, ‖x'' j‖ = ‖z j‖ := fun j => by rw [hx'', norm_div, hwn j, div_one]
  have hxN : ∀ j, x'' j ^ N = θ j * intMonomial x' (β j) := fun j => by
    rw [hx'', div_pow, hwN j, hudef]
    field_simp [hθ0 j, hZ0 j, hz0 j]
  have hmon : ∀ c, ‖intMonomial x'' c‖ = ‖intMonomial z c‖ := norm_intMonomial_congr hxn
  have hxind : ∀ c, ‖intMonomial x'' c‖ = 1 → c = 0 := fun c h => hzind c (by rw [← hmon]; exact h)
  set F' := D.relativeAlgebraicClosure with hF'
  set L'' := Subfield.closure ((F' : Set K₂) ∪ Set.range x'') with hL''
  have hxmem : ∀ j, x'' j ∈ L'' := fun j => Subfield.subset_closure (Set.mem_union_right _ ⟨j, rfl⟩)
  have hzmonL : ∀ c, intMonomial x'' c ∈ L'' := fun c =>
    prod_mem fun j _ => zpow_mem (hxmem j) _
  have hFL : ∀ f ∈ F', f ∈ L'' := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hpowN : ∀ c : Fin r' → ℤ, intMonomial x'' c ^ N = (∏ j, θ j ^ c j) * intMonomial x' (∑ j, c j • β j) := fun c => by
    rw [← prod_intMonomial_zpow x' D.valueGenerators_ne_zero β c, ← Finset.prod_mul_distrib]
    simp only [intMonomial, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxN j, mul_zpow]
    rfl
  have hxL : ∀ a, x' a ∈ L'' := fun a => by
    obtain ⟨c, hc⟩ := hzgen (x' a) (D.valueGenerators_ne_zero a)
    set y := x' a / intMonomial x'' c with hy
    have hmc0 : intMonomial x'' c ≠ 0 := GaussPBasisData.intMonomial_ne_zero_of_forall_ne_zero x'' hx0 c
    have hyn : ‖y‖ = 1 := by rw [hy, norm_div, hmon, ← hc, div_self (norm_ne_zero_iff.2 (D.valueGenerators_ne_zero a))]
    set Θ := ∏ j, θ j ^ c j with hΘ
    have hΘ0 : Θ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hθ0 j)
    have hΘn : ‖Θ‖ = 1 := by simp [hΘ, norm_prod, norm_zpow, hθn]
    have hΘF : Θ ∈ F' := prod_mem fun j _ => zpow_mem (hθF j) _
    have hyN : y ^ N = Θ⁻¹ * intMonomial x' ((N : ℤ) • Pi.single a 1 - ∑ j, c j • β j) := by
      rw [hy, div_pow, hpowN, ← hΘ, intMonomial_sub x' D.valueGenerators_ne_zero, intMonomial_nsmul_single]
      field_simp [hΘ0, D.intMonomial_valueGenerators_ne_zero]
    have hexp : (N : ℤ) • Pi.single a 1 - ∑ j, c j • β j = 0 := D.hind _ (by
      have h1 : ‖y ^ N‖ = 1 := by rw [norm_pow, hyn, one_pow]
      rw [hyN, norm_mul, norm_inv, hΘn, inv_one, one_mul] at h1
      exact h1)
    rw [hexp, intMonomial_zero, mul_one] at hyN
    have hyF : y ∈ F' := D.mem_relativeAlgebraicClosure_of_pow_mem hN0 (hyN ▸ F'.inv_mem hΘF)
    have : x' a = y * intMonomial x'' c := by rw [hy, div_mul_cancel₀ _ hmc0]
    rw [this]; exact L''.mul_mem (hFL y hyF) (hzmonL c)
  have hLL : D.generatedField ≤ L'' := by
    refine Subfield.closure_le.2 ?_
    rintro y ((hy | ⟨l, rfl⟩) | ⟨a, rfl⟩)
    · exact hFL y (D.groundField_le_relativeAlgebraicClosure (D.mem_groundField_of_mem_residueSubfield hy))
    · exact hFL _ (D.groundField_le_relativeAlgebraicClosure (D.unitGenerators_mem_groundField l))
    · exact hxL a
  set C := L''.topologicalClosure with hC
  have hBC : B ≤ C := fun y hy => by
    have : y ∈ closure (D.generatedField : Set K₂) := hBL ▸ hy
    exact closure_mono hLL this
  letI : Algebra B C := (Subfield.inclusion hBC).toAlgebra
  haveI : IsScalarTower B C K₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional C K₂ := Module.Finite.of_restrictScalars_finite B C K₂
  haveI : Algebra.IsSeparable C K₂ := Algebra.isSeparable_tower_top_of_isSeparable B C K₂
  have himm : ∀ y : K₂, y ≠ 0 → ∃ z' ∈ L'', ‖y - z'‖ < ‖y‖ := fun y hy0 => by
    obtain ⟨c, hc⟩ := hzgen y hy0
    have hmc0 : intMonomial x'' c ≠ 0 := GaussPBasisData.intMonomial_ne_zero_of_forall_ne_zero x'' hx0 c
    have hun : ‖y / intMonomial x'' c‖ = 1 := by rw [norm_div, hmon, ← hc, div_self (norm_ne_zero_iff.2 hy0)]
    obtain ⟨t, htF, ht⟩ := D.exists_mem_relativeAlgebraicClosure_norm_sub_lt_one B hBL hun
    refine ⟨t * intMonomial x'' c, L''.mul_mem (hFL t htF) (hzmonL c), ?_⟩
    have : y - t * intMonomial x'' c = (y / intMonomial x'' c - t) * intMonomial x'' c := by field_simp [hmc0]
    rw [this, norm_mul, hmon, ← hc]
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hy0) ht
  have hall := hS K₂ F' r' x'' C (fun f hf hf0 => D.norm_eq_one_of_mem_relativeAlgebraicClosure hf hf0) hx0 hxind rfl inferInstance inferInstance himm
  refine ⟨F', r', x'', fun f hf hf0 => D.norm_eq_one_of_mem_relativeAlgebraicClosure hf hf0, hx0, ?_, hxind, ?_, ?_⟩
  · exact fun N' f b hb => norm_sum_mul_intMonomial_eq_iSup x'' hx0 hxind F' (fun f hf hf0 => D.norm_eq_one_of_mem_relativeAlgebraicClosure hf hf0) N' f b hb
  · exact fun y hy0 => by obtain ⟨c, hc⟩ := hzgen y hy0; exact ⟨c, by rw [hc, hmon]⟩
  · intro y ε hε
    have : y ∈ closure (L'' : Set K₂) := hall y
    obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 this ε hε
    exact ⟨z', hz', by rw [← dist_eq_norm]; exact hd⟩

end

theorem existsResidueValueBasisOfOrthogonalMonomials (p : ℕ) [Fact p.Prime] : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p := existsResidueValueBasisOfOrthogonalMonomials_of_closureEqOfImmediateSeparable (closure_eq_of_immediate_separable p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
