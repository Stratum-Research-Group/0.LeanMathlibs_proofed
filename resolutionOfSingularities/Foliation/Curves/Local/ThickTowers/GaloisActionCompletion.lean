import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField
import Foliation.Curves.Local.ThickTowers.DifferentialForms

namespace Foliation.Curves.Local.ThickTowers

open Derivations Polynomial

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}

theorem gmaps_ka (a : algClosureInCompletion K) : ContinuousExtensionMapsTo K σ a (σ a) := fun _ hε => ⟨a, by simpa using hε, by simpa using hε⟩

theorem gmaps_const (hL2 : HenselisationFixedFieldAveraging K) (hσ : σ ∈ decompositionGroup K) {c : Ω} (hc : c ∈ completionIn K) : ContinuousExtensionMapsTo K σ c c := by
  have : c ∈ fixedByDecompositionGroup K := by rw [hL2.2.1]; exact hc
  exact this σ hσ

theorem gmaps_add {h h' g g' : Ω} (H1 : ContinuousExtensionMapsTo K σ h h') (H2 : ContinuousExtensionMapsTo K σ g g') :
    ContinuousExtensionMapsTo K σ (h + g) (h' + g') := by
  intro ε hε
  obtain ⟨a, ha1, ha2⟩ := H1 ε hε
  obtain ⟨b, hb1, hb2⟩ := H2 ε hε
  refine ⟨a + b, ?_, ?_⟩
  · have e : h + g - ((a + b : algClosureInCompletion K) : Ω) = (h - a) + (g - b) := by push_cast; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha1 hb1)
  · have e : h' + g' - ((σ (a + b) : algClosureInCompletion K) : Ω) = (h' - σ a) + (g' - σ b) := by
      rw [_root_.map_add]; push_cast; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha2 hb2)

theorem gmaps_neg {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : ContinuousExtensionMapsTo K σ (-h) (-h') := by
  intro ε hε
  obtain ⟨a, ha1, ha2⟩ := H ε hε
  refine ⟨-a, ?_, ?_⟩
  · have e : -h - ((-a : algClosureInCompletion K) : Ω) = -(h - a) := by push_cast; ring
    rw [e, norm_neg]; exact ha1
  · have e : -h' - ((σ (-a) : algClosureInCompletion K) : Ω) = -(h' - σ a) := by rw [_root_.map_neg]; push_cast; ring
    rw [e, norm_neg]; exact ha2

theorem gmaps_mul {h h' g g' : Ω} (H1 : ContinuousExtensionMapsTo K σ h h') (H2 : ContinuousExtensionMapsTo K σ g g') :
    ContinuousExtensionMapsTo K σ (h * g) (h' * g') := by
  intro ε hε
  set M := max (max ‖h‖ ‖g‖) (max ‖h'‖ ‖g'‖) + 1 with hM
  have hMpos : 0 < M := by positivity
  set δ := min 1 (ε / M) with hδdef
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hMpos)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hMδ : M * δ ≤ ε := by
    have : δ ≤ ε / M := min_le_right _ _
    calc M * δ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left this hMpos.le
      _ = ε := mul_div_cancel₀ ε hMpos.ne'
  have key : ∀ {x y : Ω} {a b : Ω}, ‖x‖ + 1 ≤ M → ‖y‖ + 1 ≤ M → ‖x - a‖ < δ → ‖y - b‖ < δ →
      ‖x * y - a * b‖ < ε := by
    intro x y a b hx hy hxa hyb
    have hb : ‖b‖ < M := by
      have : ‖b‖ ≤ ‖y‖ + ‖y - b‖ := by
        have := norm_sub_le y (y - b); simpa using this
      linarith
    have e : x * y - a * b = x * (y - b) + (x - a) * b := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖y - b‖ ≤ M * ‖y - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < M * δ := mul_lt_mul_of_pos_left hyb hMpos
        _ ≤ ε := hMδ
    · rw [norm_mul]
      calc ‖x - a‖ * ‖b‖ ≤ δ * ‖b‖ := mul_le_mul_of_nonneg_right hxa.le (norm_nonneg _)
        _ < δ * M := mul_lt_mul_of_pos_left hb hδ
        _ = M * δ := mul_comm _ _
        _ ≤ ε := hMδ
  obtain ⟨a, ha1, ha2⟩ := H1 δ hδ
  obtain ⟨b, hb1, hb2⟩ := H2 δ hδ
  refine ⟨a * b, ?_, ?_⟩
  · have := key (x := h) (y := g) (a := a) (b := b) (by simp [hM]) (by simp [hM]) ha1 hb1
    simpa using this
  · have := key (x := h') (y := g') (a := σ a) (b := σ b) (by simp [hM]) (by simp [hM]) ha2 hb2
    rw [_root_.map_mul]; simpa using this

theorem gmaps_pow {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') (n : ℕ) : ContinuousExtensionMapsTo K σ (h ^ n) (h' ^ n) := by
  induction n with
  | zero =>
    have := gmaps_ka (σ := σ) (1 : algClosureInCompletion K)
    simpa using this
  | succ n ih => rw [pow_succ, pow_succ]; exact gmaps_mul ih H

theorem gmaps_sum {ι : Type*} (s : Finset ι) {f f' : ι → Ω} (H : ∀ i ∈ s, ContinuousExtensionMapsTo K σ (f i) (f' i)) :
    ContinuousExtensionMapsTo K σ (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := gmaps_ka (σ := σ) (0 : algClosureInCompletion K)
    simpa using this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact gmaps_add (H a (Finset.mem_insert_self _ _))
      (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

theorem gmaps_norm (hσ : σ ∈ decompositionGroup K) {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : ‖h'‖ = ‖h‖ := by
  have bound : ∀ ε > 0, ‖h'‖ ≤ ‖h‖ + 2 * ε ∧ ‖h‖ ≤ ‖h'‖ + 2 * ε := by
    intro ε hε
    obtain ⟨a, ha1, ha2⟩ := H ε hε
    have hn : ‖((σ a : algClosureInCompletion K) : Ω)‖ = ‖(a : Ω)‖ := hσ.2 a
    have t1 : ‖h'‖ ≤ ‖h' - σ a‖ + ‖((σ a : algClosureInCompletion K) : Ω)‖ := by
      have := norm_add_le (h' - σ a) (σ a); simpa using this
    have t2 : ‖(a : Ω)‖ ≤ ‖h - a‖ + ‖h‖ := by
      have := norm_sub_le h (h - a); rw [sub_sub_cancel] at this; linarith
    have t3 : ‖h‖ ≤ ‖h - a‖ + ‖(a : Ω)‖ := by
      have := norm_add_le (h - a) a; simpa using this
    have t4 : ‖((σ a : algClosureInCompletion K) : Ω)‖ ≤ ‖h' - σ a‖ + ‖h'‖ := by
      have := norm_sub_le h' (h' - σ a); rw [sub_sub_cancel] at this; linarith
    constructor <;> linarith
  apply le_antisymm
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := (bound (ε / 4) (by positivity)).1; linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := (bound (ε / 4) (by positivity)).2; linarith

theorem gmaps_inv (hσ : σ ∈ decompositionGroup K) {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') (h0 : h ≠ 0) :
    ContinuousExtensionMapsTo K σ h⁻¹ h'⁻¹ := by
  have hn := gmaps_norm hσ H
  set r := ‖h‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr h0
  have h'0 : h' ≠ 0 := by intro e; rw [e, norm_zero] at hn; linarith
  intro ε hε
  set δ := min (r / 2) (ε * r ^ 2 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have key : ∀ {x b : Ω}, ‖x‖ = r → ‖x - b‖ < δ → b ≠ 0 ∧ ‖x⁻¹ - b⁻¹‖ < ε := by
    intro x b hx hxb
    have hx0 : x ≠ 0 := by intro e; rw [e, norm_zero] at hx; linarith
    have hb : r / 2 < ‖b‖ := by
      have : ‖x‖ ≤ ‖x - b‖ + ‖b‖ := by have := norm_add_le (x - b) b; simpa using this
      have : δ ≤ r / 2 := min_le_left _ _
      linarith
    have hb0 : b ≠ 0 := by intro e; rw [e, norm_zero] at hb; linarith
    refine ⟨hb0, ?_⟩
    rw [inv_sub_inv hx0 hb0, norm_div, norm_mul, hx, norm_sub_rev]
    have hpos : 0 < r * ‖b‖ := by positivity
    rw [div_lt_iff₀ hpos]
    have : δ ≤ ε * r ^ 2 / 2 := min_le_right _ _
    nlinarith
  obtain ⟨a, ha1, ha2⟩ := H δ hδ
  obtain ⟨ha0, hlt1⟩ := key rfl ha1
  obtain ⟨-, hlt2⟩ := key (hn.trans rfl) ha2
  have ha0' : a ≠ 0 := fun e => ha0 (by rw [e]; rfl)
  refine ⟨a⁻¹, ?_, ?_⟩
  · simpa using hlt1
  · rw [map_inv₀]; simpa using hlt2

theorem gmaps_psum (hL2 : HenselisationFixedFieldAveraging K) (hσ : σ ∈ decompositionGroup K) {x x' : Ω} (hx : ContinuousExtensionMapsTo K σ x x')
    (q : Polynomial Ω) (g : Ω → Ω) (hg : ∀ n, g (q.coeff n) ∈ completionIn K) :
    ContinuousExtensionMapsTo K σ (q.sum fun n a => g a * x ^ n) (q.sum fun n a => g a * x' ^ n) := by
  unfold Polynomial.sum
  exact gmaps_sum _ fun n _ => gmaps_mul (gmaps_const hL2 hσ (hg n)) (gmaps_pow hx n)

theorem derivation_eval_polynomial (D : Derivation k Ω Ω) (q : Polynomial Ω) (x : Ω) :
    D (q.eval x) = (q.sum fun n a => D a * x ^ n) + (derivative q).eval x * D x := by
  rw [eval_eq_sum, derivative_eval]
  unfold Polynomial.sum
  rw [_root_.map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem gmaps_derivation [CharZero Ω] {F : MonomialFrame K} (hL2 : HenselisationFixedFieldAveraging K) (hL15 : MaxThickTowerDerivationStructure K F)
    (D : Derivation k Ω Ω) (hD : D ∈ Derivations.boundedDerivations k Ω) (hDK : ∀ c ∈ K, D c ∈ completionIn K) (hσ : σ ∈ decompositionGroup K) :
    ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (D h) (D h') := by

  have hKa : ∀ a : algClosureInCompletion K, ContinuousExtensionMapsTo K σ (D a) (D (σ a)) := by
    intro a
    have hint : IsIntegral K (a : Ω) := (mem_relAlgClosure_iff K a).mp a.2
    have : CharZero K := (algebraMap K Ω).charZero
    set q : Polynomial Ω := (minpoly K (a : Ω)).map (algebraMap K Ω) with hqdef
    have hcoef : ∀ n, q.coeff n ∈ K := fun n => by rw [hqdef, coeff_map]; exact ((minpoly K _).coeff n).2
    have hroot : q.eval (a : Ω) = 0 := by rw [hqdef, eval_map, ← aeval_def, minpoly.aeval]
    have hroot' : q.eval ((σ a : algClosureInCompletion K) : Ω) = 0 := eval_decompositionGroup_apply_eq_zero hσ hcoef hroot
    have hsep : (minpoly K (a : Ω)).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have hder : (derivative q).eval (a : Ω) ≠ 0 := by
      rw [hqdef, derivative_map, eval_map, ← aeval_def]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval K _)
    have hdcoef : ∀ n, (derivative q).coeff n ∈ K := fun n => by
      rw [coeff_derivative]; exact mul_mem (hcoef _) (by exact_mod_cast natCast_mem K _)
    have hderG : ContinuousExtensionMapsTo K σ ((derivative q).eval (a : Ω)) ((derivative q).eval ((σ a : algClosureInCompletion K) : Ω)) := by
      rw [eval_eq_sum, eval_eq_sum]
      exact gmaps_psum hL2 hσ (gmaps_ka a) _ id fun n => subset_closure (hdcoef n)
    have hsG : ContinuousExtensionMapsTo K σ (q.sum fun n c => D c * (a : Ω) ^ n)
        (q.sum fun n c => D c * ((σ a : algClosureInCompletion K) : Ω) ^ n) :=
      gmaps_psum hL2 hσ (gmaps_ka a) _ D fun n => hDK _ (hcoef n)
    have hformula : ∀ x : Ω, q.eval x = 0 → (derivative q).eval x ≠ 0 →
        D x = -(q.sum fun n c => D c * x ^ n) * ((derivative q).eval x)⁻¹ := by
      intro x hx hx'
      have := derivation_eval_polynomial D q x
      rw [hx, _root_.map_zero] at this
      field_simp
      linear_combination -this
    have hder' : (derivative q).eval ((σ a : algClosureInCompletion K) : Ω) ≠ 0 := by
      intro e
      have hn := gmaps_norm hσ hderG
      rw [e, norm_zero] at hn
      exact hder (norm_eq_zero.mp hn.symm)
    rw [hformula _ hroot hder, hformula _ hroot' hder']
    exact gmaps_mul (gmaps_neg hsG) (gmaps_inv hσ hderG hder)

  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖D z‖ ≤ C * ‖z‖ := by
    have hb : ⊥ < derivationOrder D := (hL15.2.2.2.2.2.1 D).mp hD
    obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hb
    exact ⟨Real.exp (-c), Real.exp_pos _, fun z => coe_le_phi_iff_derivationOrderGeOn.mp hc.le z trivial⟩
  intro h h' H ε hε
  obtain ⟨a, ha1, ha2⟩ := H (ε / C) (div_pos hε hC0)
  obtain ⟨b, hb1, hb2⟩ := hKa a ε hε
  have hCδ : ∀ z : Ω, ‖z‖ < ε / C → ‖D z‖ < ε := fun z hz =>
    (hC z).trans_lt (by rwa [lt_div_iff₀ hC0, mul_comm] at hz)
  refine ⟨b, ?_, ?_⟩
  · have e : D h - b = D (h - a) + (D a - b) := by rw [_root_.map_sub]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hCδ _ ha1) hb1)
  · have e : D h' - σ b = D (h' - σ a) + (D (σ a) - σ b) := by rw [_root_.map_sub]; ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hCδ _ ha2) hb2)

end Foliation.Curves.Local.ThickTowers
