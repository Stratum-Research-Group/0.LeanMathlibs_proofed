import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DerivationBounds
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open scoped NNReal
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace PurelyInseparableShift

section

variable (p : ℕ) [hp : Fact p.Prime]

def PurelyInseparableShiftBound : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (E : Subfield K) (w : K), w ^ p ∈ E → w ∉ E →
    ∀ (ι : Type) [Fintype ι] (c : ι → Fin p → K), (∀ i k, c i k ∈ E) → ∀ C : ℝ≥0, 1 < C →
    ∃ h ∈ E, ∃ c' : ι → Fin p → K, (∀ i k, c' i k ∈ E) ∧
      (∀ i, ∑ k, c i k * w ^ (k : ℕ) = ∑ k, c' i k * (w - h) ^ (k : ℕ)) ∧
      ∀ i k, v (c' i k) * v (w - h) ^ (k : ℕ) ≤ C * v (∑ k, c i k * w ^ (k : ℕ))

namespace PMonomialSubfield

variable {p} {K : Type u} [Field K] [CharP K p]

theorem pMonomial_cons {n : ℕ} (g : K) (t : Fin n → K) (j : Fin p) (J : Fin n → Fin p) :
    pMonomial p (Fin.cons g t : Fin (n + 1) → K) (Fin.cons j J) = g ^ (j : ℕ) * pMonomial p t J := by
  simp [pMonomial, Fin.prod_univ_succ]

theorem mem_pMonomialSubfield_iff_mem_span {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (x : K) :
    x ∈ pMonomialSubfield p t ↔ x ∈ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t)) := Iff.rfl

theorem isPIndependent_of_linearIndependent {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K}
    (h : LinearIndependent (frobeniusFieldRange p K) (pMonomial p t)) : IsPIndependent p t := by
  intro a ha I
  have := Fintype.linearIndependent_iff.mp h (fun J => ⟨a J ^ p, pow_mem_frobeniusFieldRange p _⟩) (by
    rw [← ha]; refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]) I
  have h2 : a I ^ p = 0 := congrArg Subtype.val this
  exact pow_eq_zero_iff hp.out.ne_zero |>.mp h2

theorem mem_pMonomialSubfield_self {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (j : ι) : t j ∈ pMonomialSubfield p t := by
  rw [mem_pMonomialSubfield_iff_mem_span]
  refine Submodule.subset_span ⟨fun i => if i = j then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩, ?_⟩
  simp only [pMonomial, apply_ite (fun x : Fin p => (x : ℕ)), pow_ite, pow_one, pow_zero]
  simp

theorem pMonomialSubfield_le {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) (L : Subfield K) (ht : ∀ j, t j ∈ L)
    (hL : frobeniusFieldRange p K ≤ L) : pMonomialSubfield p t ≤ L := by
  intro x hx
  rw [mem_pMonomialSubfield_iff_mem_span] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, rfl⟩ := hy
    exact prod_mem fun i _ => pow_mem (ht i) _
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul c y _ h => rw [Subfield.smul_def]; exact mul_mem (hL c.2) h

theorem frobeniusFieldRange_le_pMonomialSubfield {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K) : frobeniusFieldRange p K ≤ pMonomialSubfield p t :=
  fun _ hc => mem_span_pMonomial_of_mem_frobeniusFieldRange p t hc

theorem pMonomialSubfield_fin_zero_le_frobeniusFieldRange (t : Fin 0 → K) : pMonomialSubfield p t ≤ frobeniusFieldRange p K := by
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_span_pMonomial_iff_exists_sum p x).1 hx
  rw [Fintype.sum_unique]
  simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact pow_mem_frobeniusFieldRange p _

theorem pMonomialSubfield_tail_le {n : ℕ} (s : Fin (n + 1) → K) : pMonomialSubfield p (Fin.tail s) ≤ pMonomialSubfield p s :=
  pMonomialSubfield_le _ _ (fun j => mem_pMonomialSubfield_self s j.succ) (frobeniusFieldRange_le_pMonomialSubfield s)

theorem exists_sum_mul_pow_of_mem_pMonomialSubfield {n : ℕ} (s : Fin (n + 1) → K) {b : K} (hb : b ∈ pMonomialSubfield p s) :
    ∃ c : Fin p → K, (∀ k, c k ∈ pMonomialSubfield p (Fin.tail s)) ∧ b = ∑ k, c k * s 0 ^ (k : ℕ) := by
  rw [← Fin.cons_self_tail s] at hb
  obtain ⟨a, rfl⟩ := (mem_span_pMonomial_iff_exists_sum p b).1 hb
  refine ⟨fun j => ∑ J, pMonomial p (Fin.tail s) J * a (Fin.cons j J) ^ p, fun j => ?_, ?_⟩
  · rw [mem_pMonomialSubfield_iff_mem_span]
    refine Submodule.sum_mem _ fun J _ => ?_
    have := Submodule.smul_mem (Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p (Fin.tail s))))
      (⟨_, pow_mem_frobeniusFieldRange p (a (Fin.cons j J))⟩ : frobeniusFieldRange p K) (Submodule.subset_span ⟨J, rfl⟩)
    rw [Subfield.smul_def, smul_eq_mul, mul_comm] at this
    exact this
  · rw [← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ => ?_
    show pMonomial p (Fin.cons (s 0) (Fin.tail s) : Fin (n + 1) → K) (Fin.cons j J) * _ = _
    rw [pMonomial_cons]; show s 0 ^ (j : ℕ) * pMonomial p (Fin.tail s) J * a (Fin.cons j J) ^ p = _; ring

theorem head_not_mem_pMonomialSubfield_tail {n : ℕ} (s : Fin (n + 1) → K) (hs : IsPIndependent p s) : s 0 ∉ pMonomialSubfield p (Fin.tail s) := by
  intro hmem
  have hli := linearIndependent_pMonomial_of_isPIndependent p hs
  rw [← Fin.cons_self_tail s] at hli
  set I1 : Fin (n + 1) → Fin p := Fin.cons ⟨1, hp.out.one_lt⟩ (fun _ => ⟨0, hp.out.pos⟩)
  have hnot : I1 ∉ Set.range (fun J : Fin n → Fin p => (Fin.cons ⟨0, hp.out.pos⟩ J : Fin (n + 1) → Fin p)) := by
    rintro ⟨J, hJ⟩
    have := congrFun hJ 0
    simp [I1] at this
  apply hli.notMem_span_image hnot
  have h1 : pMonomial p (Fin.cons (s 0) (Fin.tail s) : Fin (n + 1) → K) I1 = s 0 := by
    simp only [I1, pMonomial_cons]; simp [pMonomial]
  rw [h1]
  rw [mem_pMonomialSubfield_iff_mem_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨J, rfl⟩
  refine ⟨Fin.cons ⟨0, hp.out.pos⟩ J, ⟨J, rfl⟩, ?_⟩
  rw [pMonomial_cons]; simp

theorem isPIndependent_tail {n : ℕ} (s : Fin (n + 1) → K) (hs : IsPIndependent p s) : IsPIndependent p (Fin.tail s) := by
  have hli := linearIndependent_pMonomial_of_isPIndependent p hs
  rw [← Fin.cons_self_tail s] at hli
  apply isPIndependent_of_linearIndependent
  have hinj : Function.Injective (fun J : Fin n → Fin p => (Fin.cons ⟨0, hp.out.pos⟩ J : Fin (n + 1) → Fin p)) :=
    fun J J' h => by simpa using congrArg Fin.tail h
  have := hli.comp _ hinj
  convert this using 1
  funext J
  rw [Function.comp_apply, pMonomial_cons]; simp

end PMonomialSubfield

end

section

variable {p : ℕ} [hp : Fact p.Prime]

namespace PMonomialSubfield

variable {K : Type u} [Field K] [CharP K p]

theorem exists_isPBasis_last_eq_of_not_mem_frobeniusFieldRange {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K} (ht : IsPBasis p t) {a : K}
    (ha : a ∉ frobeniusFieldRange p K) : ∃ n, ∃ s : Fin (n + 1) → K, IsPBasis p s ∧ s (Fin.last n) = a := by
  classical
  have hfin : Module.Finite (frobeniusFieldRange p K) K := Module.Finite.of_basis (monomialBasis p ht)
  have hbound : ∀ m (s : Fin m → K), IsPIndependent p s → m ≤ Module.finrank (frobeniusFieldRange p K) K := by
    intro m s hs
    have h1 := (linearIndependent_pMonomial_of_isPIndependent p hs).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  let P : ℕ → Prop := fun n => ∃ s : Fin (n + 1) → K, IsPIndependent p s ∧ s (Fin.last n) = a
  have h0 : IsPIndependent p (Fin.elim0 : Fin 0 → K) := by
    intro b hb I
    rw [Fintype.sum_unique] at hb
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hb
    convert (pow_eq_zero_iff hp.out.ne_zero).mp hb
  have hP0 : P 0 := ⟨Fin.cons a Fin.elim0, isPIndependent_cons p h0 (fun h => ha (pMonomialSubfield_fin_zero_le_frobeniusFieldRange _ h)), rfl⟩
  obtain ⟨s, hs, hsa⟩ : P (Nat.findGreatest P (Module.finrank (frobeniusFieldRange p K) K)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, s, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) hs, hsa⟩
  by_contra hfs
  have h1 := isPIndependent_cons p hs hfs
  have hle : Nat.findGreatest P (Module.finrank (frobeniusFieldRange p K) K) + 1 ≤ Module.finrank (frobeniusFieldRange p K) K := by
    have := hbound _ _ h1; omega
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
    ⟨_, h1, by rw [← Fin.succ_last, Fin.cons_succ]; exact hsa⟩

theorem valuation_sum_mul_le (v : Valuation K ℝ≥0) {δ M : ℝ≥0} (hδ : 0 < δ) (x : Fin p → K) (hx : ∀ k, v (x k) * δ ≤ M) :
    v (∑ k, x k) * δ ≤ M := by
  have : v (∑ k, x k) ≤ M / δ := Valuation.map_sum_le v (fun k _ => (le_div_iff₀ hδ).2 (hx k))
  exact (le_div_iff₀ hδ).1 this

theorem derivation_sum_mul_pow (D : Derivation ℤ K K) (c : Fin p → K) (y : K) :
    D (∑ k : Fin p, c k * y ^ (k : ℕ)) =
      ∑ k : Fin p, (y ^ (k : ℕ) * D (c k) + c k * (((k : ℕ) : K) * y ^ ((k : ℕ) - 1) * D y)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; ring

theorem derivation_pow_char_eq_zero (D : Derivation ℤ K K) (y : K) : D (y ^ p) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul]

theorem valuation_natCast_le_one (v : Valuation K ℝ≥0) (k : ℕ) : v (k : K) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; exact v.map_add_le ih (by simp)

theorem exists_isPIndependent_valuation_derivation_le (hstep : PurelyInseparableShiftBound.{u} p) (v : Valuation K ℝ≥0) (a : K) (δ : ℝ≥0) (hδ : 0 < δ)
    (hδb : ∀ y : K, δ ≤ v (a - y ^ p)) (c : ℝ≥0) (hc : 1 < c) :
    ∀ (n : ℕ) (s : Fin (n + 1) → K), IsPIndependent p s → s (Fin.last n) = a →
    ∀ (ι : Type) [Fintype ι] (b : ι → K), (∀ i, b i ∈ pMonomialSubfield p s) →
    ∃ z : Fin (n + 1) → K, IsPIndependent p z ∧ (∀ j, z j ∈ pMonomialSubfield p s) ∧ (∃ y, z (Fin.last n) = a - y ^ p) ∧
      ∀ D : Derivation ℤ K K, D (z (Fin.last n)) = 1 → (∀ j, j ≠ Fin.last n → D (z j) = 0) →
      ∀ i, v (D (b i)) * δ ≤ c ^ (n + 1) * v (b i) := by
  intro n
  induction n with
  | zero =>
    intro s hs hsa ι _ b hb
    have hs0 : s 0 = a := hsa
    choose cf hcf hbc using fun i => exists_sum_mul_pow_of_mem_pMonomialSubfield s (hb i)
    have hwp : s 0 ^ p ∈ pMonomialSubfield p (Fin.tail s) := frobeniusFieldRange_le_pMonomialSubfield _ (pow_mem_frobeniusFieldRange p _)
    obtain ⟨h, hhE, c', hc'E, hsum, hbd⟩ :=
      hstep K v (pMonomialSubfield p (Fin.tail s)) (s 0) hwp (head_not_mem_pMonomialSubfield_tail s hs) ι cf hcf c hc
    obtain ⟨y, rfl⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p (pMonomialSubfield_fin_zero_le_frobeniusFieldRange _ hhE)
    refine ⟨Fin.cons (s 0 - y ^ p) (Fin.tail s), ?_, ?_, ⟨y, ?_⟩, ?_⟩
    · exact isPIndependent_cons p (isPIndependent_tail s hs) (fun hm => head_not_mem_pMonomialSubfield_tail s hs (by
        have := add_mem (show s 0 - y ^ p ∈ pMonomialSubfield p (Fin.tail s) from hm) hhE; simpa using this))
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact sub_mem (mem_pMonomialSubfield_self s 0) (pMonomialSubfield_tail_le s hhE)
      · exact j.elim0
    · show s 0 - y ^ p = a - y ^ p
      rw [hs0]
    · intro D hD _ i
      have hD1 : D (s 0 - y ^ p) = 1 := hD
      have hc0 : ∀ k, D (c' i k) = 0 := fun k => by
        obtain ⟨x, hx⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p (pMonomialSubfield_fin_zero_le_frobeniusFieldRange _ (hc'E i k))
        rw [← hx, derivation_pow_char_eq_zero]
      have hbi : b i = ∑ k, c' i k * (s 0 - y ^ p) ^ (k : ℕ) := (hbc i).trans (hsum i)
      have hY : δ ≤ v (s 0 - y ^ p) := by rw [hs0]; exact hδb y
      rw [hbi, derivation_sum_mul_pow, ← hbi]
      apply valuation_sum_mul_le v hδ
      intro k
      rw [hc0, mul_zero, zero_add, hD1, mul_one]
      have h2 := hbd i k
      rw [← hbc i] at h2
      rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
      · rw [hk]; simp
      · rw [map_mul, map_mul, map_pow]
        calc v (c' i k) * (v ((k : ℕ) : K) * v (s 0 - y ^ p) ^ ((k : ℕ) - 1)) * δ
            ≤ v (c' i k) * (1 * v (s 0 - y ^ p) ^ ((k : ℕ) - 1)) * v (s 0 - y ^ p) := by
              gcongr; exact valuation_natCast_le_one v k
          _ = v (c' i k) * v (s 0 - y ^ p) ^ (k : ℕ) := by
              rw [one_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
          _ ≤ c * v (b i) := h2
          _ = c ^ (0 + 1) * v (b i) := by simp
  | succ n ih =>
    intro s hs hsa ι _ b hb
    choose cf hcf hbc using fun i => exists_sum_mul_pow_of_mem_pMonomialSubfield s (hb i)
    have hwp : s 0 ^ p ∈ pMonomialSubfield p (Fin.tail s) := frobeniusFieldRange_le_pMonomialSubfield _ (pow_mem_frobeniusFieldRange p _)
    obtain ⟨h, hhE, c', hc'E, hsum, hbd⟩ :=
      hstep K v (pMonomialSubfield p (Fin.tail s)) (s 0) hwp (head_not_mem_pMonomialSubfield_tail s hs) ι cf hcf c hc
    have hta : Fin.tail s (Fin.last n) = a := by
      show s (Fin.last n).succ = a
      rw [Fin.succ_last]; exact hsa
    obtain ⟨z', hz'i, hz'm, hz'l, hz'D⟩ := ih (Fin.tail s) (isPIndependent_tail s hs) hta (ι × Fin p)
      (fun ik => c' ik.1 ik.2) (fun ik => hc'E _ _)
    have hz'le : pMonomialSubfield p z' ≤ pMonomialSubfield p (Fin.tail s) := pMonomialSubfield_le _ _ hz'm (frobeniusFieldRange_le_pMonomialSubfield _)
    refine ⟨Fin.cons (s 0 - h) z', ?_, ?_, ?_, ?_⟩
    · exact isPIndependent_cons p hz'i (fun hm => head_not_mem_pMonomialSubfield_tail s hs (by simpa using add_mem (hz'le hm) hhE))
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact sub_mem (mem_pMonomialSubfield_self s 0) (pMonomialSubfield_tail_le s hhE)
      · simpa using pMonomialSubfield_tail_le s (hz'm j)
    · rw [← Fin.succ_last, Fin.cons_succ]; exact hz'l
    · intro D hD hD0 i
      have hD1 : D (z' (Fin.last n)) = 1 := by rw [← Fin.succ_last, Fin.cons_succ] at hD; exact hD
      have hDh : D (s 0 - h) = 0 := by
        have := hD0 0 (by intro h'; have := congrArg Fin.val h'; simp at this)
        simpa using this
      have hD0' : ∀ j, j ≠ Fin.last n → D (z' j) = 0 := fun j hj => by
        have := hD0 j.succ (by
          intro h'; apply hj; rw [← Fin.succ_last] at h'; exact Fin.succ_injective _ h')
        simpa using this
      have hbound' := hz'D D hD1 hD0'
      have hbi : b i = ∑ k, c' i k * (s 0 - h) ^ (k : ℕ) := (hbc i).trans (hsum i)
      rw [hbi, derivation_sum_mul_pow, ← hbi]
      apply valuation_sum_mul_le v hδ
      intro k
      rw [hDh, mul_zero, mul_zero, add_zero, map_mul, map_pow, mul_assoc]
      have h1 := hbound' (i, k)
      have h2 := hbd i k
      rw [← hbc i] at h2
      calc v (s 0 - h) ^ (k : ℕ) * (v (D (c' i k)) * δ)
          ≤ v (s 0 - h) ^ (k : ℕ) * (c ^ (n + 1) * v (c' i k)) := by gcongr
        _ = c ^ (n + 1) * (v (c' i k) * v (s 0 - h) ^ (k : ℕ)) := by ring
        _ ≤ c ^ (n + 1) * (c * v (b i)) := by gcongr
        _ = c ^ (n + 1 + 1) * v (b i) := by ring

end PMonomialSubfield

end

section
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

namespace DistanceToSubfield

theorem valuation_derivative_eval_mul_infDist_le {L : Type u} [Field L] [CharP L p] [IsAlgClosed L] (w : Valuation L ℝ≥0)
    (E : Subfield L) (z : L) (hzp : z ^ p ∈ E) (hzE : z ∉ E) (G : L[X]) (hc : ∀ i, G.coeff i ∈ E)
    (hdeg : G.natDegree < p) :
    w ((derivative G).eval z) * Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.infDist w z E ≤ w (G.eval z) := by
  by_cases hG0 : G = 0
  · simp [hG0]
  have hsplit := IsAlgClosed.splits G
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit.natDegree_eq_card_roots.symm
  rw [← hfac, derivative_C_mul]
  simp only [eval_mul, eval_C, map_mul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MinpolyRootDistance.eval_derivative_prod_mul_le_eval_prod w z _ G.roots (fun τ hτ =>
    Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MinpolyRootDistance.infDist_le_sub_root_of_not_mem w E z hzp hzE G hG0 hdeg hc τ ((mem_roots hG0).1 hτ))) zero_le

variable {K : Type u} [Field K] [CharP K p]

theorem exists_isAlgClosed_valuation_extension (v : Valuation K ℝ≥0) : ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (w : Valuation Ω ℝ≥0) (ι : K →+* Ω), ∀ x, w (ι x) = v x := by
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · exact Desingularization.LogResolution.ThickLocalUniformization.ValuationTransport.exists_isAlgClosed_valuation_extension v hv
  · classical
    refine ⟨AlgebraicClosure K, inferInstance, inferInstance, 1, algebraMap K _, fun x => ?_⟩
    push Not at hv
    by_cases hx : x = 0
    · simp [hx]
    · have h1 : (algebraMap K (AlgebraicClosure K) x) ≠ 0 := (_root_.map_ne_zero _).2 hx
      simp only [Valuation.one_apply_of_ne_zero h1]
      exact (hv x ((Valuation.ne_zero_iff v).2 hx)).symm

noncomputable def distToSubfield (v : Valuation K ℝ≥0) (E : Subfield K) (w : K) : ℝ≥0 := ⨅ e : E, v (w - e)

theorem valuation_derivative_eval_mul_distToSubfield_le (v : Valuation K ℝ≥0) (E : Subfield K) (w : K) (hwp : w ^ p ∈ E) (hwE : w ∉ E)
    (P : K[X]) (hc : ∀ i, P.coeff i ∈ E) (hdeg : P.natDegree < p) :
    v ((derivative P).eval w) * distToSubfield v E w ≤ v (P.eval w) := by
  obtain ⟨Ω, _, _, ww, ι, hι⟩ := exists_isAlgClosed_valuation_extension v
  have : CharP Ω p := charP_of_injective_ringHom ι.injective p
  have hzp : ι w ^ p ∈ E.map ι := by rw [← map_pow]; exact Subfield.mem_map.2 ⟨_, hwp, rfl⟩
  have hzE : ι w ∉ E.map ι := by
    intro h
    obtain ⟨e, he, hee⟩ := Subfield.mem_map.1 h
    exact hwE (ι.injective hee ▸ he)
  have hdist : distToSubfield v E w ≤ Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.infDist ww (ι w) (E.map ι) := by
    unfold Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.infDist
    apply le_ciInf
    rintro ⟨c, hcm⟩
    obtain ⟨e, he, rfl⟩ := Subfield.mem_map.1 hcm
    show distToSubfield v E w ≤ ww (ι w - ι e)
    rw [← map_sub, hι]
    exact ciInf_le (OrderBot.bddBelow _) (⟨e, he⟩ : E)
  have key := valuation_derivative_eval_mul_infDist_le ww (E.map ι) (ι w) hzp hzE (P.map ι)
    (fun i => by rw [coeff_map]; exact Subfield.mem_map.2 ⟨_, hc i, rfl⟩)
    (by rw [natDegree_map_eq_of_injective ι.injective]; exact hdeg)
  rw [derivative_map, eval_map, eval_map, eval₂_at_apply, eval₂_at_apply, hι, hι] at key
  calc v ((derivative P).eval w) * distToSubfield v E w ≤ v ((derivative P).eval w) * Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.infDist ww (ι w) (E.map ι) := by
        gcongr
    _ ≤ _ := key

theorem valuation_iterate_derivative_eval_mul_distToSubfield_pow_le (v : Valuation K ℝ≥0) (E : Subfield K) (w : K) (hwp : w ^ p ∈ E) (hwE : w ∉ E) :
    ∀ (m : ℕ) (P : K[X]), (∀ i, P.coeff i ∈ E) → P.natDegree < p →
      v ((derivative^[m] P).eval w) * distToSubfield v E w ^ m ≤ v (P.eval w) := by
  intro m
  induction m with
  | zero => intro P _ _; simp
  | succ m ih =>
    intro P hc hdeg
    have hc' : ∀ i, (derivative P).coeff i ∈ E := fun i => by
      rw [coeff_derivative]; exact mul_mem (hc _) (add_mem (natCast_mem E i) (one_mem E))
    have hdeg' : (derivative P).natDegree < p := (natDegree_derivative_le P).trans_lt (by omega)
    rw [Function.iterate_succ_apply, pow_succ, ← mul_assoc]
    calc v ((derivative^[m] (derivative P)).eval w) * distToSubfield v E w ^ m * distToSubfield v E w
        ≤ v ((derivative P).eval w) * distToSubfield v E w := by gcongr; exact ih _ hc' hdeg'
      _ ≤ _ := valuation_derivative_eval_mul_distToSubfield_le v E w hwp hwE P hc hdeg

theorem valuation_factorial_eq_one_of_lt (v : Valuation K ℝ≥0) {m : ℕ} (hm : m < p) : v (m.factorial : K) = 1 := by
  have hne : (m.factorial : K) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact (Nat.Prime.dvd_factorial hp.out).not.2 (by omega)
  have h1 : (m.factorial : K) ^ p = m.factorial := KaehlerDifferentialPBasis.natCast_pow_char _
  have hv0 : v (m.factorial : K) ≠ 0 := (Valuation.ne_zero_iff v).2 hne
  have h2 : v (m.factorial : K) ^ (p - 1) * v (m.factorial : K) = 1 * v (m.factorial : K) := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, ← map_pow, h1, one_mul]
  have h3 := mul_right_cancel₀ hv0 h2
  exact (pow_eq_one_iff_of_nonneg zero_le (by have := hp.out.two_le; omega)).1 h3

theorem valuation_hasseDeriv_eval_mul_distToSubfield_pow_le (v : Valuation K ℝ≥0) (E : Subfield K) (w : K) (hwp : w ^ p ∈ E) (hwE : w ∉ E)
    (P : K[X]) (hc : ∀ i, P.coeff i ∈ E) (hdeg : P.natDegree < p) (m : ℕ) :
    v ((hasseDeriv m P).eval w) * distToSubfield v E w ^ m ≤ v (P.eval w) := by
  by_cases hm : m < p
  · have h := valuation_iterate_derivative_eval_mul_distToSubfield_pow_le v E w hwp hwE m P hc hdeg
    have he := congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P
    rw [← he, LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast, map_mul, valuation_factorial_eq_one_of_lt v hm, one_mul] at h
    exact h
  · rw [hasseDeriv_eq_zero_of_lt_natDegree P m (by omega)]; simp

theorem valuation_taylor_neg_coeff_mul_pow_le (v : Valuation K ℝ≥0) (T : K[X]) (y : K) (M : ℝ≥0) (hT : ∀ m, v (T.coeff m) * v y ^ m ≤ M)
    (k : ℕ) : v ((taylor (-y) T).coeff k) * v y ^ k ≤ M := by
  rw [taylor_coeff, eval_eq_sum_range]
  by_cases hy : v y ^ k = 0
  · rw [hy, mul_zero]; exact zero_le
  have hypos : 0 < v y ^ k := pos_iff_ne_zero.2 hy
  rw [← le_div_iff₀ hypos]
  refine Valuation.map_sum_le v (fun n _ => ?_)
  rw [le_div_iff₀ hypos, hasseDeriv_coeff, map_mul, map_mul, map_pow, Valuation.map_neg]
  calc v ((n + k).choose k : K) * v (T.coeff (n + k)) * v y ^ n * v y ^ k
      ≤ 1 * v (T.coeff (n + k)) * v y ^ n * v y ^ k := by
        gcongr
        exact_mod_cast PMonomialSubfield.valuation_natCast_le_one v ((n + k).choose k)
    _ = v (T.coeff (n + k)) * v y ^ (n + k) := by rw [one_mul, mul_assoc, ← pow_add]
    _ ≤ M := hT _

end DistanceToSubfield

end

section
open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

theorem purelyInseparableShiftBound : PurelyInseparableShiftBound.{u} p := by
  intro K _ _ v E w hwp hwE ι _ c hc C hC
  classical
  set G : ι → K[X] := fun i => ∑ k : Fin p, Polynomial.C (c i k) * X ^ (k : ℕ) with hGdef
  have hGc : ∀ i n, (G i).coeff n ∈ E := by
    intro i n
    simp only [G, finsetSum_coeff, coeff_C_mul_X_pow]
    exact Subfield.sum_mem _ (fun j _ => by split_ifs; exacts [hc i j, E.zero_mem])
  have hGd : ∀ i, (G i).natDegree < p := by
    intro i
    have := hp.out.pos
    have : (G i).natDegree ≤ p - 1 := natDegree_sum_le_of_forall_le _ _
      (fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega))
    omega
  have hGe : ∀ i x, (G i).eval x = ∑ k, c i k * x ^ (k : ℕ) := by
    intro i x; simp [G, eval_finsetSum]
  have hcoef0 : ∀ i m, p ≤ m → (taylor w (G i)).coeff m = 0 := by
    intro i m hm
    rw [taylor_coeff, hasseDeriv_eq_zero_of_lt_natDegree _ _ (by have := hGd i; omega), eval_zero]
  set ρ := DistanceToSubfield.distToSubfield v E w with hρ
  have hg : ∀ i m, v ((taylor w (G i)).coeff m) * ρ ^ m ≤ v ((G i).eval w) := by
    intro i m
    rw [taylor_coeff]
    exact DistanceToSubfield.valuation_hasseDeriv_eval_mul_distToSubfield_pow_le v E w hwp hwE (G i) (hGc i) (hGd i) m
  have hTaylorCoeffBound : ∃ h ∈ E, ∀ i m, v ((taylor w (G i)).coeff m) * v (w - h) ^ m ≤ C * v ((G i).eval w) := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ ρ) with hρ0 | hρpos
    · have hev : ∀ᶠ r in nhdsWithin (0 : ℝ≥0) (Set.Ioi 0), ∀ i (m : Fin p),
          r ≤ 1 ∧ ((G i).eval w ≠ 0 → v ((taylor w (G i)).coeff m) * r ≤ v ((G i).eval w)) := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro m
        refine Filter.Eventually.and ?_ ?_
        · exact nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
        · by_cases hb0 : (G i).eval w = 0
          · exact Filter.Eventually.of_forall (fun r h => absurd hb0 h)
          · have ht : Filter.Tendsto (fun r : ℝ≥0 => v ((taylor w (G i)).coeff m) * r)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have : Filter.Tendsto (fun r : ℝ≥0 => v ((taylor w (G i)).coeff m) * r) (nhds 0)
                  (nhds (v ((taylor w (G i)).coeff m) * 0)) := (continuous_const.mul continuous_id).tendsto 0
              rw [mul_zero] at this
              exact this.mono_left nhdsWithin_le_nhds
            exact (ht.eventually (gt_mem_nhds (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hb0)))).mono
              (fun r hr _ => hr.le)
      obtain ⟨r, hr, hrpos⟩ := (hev.and self_mem_nhdsWithin).exists
      have hρr : (⨅ e : E, v (w - e)) < r := by
        show ρ < r
        rw [← hρ0]; exact hrpos
      obtain ⟨⟨e, he⟩, hlt⟩ := exists_lt_of_ciInf_lt hρr
      refine ⟨e, he, fun i m => ?_⟩
      have hs : v (w - e) < r := hlt
      by_cases hb0 : (G i).eval w = 0
      · have hz : ∀ k, c i k = 0 := eq_zero_of_sum_pow_mul_eq_zero_of_not_mem p E w hwE hwp (c i) (hc i) (by
          rw [show (∑ j : Fin p, w ^ (j : ℕ) * c i j) = (G i).eval w by
            rw [hGe]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _]
          exact hb0)
        have hG0 : G i = 0 := by simp [G, hz]
        simp [hG0]
      · rcases lt_or_ge m p with hm | hm
        · obtain ⟨hr1, hr2⟩ := hr i ⟨m, hm⟩
          have hr3 := hr2 hb0
          rcases Nat.eq_zero_or_pos m with hm0 | hm0
          · subst hm0
            rw [pow_zero, mul_one, taylor_coeff_zero]
            exact le_mul_of_one_le_left zero_le hC.le
          · calc v ((taylor w (G i)).coeff m) * v (w - e) ^ m ≤ v ((taylor w (G i)).coeff m) * r := by
                  gcongr
                  exact (pow_le_of_le_one zero_le (hs.le.trans hr1) (by omega)).trans hs.le
              _ ≤ v ((G i).eval w) := hr3
              _ ≤ C * v ((G i).eval w) := le_mul_of_one_le_left zero_le hC.le
        · simp [hcoef0 i m hm]
    · set lam : ℝ≥0 := C ^ (((p - 1 : ℕ) : ℝ)⁻¹) with hlam
      have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
      have hlamn : lam ^ (p - 1) = C := NNReal.rpow_inv_natCast_pow C hp1
      have hlam1 : 1 < lam := NNReal.one_lt_rpow hC (by
        have : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp1
        positivity)
      have hρl : (⨅ e : E, v (w - e)) < lam * ρ := lt_mul_of_one_lt_left hρpos hlam1
      obtain ⟨⟨e, he⟩, hlt⟩ := exists_lt_of_ciInf_lt hρl
      refine ⟨e, he, fun i m => ?_⟩
      have hs : v (w - e) ≤ lam * ρ := hlt.le
      rcases lt_or_ge m p with hm | hm
      · calc v ((taylor w (G i)).coeff m) * v (w - e) ^ m
            ≤ v ((taylor w (G i)).coeff m) * (lam * ρ) ^ m := by gcongr
          _ = lam ^ m * (v ((taylor w (G i)).coeff m) * ρ ^ m) := by ring
          _ ≤ lam ^ (p - 1) * v ((G i).eval w) :=
              mul_le_mul' (pow_le_pow_right₀ hlam1.le (by omega)) (hg i m)
          _ = C * v ((G i).eval w) := by rw [hlamn]
      · simp [hcoef0 i m hm]
  obtain ⟨h, hhE, hb⟩ := hTaylorCoeffBound
  refine ⟨h, hhE, fun i k => (taylor h (G i)).coeff k, ?_, ?_, ?_⟩
  · intro i k
    show (taylor h (G i)).coeff k ∈ E
    rw [taylor_coeff, eval_eq_sum_range]
    refine Subfield.sum_mem _ (fun n _ => mul_mem ?_ (pow_mem hhE _))
    rw [hasseDeriv_coeff]; exact mul_mem (natCast_mem E _) (hGc i _)
  · intro i
    rw [← hGe i w]
    have : (G i).eval w = (taylor h (G i)).eval (w - h) := by rw [taylor_eval, sub_add_cancel]
    rw [this, eval_eq_sum_range' (n := p) (by rw [natDegree_taylor]; exact hGd i), Finset.sum_range]
  · intro i k
    rw [← hGe i w]
    have ht : taylor h (G i) = taylor (-(w - h)) (taylor w (G i)) := by
      rw [taylor_taylor]; congr 1; ring
    show v ((taylor h (G i)).coeff k) * v (w - h) ^ (k : ℕ) ≤ C * v ((G i).eval w)
    rw [ht]
    exact DistanceToSubfield.valuation_taylor_neg_coeff_mul_pow_le v _ (w - h) _ (hb i) k

end

section

variable {p : ℕ} [hp : Fact p.Prime]

theorem existsDerivationBound_of_purelyInseparableShiftBound (hstep : PurelyInseparableShiftBound.{u} p) : ExistsDerivationBoundOfDistToPthPowers.{u} p := by
  intro K _ _ v m t hB _ a δ hδ hδb C hC
  have ha : a ∉ frobeniusFieldRange p K := by
    intro h
    obtain ⟨y, hy⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p h
    have := hδb y
    rw [hy, sub_self, map_zero] at this
    exact absurd this (not_le.2 hδ)
  obtain ⟨n, s, hsB, hsa⟩ := PMonomialSubfield.exists_isPBasis_last_eq_of_not_mem_frobeniusFieldRange hB ha
  set c : ℝ≥0 := C ^ (((n + 1 : ℕ) : ℝ)⁻¹) with hcdef
  have hcn : c ^ (n + 1) = C := NNReal.rpow_inv_natCast_pow C (Nat.succ_ne_zero n)
  have hc1 : 1 < c := NNReal.one_lt_rpow hC (by positivity)
  obtain ⟨z, hzi, -, ⟨y, hzy⟩, hzD⟩ := PMonomialSubfield.exists_isPIndependent_valuation_derivation_le hstep v a δ hδ hδb c hc1 n s (isPIndependent_of_isPBasis p hsB) hsa
    (Fin m) t (fun i => (mem_span_pMonomial_iff_exists_sum p (t i)).2 (hsB (t i)).exists)
  have hzB : IsPBasis p z := by
    refine isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) hzi
    have htop := (linearIndependent_pMonomial_of_isPIndependent p hzi).span_eq_top_of_card_eq_finrank
      (by rw [finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hsB]; simp)
    rw [htop]; trivial
  refine ⟨KaehlerDifferentialPBasis.dualDerivation hzB (Fin.last n), ?_, fun i => ?_⟩
  · have : a = z (Fin.last n) + y ^ p := by rw [hzy]; ring
    rw [this, map_add, KaehlerDifferentialPBasis.dualDerivation_apply_basis, if_pos rfl, PMonomialSubfield.derivation_pow_char_eq_zero, add_zero]
  · rw [← hcn]
    exact hzD _ (by rw [KaehlerDifferentialPBasis.dualDerivation_apply_basis, if_pos rfl]) (fun j hj => by rw [KaehlerDifferentialPBasis.dualDerivation_apply_basis, if_neg hj]) i

end

end PurelyInseparableShift

variable (p : ℕ) [Fact p.Prime]

theorem existsDerivationBoundOfDistToPthPowers : ExistsDerivationBoundOfDistToPthPowers.{u} p := PurelyInseparableShift.existsDerivationBound_of_purelyInseparableShiftBound (PurelyInseparableShift.purelyInseparableShiftBound p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
