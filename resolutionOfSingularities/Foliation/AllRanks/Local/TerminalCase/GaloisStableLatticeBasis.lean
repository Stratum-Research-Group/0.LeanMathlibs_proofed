import Foliation.AllRanks.Local.Statement.ConnectionMatrices
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion
namespace Foliation.AllRanks.Local.TerminalCase end Foliation.AllRanks.Local.TerminalCase

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def MemLatticeSpan {ι κ : Type} [Fintype ι] (b : ι → κ → Ω) (v : κ → Ω) : Prop :=
  ∃ c : ι → Ω, (∀ i, ‖c i‖ ≤ 1) ∧ v = ∑ i, c i • b i

def MemLinearSpan {ι κ : Type} [Fintype ι] (b : ι → κ → Ω) (v : κ → Ω) : Prop :=
  ∃ c : ι → Ω, v = ∑ i, c i • b i

section Mem
variable {ι ι' κ : Type} [Fintype ι] [Fintype ι']

theorem memLatticeSpan_zero (b : ι → κ → Ω) : MemLatticeSpan b 0 := ⟨0, fun _ => by simp, by simp⟩

theorem memLatticeSpan_self [DecidableEq ι] (b : ι → κ → Ω) (i : ι) : MemLatticeSpan b (b i) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  · simp [Pi.single_apply, ite_smul]

theorem memLatticeSpan_add {b : ι → κ → Ω} {v w : κ → Ω} (hv : MemLatticeSpan b v) (hw : MemLatticeSpan b w) : MemLatticeSpan b (v + w) := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, rfl⟩ := hw
  refine ⟨c + d, fun i => ?_, ?_⟩
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc i) (hd i))
  · simp [add_smul, Finset.sum_add_distrib]

theorem memLatticeSpan_smul_of_norm_le_one {b : ι → κ → Ω} {v : κ → Ω} (a : Ω) (ha : ‖a‖ ≤ 1) (hv : MemLatticeSpan b v) :
    MemLatticeSpan b (a • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨fun i => a * c i, fun i => ?_, ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) (hc i)
  · simp [Finset.smul_sum, smul_smul]

theorem memLatticeSpan_neg {b : ι → κ → Ω} {v : κ → Ω} (hv : MemLatticeSpan b v) : MemLatticeSpan b (-v) := by
  simpa using memLatticeSpan_smul_of_norm_le_one (-1) (by simp) hv

theorem memLatticeSpan_sub {b : ι → κ → Ω} {v w : κ → Ω} (hv : MemLatticeSpan b v) (hw : MemLatticeSpan b w) : MemLatticeSpan b (v - w) := by
  simpa [sub_eq_add_neg] using memLatticeSpan_add hv (memLatticeSpan_neg hw)

theorem memLatticeSpan_sum {α : Type*} {b : ι → κ → Ω} (s : Finset α) (f : α → κ → Ω)
    (h : ∀ x ∈ s, MemLatticeSpan b (f x)) : MemLatticeSpan b (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memLatticeSpan_zero b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact memLatticeSpan_add (h x (Finset.mem_insert_self x s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem memLatticeSpan_trans {b : ι → κ → Ω} {b' : ι' → κ → Ω} (h : ∀ i, MemLatticeSpan b (b' i)) {v : κ → Ω}
    (hv : MemLatticeSpan b' v) : MemLatticeSpan b v := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact memLatticeSpan_sum _ _ fun i _ => memLatticeSpan_smul_of_norm_le_one _ (hc i) (h i)

theorem memLinearSpan_of_memLatticeSpan {b : ι → κ → Ω} {v : κ → Ω} (hv : MemLatticeSpan b v) : MemLinearSpan b v :=
  let ⟨c, _, h⟩ := hv; ⟨c, h⟩

theorem memLinearSpan_trans {b : ι → κ → Ω} {b' : ι' → κ → Ω} (h : ∀ i, MemLinearSpan b (b' i)) {v : κ → Ω}
    (hv : MemLinearSpan b' v) : MemLinearSpan b v := by
  obtain ⟨c, rfl⟩ := hv
  choose d hd using h
  refine ⟨fun j => ∑ i, c i * d i j, ?_⟩
  simp_rw [hd, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

end Mem

theorem linearIndependent_of_forall_memLinearSpan {n : ℕ} {u : Fin n → Fin n → Ω} (h : ∀ v, MemLinearSpan u v) :
    LinearIndependent Ω u := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro v _
    obtain ⟨c, rfl⟩ := h v
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp

theorem coeff_eq_of_sum_smul_eq_of_linearIndependent {n : ℕ} {u : Fin n → Fin n → Ω} (h : LinearIndependent Ω u) {α β : Fin n → Ω}
    (e : ∑ i, α i • u i = ∑ i, β i • u i) (i : Fin n) : α i = β i := by
  have := Fintype.linearIndependent_iff.1 h (α - β) (by simp [sub_smul, Finset.sum_sub_distrib, e])
  exact sub_eq_zero.1 (this i)

section Kh
variable {K : IntermediateField k Ω}

theorem zero_mem_kh : (0 : Ω) ∈ henselizationField K := ⟨zero_mem _, fun σ _ => by
  have e : (⟨0, zero_mem _⟩ : algClosureInCompletion K) = 0 := rfl
  rw [e, map_zero]⟩

theorem one_mem_kh : (1 : Ω) ∈ henselizationField K := ⟨one_mem _, fun σ _ => by
  have e : (⟨1, one_mem _⟩ : algClosureInCompletion K) = 1 := rfl
  rw [e, map_one]⟩

theorem add_mem_kh {a b : Ω} (ha : a ∈ henselizationField K) (hb : b ∈ henselizationField K) : a + b ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  refine ⟨add_mem ha' hb', fun σ hσ => ?_⟩
  have e : (⟨a + b, add_mem ha' hb'⟩ : algClosureInCompletion K) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
  rw [e, map_add, ha σ hσ, hb σ hσ]

theorem mul_mem_kh {a b : Ω} (ha : a ∈ henselizationField K) (hb : b ∈ henselizationField K) : a * b ∈ henselizationField K := by
  obtain ⟨ha', ha⟩ := ha
  obtain ⟨hb', hb⟩ := hb
  refine ⟨mul_mem ha' hb', fun σ hσ => ?_⟩
  have e : (⟨a * b, mul_mem ha' hb'⟩ : algClosureInCompletion K) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
  rw [e, map_mul, ha σ hσ, hb σ hσ]

theorem sum_mem_kh {α : Type*} (s : Finset α) (f : α → Ω) (h : ∀ x ∈ s, f x ∈ henselizationField K) :
    ∑ x ∈ s, f x ∈ henselizationField K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_kh
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact add_mem_kh (h x (Finset.mem_insert_self x s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

end Kh

section G
variable {K : IntermediateField k Ω} {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}

theorem continuousExtensionMapsTo_zero_zero : ContinuousExtensionMapsTo K σ 0 0 := fun ε hε => ⟨0, by simpa using hε, by simpa using hε⟩

theorem continuousExtensionMapsTo_right_unique_of_mem_gdec (hσ : σ ∈ decompositionGroup K) {h h' h'' : Ω} (H1 : ContinuousExtensionMapsTo K σ h h') (H2 : ContinuousExtensionMapsTo K σ h h'') :
    h' = h'' := by
  have := gmaps_norm hσ (gmaps_add H1 (gmaps_neg H2))
  simp only [add_neg_cancel, norm_zero, norm_eq_zero] at this
  exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using this)

theorem exists_continuousExtensionMapsTo_of_isStandardSetup (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h : Ω) : ∃ h', ContinuousExtensionMapsTo K σ h h' := by
  haveI : CompleteSpace Ω := hS.2.2.completeSpace
  have hd := hS.2.2.dense_relAlgClosure
  have hex : ∀ n : ℕ, ∃ a ∈ (algClosureInCompletion K : Set Ω), dist h a < 1 / ((n : ℝ) + 1) :=
    fun n => hd.exists_dist_lt h (by positivity)
  choose a ha hdist using hex
  let s : ℕ → Ω := fun n => ((σ ⟨a n, ha n⟩ : algClosureInCompletion K) : Ω)
  have hiso : ∀ m n, dist (s m) (s n) = dist (a m) (a n) := by
    intro m n
    simp only [s, dist_eq_norm]
    have e : ((σ ⟨a m, ha m⟩ : algClosureInCompletion K) : Ω) - ((σ ⟨a n, ha n⟩ : algClosureInCompletion K) : Ω) =
        ((σ (⟨a m, ha m⟩ - ⟨a n, ha n⟩) : algClosureInCompletion K) : Ω) := by rw [map_sub]; rfl
    rw [e, hσ.2]; rfl
  have hcs : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [hiso]
    have hm' : dist h (a m) < 1 / ((N : ℝ) + 1) := (hdist m).trans_le (by
      gcongr)
    have hn' : dist h (a n) < 1 / ((N : ℝ) + 1) := (hdist n).trans_le (by
      gcongr)
    calc dist (a m) (a n) ≤ max (dist (a m) h) (dist h (a n)) := dist_triangle_max _ _ _
      _ < ε := max_lt (by rw [dist_comm]; exact hm'.trans hN) (hn'.trans hN)
  obtain ⟨h', ht⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨h', fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have ev := (ht.eventually (Metric.ball_mem_nhds h' hε)).and (Filter.eventually_ge_atTop N)
  obtain ⟨n, hn1, hn2⟩ := ev.exists
  refine ⟨⟨a n, ha n⟩, ?_, ?_⟩
  · have : dist h (a n) < ε := (hdist n).trans_le (le_trans (by gcongr) hN.le)
    simpa [dist_eq_norm] using this
  · have : dist (s n) h' < ε := hn1
    rw [dist_comm, dist_eq_norm] at this
    simpa [s] using this

end G

theorem algEquivRefl_mem_gdec (K : IntermediateField k Ω) : (AlgEquiv.refl : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) ∈ decompositionGroup K :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem exists_mem_kh_norm_sub_le_of_continuousExtensionMapsTo_norm_sub_le {K : IntermediateField k Ω} (hS : IsStandardSetup K) (hL2 : HenselisationFixedFieldAveraging K) (β : Ω) (R : ℝ) (hR : 0 < R)
    (H : ∀ σ ∈ decompositionGroup K, ∀ β', ContinuousExtensionMapsTo K σ β β' → ‖β' - β‖ ≤ R) : ∃ b ∈ henselizationField K, ‖β - b‖ ≤ R := by
  haveI : CharZero k := hS.1
  obtain ⟨a, ha, hda⟩ := hS.2.2.dense_relAlgClosure.exists_dist_lt β hR
  rw [dist_eq_norm] at hda
  obtain ⟨O, hO, havg, -⟩ := hL2.2.2 ⟨a, ha⟩
  refine ⟨_, havg, ?_⟩
  have hy : ∀ y ∈ O, ‖a - y‖ ≤ R := by
    intro y hy
    have hy' : y ∈ (↑O : Set Ω) := hy
    rw [hO] at hy'
    obtain ⟨σ, hσ, rfl⟩ := hy'
    obtain ⟨β', hβ'⟩ := exists_continuousExtensionMapsTo_of_isStandardSetup hS hσ β
    have h1 := H σ hσ β' hβ'
    have h2 : ‖((σ ⟨a, ha⟩ : algClosureInCompletion K) : Ω) - β'‖ = ‖a - β‖ :=
      gmaps_norm hσ (by simpa [sub_eq_add_neg] using gmaps_add (gmaps_ka (σ := σ) ⟨a, ha⟩) (gmaps_neg hβ'))
    have e : a - ((σ ⟨a, ha⟩ : algClosureInCompletion K) : Ω) = (a - β) + ((β - β') + (β' - ((σ ⟨a, ha⟩ : algClosureInCompletion K) : Ω))) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [← norm_neg, neg_sub]; exact hda.le
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [← norm_neg, neg_sub]; exact h1
    · rw [← norm_neg, neg_sub, h2, ← norm_neg, neg_sub]; exact hda.le
  have hne : O.card ≠ 0 := by
    have : a ∈ (↑O : Set Ω) := by rw [hO]; exact ⟨AlgEquiv.refl, algEquivRefl_mem_gdec K, rfl⟩
    exact Finset.card_ne_zero.2 ⟨a, this⟩
  have hcard : ‖(O.card : Ω)‖ = 1 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact hS.2.2.norm_algebraMap_eq_one _ (Nat.cast_ne_zero.2 hne)
  have hcard0 : (O.card : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at hcard; exact zero_ne_one hcard
  have e : a - (O.card : Ω)⁻¹ * ∑ b ∈ O, b = (O.card : Ω)⁻¹ * ∑ y ∈ O, (a - y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hab : ‖a - (O.card : Ω)⁻¹ * ∑ b ∈ O, b‖ ≤ R := by
    rw [e, norm_mul, norm_inv, hcard, inv_one, one_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR.le hy
  have e2 : β - (O.card : Ω)⁻¹ * ∑ b ∈ O, b = (β - a) + (a - (O.card : Ω)⁻¹ * ∑ b ∈ O, b) := by ring
  rw [e2]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hda.le hab)

def snocNondep {β : Type*} {n : ℕ} (w : Fin n → β) (x : β) : Fin (n + 1) → β := Fin.snoc (α := fun _ => β) w x

@[simp] theorem snocNondep_last {β : Type*} {n : ℕ} (w : Fin n → β) (x : β) : snocNondep w x (Fin.last n) = x := by
  simp [snocNondep]

@[simp] theorem snocNondep_castSucc {β : Type*} {n : ℕ} (w : Fin n → β) (x : β) (j : Fin n) :
    snocNondep w x j.castSucc = w j := by simp [snocNondep]

@[simp] theorem init_snocNondep {β : Type*} {n : ℕ} (w : Fin n → β) (x : β) : Fin.init (snocNondep w x) = w := by
  simp [snocNondep]

theorem snocNondep_init_last {β : Type*} {n : ℕ} (v : Fin (n + 1) → β) : snocNondep (Fin.init v) (v (Fin.last n)) = v := by
  simp [snocNondep]

section Red
variable {n : ℕ}

noncomputable def eliminateLastColumn (b : Fin (n + 1) → Fin (n + 1) → Ω) (i0 : Fin (n + 1)) : Fin n → Fin n → Ω :=
  fun k j => b (i0.succAbove k) j.castSucc -
    b (i0.succAbove k) (Fin.last n) / b i0 (Fin.last n) * b i0 j.castSucc

theorem init_sum_smul_eq_sum_smul_eliminateLastColumn (b : Fin (n + 1) → Fin (n + 1) → Ω) (i0 : Fin (n + 1)) (hc : b i0 (Fin.last n) ≠ 0)
    (e : Fin (n + 1) → Ω) (h0 : (∑ i, e i • b i) (Fin.last n) = 0) :
    Fin.init (∑ i, e i • b i) = ∑ k, e (i0.succAbove k) • eliminateLastColumn b i0 k := by
  funext j
  simp only [Fin.init, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eliminateLastColumn] at h0 ⊢
  rw [Fin.sum_univ_succAbove _ i0] at h0 ⊢
  have hs : ∑ k, e (i0.succAbove k) * b (i0.succAbove k) (Fin.last n) =
      -(e i0 * b i0 (Fin.last n)) := by linear_combination h0
  have e1 : ∑ k, e (i0.succAbove k) * (b (i0.succAbove k) j.castSucc -
        b (i0.succAbove k) (Fin.last n) / b i0 (Fin.last n) * b i0 j.castSucc) =
      ∑ k, e (i0.succAbove k) * b (i0.succAbove k) j.castSucc -
        (∑ k, e (i0.succAbove k) * b (i0.succAbove k) (Fin.last n)) / b i0 (Fin.last n) *
          b i0 j.castSucc := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [e1, hs]
  field_simp
  ring

theorem memLatticeSpan_snocNondep_zero_of_eliminateLastColumn (b : Fin (n + 1) → Fin (n + 1) → Ω) (i0 : Fin (n + 1))
    (hc : b i0 (Fin.last n) ≠ 0) (hmax : ∀ i, ‖b i (Fin.last n)‖ ≤ ‖b i0 (Fin.last n)‖)
    {w : Fin n → Ω} (hw : MemLatticeSpan (eliminateLastColumn b i0) w) : MemLatticeSpan b (snocNondep w 0) := by
  obtain ⟨d, hd, rfl⟩ := hw
  have e : snocNondep (∑ k, d k • eliminateLastColumn b i0 k) 0 = ∑ k, d k • (b (i0.succAbove k) -
      (b (i0.succAbove k) (Fin.last n) / b i0 (Fin.last n)) • b i0) := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [Finset.sum_apply, div_mul_cancel₀ _ hc]
    · simp [Finset.sum_apply, eliminateLastColumn]
  rw [e]
  refine memLatticeSpan_sum _ _ fun k _ => memLatticeSpan_smul_of_norm_le_one _ (hd k) (memLatticeSpan_sub (memLatticeSpan_self b _) (memLatticeSpan_smul_of_norm_le_one _ ?_ (memLatticeSpan_self b _)))
  rw [norm_div, div_le_one (norm_pos_iff.2 hc)]
  exact hmax _

theorem memLatticeSpan_eliminateLastColumn_init (b : Fin (n + 1) → Fin (n + 1) → Ω) (i0 : Fin (n + 1))
    (hc : b i0 (Fin.last n) ≠ 0) {v : Fin (n + 1) → Ω} (hv : MemLatticeSpan b v) (h0 : v (Fin.last n) = 0) :
    MemLatticeSpan (eliminateLastColumn b i0) (Fin.init v) := by
  obtain ⟨e, he, rfl⟩ := hv
  exact ⟨fun k => e (i0.succAbove k), fun k => he _, init_sum_smul_eq_sum_smul_eliminateLastColumn b i0 hc e h0⟩

theorem memLinearSpan_eliminateLastColumn_init (b : Fin (n + 1) → Fin (n + 1) → Ω) (i0 : Fin (n + 1))
    (hc : b i0 (Fin.last n) ≠ 0) {v : Fin (n + 1) → Ω} (hv : MemLinearSpan b v) (h0 : v (Fin.last n) = 0) :
    MemLinearSpan (eliminateLastColumn b i0) (Fin.init v) := by
  obtain ⟨e, rfl⟩ := hv
  exact ⟨fun k => e (i0.succAbove k), init_sum_smul_eq_sum_smul_eliminateLastColumn b i0 hc e h0⟩

end Red

section Core
variable (K : IntermediateField k Ω) (F : MonomialFrame K)

def IsGaloisStableSpan {n : ℕ} (b : Fin n → Fin n → Ω) : Prop :=
  ∀ σ ∈ decompositionGroup K, ∀ v v' : Fin n → Ω, MemLatticeSpan b v → (∀ j, ContinuousExtensionMapsTo K σ (v j) (v' j)) → MemLatticeSpan b v'

def IsGradedSpan {n : ℕ} {Ξ : Type} [DecidableEq Ξ] (deg : Fin n → Ξ) (b : Fin n → Fin n → Ω) : Prop :=
  ∀ χ : Ξ, ∀ v, MemLatticeSpan b v → MemLatticeSpan b (fun j => if deg j = χ then v j else 0)

def HasHomogeneousKhBasis {n : ℕ} {Ξ : Type} (deg : Fin n → Ξ) (b : Fin n → Fin n → Ω) : Prop :=
  ∃ (t : Fin n → Fin n → Ω) (lam : Fin n → ℝ),
    (∀ i j, t i j ∈ henselizationField K) ∧ (∀ i, ∃ χ : Ξ, ∀ j, deg j ≠ χ → t i j = 0) ∧ (∀ i, lam i ∈ divisibleValueGroup K) ∧
    (∀ i, MemLatticeSpan b (F.valuePow (lam i) • t i)) ∧
    (∀ v, MemLatticeSpan b v → MemLatticeSpan (fun i => F.valuePow (lam i) • t i) v)

theorem hasHomogeneousKhBasis_dim_zero {Ξ : Type} (deg : Fin 0 → Ξ) (b : Fin 0 → Fin 0 → Ω) : HasHomogeneousKhBasis K F deg b :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun v _ => ⟨fun i => i.elim0, fun i => i.elim0, funext fun j => j.elim0⟩⟩

theorem norm_xpow_addValReal_eq_norm (hS : IsStandardFramedSetup K F) {c : Ω} (hc : c ≠ 0) (hg : addValReal c ∈ divisibleValueGroup K) :
    ‖F.valuePow (addValReal c)‖ = ‖c‖ := by
  have h1 := hS.2.addValReal_valuePow _ hg
  have h2 := hS.2.valuePow_ne_zero _ hg
  unfold addValReal at h1
  have h3 : Real.log ‖F.valuePow (-Real.log ‖c‖)‖ = Real.log ‖c‖ := by linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (norm_pos_iff.2 h2)) (Set.mem_Ioi.2 (norm_pos_iff.2 hc)) h3

theorem hasHomogeneousKhBasis_succ (hS : IsStandardFramedSetup K F) (n : ℕ)
    (ih : ∀ (Ξ : Type) [DecidableEq Ξ] (deg : Fin n → Ξ) (b : Fin n → Fin n → Ω),
      (∀ v, MemLinearSpan b v) → IsGaloisStableSpan K b → IsGradedSpan deg b → HasHomogeneousKhBasis K F deg b)
    (Ξ : Type) [DecidableEq Ξ] (deg : Fin (n + 1) → Ξ) (b : Fin (n + 1) → Fin (n + 1) → Ω)
    (hsp : ∀ v, MemLinearSpan b v) (hG : IsGaloisStableSpan K b) (hgr : IsGradedSpan deg b) : HasHomogeneousKhBasis K F deg b := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, hL2, -⟩ := allStatements_of_std K F hS
  have hex : ∀ σ ∈ decompositionGroup K, ∀ h : Ω, ∃ h', ContinuousExtensionMapsTo K σ h h' := fun σ hσ h => exists_continuousExtensionMapsTo_of_isStandardSetup hS.1 hσ h

  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i (Fin.last n)‖)
    Finset.univ_nonempty
  have hmax' : ∀ i, ‖b i (Fin.last n)‖ ≤ ‖b i0 (Fin.last n)‖ := fun i => hmax i (Finset.mem_univ _)
  have hc : b i0 (Fin.last n) ≠ 0 := by
    intro h0
    obtain ⟨e, he⟩ := hsp (Pi.single (Fin.last n) 1)
    have := congrFun he (Fin.last n)
    have hz : ∀ i, b i (Fin.last n) = 0 := fun i =>
      norm_eq_zero.1 (le_antisymm (by simpa [h0] using hmax' i) (norm_nonneg _))
    simp [Finset.sum_apply, hz] at this
  obtain ⟨c, hcdef⟩ : ∃ c, b i0 (Fin.last n) = c := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hcdef ▸ hc
  have hbd : ∀ v, MemLatticeSpan b v → ‖v (Fin.last n)‖ ≤ ‖c‖ := by
    rintro v ⟨e, he, rfl⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    rw [norm_mul, ← hcdef]
    exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans (hmax' i)

  set b' := eliminateLastColumn b i0 with hb'
  have hsn : ∀ {w}, MemLatticeSpan b' w → MemLatticeSpan b (snocNondep w 0) := fun hw => memLatticeSpan_snocNondep_zero_of_eliminateLastColumn b i0 hc hmax' hw
  have hin : ∀ {v}, MemLatticeSpan b v → v (Fin.last n) = 0 → MemLatticeSpan b' (Fin.init v) :=
    fun hv h0 => memLatticeSpan_eliminateLastColumn_init b i0 hc hv h0
  have hsp' : ∀ w, MemLinearSpan b' w := by
    intro w
    have := memLinearSpan_eliminateLastColumn_init b i0 hc (hsp (snocNondep w 0)) (by simp)
    simpa using this
  have hG' : IsGaloisStableSpan K b' := by
    intro σ hσ w w' hw hww'
    have h2 := hG σ hσ _ (snocNondep w' 0) (hsn hw) (fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using continuousExtensionMapsTo_zero_zero
      · simpa using hww' j)
    simpa using hin h2 (by simp)
  let deg' : Fin n → Ξ := fun j => deg j.castSucc
  have hgr' : IsGradedSpan deg' b' := by
    intro χ w hw
    have h1 := hgr χ _ (hsn hw)
    have h2 := hin h1 (by simp)
    convert h2 using 1
    funext j
    simp [Fin.init, deg']
  obtain ⟨t', lam', hKh', hhom', hlam', hmem', hspan'⟩ := ih Ξ deg' b' hsp' hG' hgr'
  set u' : Fin n → Fin n → Ω := fun k => F.valuePow (lam' k) • t' k with hu'
  have hspu' : ∀ w, MemLinearSpan u' w :=
    fun w => memLinearSpan_trans (fun k => memLinearSpan_of_memLatticeSpan (hspan' _ (memLatticeSpan_self b' k))) (hsp' w)
  have hli : LinearIndependent Ω u' := linearIndependent_of_forall_memLinearSpan hspu'
  have hxne : ∀ k, F.valuePow (lam' k) ≠ 0 := fun k => hS.2.valuePow_ne_zero _ (hlam' k)

  obtain ⟨r, hr, hrL, hrdeg⟩ : ∃ r : Fin (n + 1) → Ω, MemLatticeSpan b r ∧ r (Fin.last n) = c ∧
      ∀ j, deg j ≠ deg (Fin.last n) → r j = 0 :=
    ⟨_, hgr (deg (Fin.last n)) _ (memLatticeSpan_self b i0), by simp [hcdef], fun j hj => by simp [hj]⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Ω, ∀ j, r j.castSucc = c * a j :=
    ⟨fun j => r j.castSucc / c, fun j => by field_simp⟩
  have hadeg : ∀ j, deg' j ≠ deg (Fin.last n) → a j = 0 := by
    intro j hj
    have := hrdeg _ hj
    rw [ha] at this
    exact (mul_eq_zero.1 this).resolve_left hc0

  have hA : ∀ σ ∈ decompositionGroup K, ∀ a' : Fin n → Ω, (∀ j, ContinuousExtensionMapsTo K σ (a j) (a' j)) →
      MemLatticeSpan b' (c • (a' - a)) := by
    intro σ hσ a' ha'
    obtain ⟨c', hc'⟩ := hex σ hσ c
    have hnc' : ‖c'‖ = ‖c‖ := gmaps_norm hσ hc'
    have hc'0 : c' ≠ 0 := by
      intro h; rw [h, norm_zero] at hnc'; exact hc0 (norm_eq_zero.1 hnc'.symm)
    have h1 : MemLatticeSpan b (snocNondep (fun j => c' * a' j) c') := hG σ hσ r _ hr (fun j => by
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [hrL, snocNondep_last]; exact hc'
      · rw [ha j, snocNondep_castSucc]; exact gmaps_mul hc' (ha' j))
    have h2 : MemLatticeSpan b ((c / c') • snocNondep (fun j => c' * a' j) c' - r) := by
      refine memLatticeSpan_sub (memLatticeSpan_smul_of_norm_le_one _ ?_ h1) hr
      rw [norm_div, hnc', div_self (norm_ne_zero_iff.2 hc0)]
    have h3 := hin h2 (by simp [hrL, div_mul_cancel₀ _ hc'0])
    convert h3 using 1
    funext j
    simp only [Fin.init, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, snocNondep_castSucc, ha j]
    field_simp

  obtain ⟨α, hα⟩ := hspu' a
  set β : Fin n → Ω := fun k => α k * F.valuePow (lam' k) with hβ
  have haβ : a = ∑ k, β k • t' k := by
    rw [hα]; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hu', hβ, smul_smul]

  have hsd : ∀ k, ∃ bk ∈ henselizationField K, ‖β k - bk‖ ≤ ‖F.valuePow (lam' k)‖ / ‖c‖ := by
    intro k
    refine exists_mem_kh_norm_sub_le_of_continuousExtensionMapsTo_norm_sub_le hS.1 hL2 (β k) _ (div_pos (norm_pos_iff.2 (hxne k)) (norm_pos_iff.2 hc0)) ?_
    intro σ hσ β' hβ'
    choose g hg using hex σ hσ
    have hgk : g (β k) = β' := continuousExtensionMapsTo_right_unique_of_mem_gdec hσ (hg _) hβ'
    have hga : ∀ j, ContinuousExtensionMapsTo K σ (a j) ((∑ l, g (β l) • t' l) j) := by
      intro j
      rw [haβ]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact gmaps_sum _ fun l _ => gmaps_mul (hg _) (gmaps_const hL2 hσ (hL2.1 (hKh' l j)))
    obtain ⟨γ, hγ, hγe⟩ := hspan' _ (hA σ hσ _ hga)
    have hid : c • ((∑ l, g (β l) • t' l) - a) =
        ∑ l, (c * (g (β l) - β l) / F.valuePow (lam' l)) • u' l := by
      rw [haβ, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hu']
      rw [← sub_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (hxne l)]
    have hk := hγ k
    rw [coeff_eq_of_sum_smul_eq_of_linearIndependent hli (hγe.symm.trans hid) k, hgk, norm_div, norm_mul,
      div_le_one (norm_pos_iff.2 (hxne k))] at hk
    rw [le_div_iff₀ (norm_pos_iff.2 hc0)]
    linarith [mul_comm ‖c‖ ‖β' - β k‖]
  choose bh hbh hbd' using hsd

  set w0 : Fin n → Ω := ∑ k, bh k • t' k with hw0
  set w : Fin n → Ω := fun j => if deg' j = deg (Fin.last n) then w0 j else 0 with hw
  have hwKh : ∀ j, w j ∈ henselizationField K := by
    intro j
    simp only [hw]
    split_ifs
    · simp only [hw0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_mem_kh _ _ fun l _ => mul_mem_kh (hbh l) (hKh' l j)
    · exact zero_mem_kh
  have hcw : MemLatticeSpan b' (c • (a - w)) := by
    have h1 : MemLatticeSpan b' (c • (a - w0)) := by
      have e : c • (a - w0) = ∑ l, (c * (β l - bh l) / F.valuePow (lam' l)) • u' l := by
        rw [haβ, hw0, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [hu']
        rw [← sub_smul, smul_smul, smul_smul, div_mul_cancel₀ _ (hxne l)]
      rw [e]
      refine memLatticeSpan_trans (fun l => hmem' l) ⟨_, fun l => ?_, rfl⟩
      rw [norm_div, norm_mul, div_le_one (norm_pos_iff.2 (hxne l))]
      have := hbd' l
      rw [le_div_iff₀ (norm_pos_iff.2 hc0)] at this
      linarith [mul_comm ‖c‖ ‖β l - bh l‖]
    have h2 := hgr' (deg (Fin.last n)) _ h1
    convert h2 using 1
    funext j
    simp only [hw, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs with hj
    · rfl
    · rw [hadeg j hj]; simp

  have hvc : addValReal c ∈ divisibleValueGroup K := hD1.1 c hc0
  have hxc : ‖F.valuePow (addValReal c)‖ = ‖c‖ := norm_xpow_addValReal_eq_norm K F hS hc0 hvc
  have hxc0 : F.valuePow (addValReal c) ≠ 0 := hS.2.valuePow_ne_zero _ hvc
  have hlast : MemLatticeSpan b (F.valuePow (addValReal c) • snocNondep w 1) := by
    have e : F.valuePow (addValReal c) • snocNondep w 1 = (F.valuePow (addValReal c) / c) • (r - snocNondep (c • (a - w)) 0) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [hrL, div_mul_cancel₀ _ hc0]
      · simp only [Pi.smul_apply, Pi.sub_apply, snocNondep_castSucc, smul_eq_mul, ha j]
        field_simp
        ring
    rw [e]
    refine memLatticeSpan_smul_of_norm_le_one _ ?_ (memLatticeSpan_sub hr (hsn hcw))
    rw [norm_div, hxc, div_self (norm_ne_zero_iff.2 hc0)]
  refine ⟨snocNondep (fun k => snocNondep (t' k) 0) (snocNondep w 1), snocNondep lam' (addValReal c), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using one_mem_kh
      · simpa using hwKh j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using zero_mem_kh
      · simpa using hKh' i j
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine ⟨deg (Fin.last n), fun j hj => ?_⟩
      refine Fin.lastCases (fun h => absurd rfl h) (fun j hj => ?_) j hj
      simp only [snocNondep_last, snocNondep_castSucc, hw]
      exact if_neg hj
    · obtain ⟨χ, hχ⟩ := hhom' i
      refine ⟨χ, fun j hj => ?_⟩
      refine Fin.lastCases (fun _ => by simp) (fun j hj => ?_) j hj
      simp only [snocNondep_castSucc]
      exact hχ j hj
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hvc
    · simpa using hlam' i
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hlast
    · have e : F.valuePow (snocNondep lam' (addValReal c) i.castSucc) • snocNondep (fun k => snocNondep (t' k) 0) (snocNondep w 1) i.castSucc =
          snocNondep (F.valuePow (lam' i) • t' i) 0 := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      rw [e]
      exact hsn (hmem' i)
  · intro v hv
    set U : Fin (n + 1) → Fin (n + 1) → Ω :=
      fun i => F.valuePow (snocNondep lam' (addValReal c) i) • snocNondep (fun k => snocNondep (t' k) 0) (snocNondep w 1) i with hU
    have hUl : U (Fin.last n) = F.valuePow (addValReal c) • snocNondep w 1 := by simp [hU]
    have hUc : ∀ i, U i.castSucc = snocNondep (u' i) 0 := by
      intro i; funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [hU, hu']
    have hsnU : ∀ {z}, MemLatticeSpan u' z → MemLatticeSpan U (snocNondep z 0) := by
      rintro z ⟨d, hd, rfl⟩
      refine ⟨snocNondep d 0, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hd]
      · rw [Fin.sum_univ_castSucc]
        simp only [snocNondep_last, zero_smul, add_zero, snocNondep_castSucc, hUc]
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Finset.sum_apply]
    set μ : Ω := v (Fin.last n) / F.valuePow (addValReal c) with hμ
    have hμn : ‖μ‖ ≤ 1 := by
      rw [hμ, norm_div, hxc, div_le_one (norm_pos_iff.2 hc0)]
      exact hbd v hv
    have hv' : MemLatticeSpan b (v - μ • (F.valuePow (addValReal c) • snocNondep w 1)) := memLatticeSpan_sub hv (memLatticeSpan_smul_of_norm_le_one _ hμn hlast)
    have hv'0 : (v - μ • (F.valuePow (addValReal c) • snocNondep w 1)) (Fin.last n) = 0 := by
      simp [hμ, div_mul_cancel₀ _ hxc0]
    have h1 := hsnU (hspan' _ (hin hv' hv'0))
    have e : v = snocNondep (Fin.init (v - μ • (F.valuePow (addValReal c) • snocNondep w 1))) 0 + μ • U (Fin.last n) := by
      rw [hUl]
      conv_lhs => rw [← sub_add_cancel v (μ • (F.valuePow (addValReal c) • snocNondep w 1))]
      congr 1
      conv_lhs => rw [← snocNondep_init_last (v - μ • (F.valuePow (addValReal c) • snocNondep w 1)), hv'0]
    rw [e]
    exact memLatticeSpan_add h1 (memLatticeSpan_smul_of_norm_le_one _ hμn (memLatticeSpan_self U _))

theorem hasHomogeneousKhBasis_of_isGaloisStableSpan_of_isGradedSpan (hS : IsStandardFramedSetup K F) : ∀ (n : ℕ) (Ξ : Type) [DecidableEq Ξ] (deg : Fin n → Ξ)
    (b : Fin n → Fin n → Ω), (∀ v, MemLinearSpan b v) → IsGaloisStableSpan K b → IsGradedSpan deg b → HasHomogeneousKhBasis K F deg b := by
  intro n
  induction n with
  | zero => intro Ξ _ deg b _ _ _; exact hasHomogeneousKhBasis_dim_zero K F deg b
  | succ n ih => intro Ξ _ deg b hsp hG hgr; exact hasHomogeneousKhBasis_succ K F hS n ih Ξ deg b hsp hG hgr

end Core

section Final

theorem l4_L4St_by_pivot_induction (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.StableLatticeHasHomogeneousBasis K F := by
  intro hS q Ξ _ deg P hP hGP hGrP
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hL2, -⟩ := allStatements_of_std K F hS
  let b : Fin q → Fin q → Ω := fun i => P i
  have hrow : ∀ (A : Matrix (Fin q) (Fin q) Ω) (i : Fin q), (A * P) i = ∑ j, A i j • b j := by
    intro A i; funext l; simp [b, Matrix.mul_apply, Finset.sum_apply]
  have hmemA : ∀ A : Matrix (Fin q) (Fin q) Ω, Statement.IsIntegralMatrix A → ∀ i, MemLatticeSpan b ((A * P) i) :=
    fun A hA i => ⟨A i, fun j => hA i j, hrow A i⟩
  have hsp : ∀ v, MemLinearSpan b v := by
    intro v
    refine ⟨Matrix.vecMul v P⁻¹, ?_⟩
    have : Matrix.vecMul (Matrix.vecMul v P⁻¹) P = v := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP, Matrix.vecMul_one]
    rw [← Matrix.vecMul_eq_sum, this]
  have hG : IsGaloisStableSpan K b := by
    rintro σ hσ v v' ⟨c, hc, hv⟩ hvv'
    choose g hg using fun h => exists_continuousExtensionMapsTo_of_isStandardSetup hS.1 hσ h
    let P' : Matrix (Fin q) (Fin q) Ω := Matrix.of fun i j => g (P i j)
    have hint := hGP σ hσ P' (fun i j => hg _)
    have hv' : v' = ∑ i, g (c i) • P' i := by
      funext j
      refine (continuousExtensionMapsTo_right_unique_of_mem_gdec hσ (hvv' j) ?_)
      rw [hv]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, P', Matrix.of_apply]
      exact gmaps_sum _ fun i _ => gmaps_mul (hg _) (hg _)
    have hP' : ∀ i, MemLatticeSpan b (P' i) := by
      intro i
      have := hmemA _ hint i
      rwa [Matrix.nonsing_inv_mul_cancel_right P _ hP] at this
    rw [hv']
    exact memLatticeSpan_sum _ _ fun i _ => memLatticeSpan_smul_of_norm_le_one _ (by rw [gmaps_norm hσ (hg _)]; exact hc i) (hP' i)
  have hgr : IsGradedSpan deg b := by
    rintro χ v ⟨c, hc, rfl⟩
    let D : Matrix (Fin q) (Fin q) Ω := Matrix.diagonal fun l => if deg l = χ then (1 : Ω) else 0
    have hPD : ∀ i, MemLatticeSpan b ((P * D) i) := by
      intro i
      have := hmemA _ (hGrP χ) i
      rwa [Matrix.nonsing_inv_mul_cancel_right P _ hP] at this
    have e : (fun j => if deg j = χ then (∑ i, c i • b i) j else 0) = ∑ i, c i • (P * D) i := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b, D, Matrix.mul_diagonal]
      split_ifs <;> simp
    rw [e]
    exact memLatticeSpan_sum _ _ fun i _ => memLatticeSpan_smul_of_norm_le_one _ (hc i) (hPD i)
  obtain ⟨t, lam, hKh, hhom, hlam, hmem, hspan⟩ := hasHomogeneousKhBasis_of_isGaloisStableSpan_of_isGradedSpan K F hS q Ξ deg b hsp hG hgr
  let T : Matrix (Fin q) (Fin q) Ω := Matrix.of t
  let DT : Matrix (Fin q) (Fin q) Ω := Matrix.diagonal (fun i => F.valuePow (lam i)) * T
  have hDT : ∀ i, DT i = F.valuePow (lam i) • t i := by
    intro i; funext l; simp [DT, T, Matrix.diagonal_mul]
  choose C' hC'1 hC'2 using hmem
  let C'' : Matrix (Fin q) (Fin q) Ω := Matrix.of C'
  have e1 : DT = C'' * P := by
    ext i l
    rw [hDT, hC'2 i]
    simp [C'', b, Matrix.mul_apply, Finset.sum_apply]
  choose C hC1 hC2 using fun i => hspan (P i) (memLatticeSpan_self b i)
  let Cm : Matrix (Fin q) (Fin q) Ω := Matrix.of C
  have e2 : P = Cm * DT := by
    ext i l
    have := congrFun (hC2 i) l
    rw [this]
    simp [Cm, Matrix.mul_apply, Finset.sum_apply, hDT]
  have e3 : Cm * C'' = 1 := by
    have h : Cm * C'' * P = P := by rw [Matrix.mul_assoc, ← e1, ← e2]
    calc Cm * C'' = Cm * C'' * P * P⁻¹ := (Matrix.mul_nonsing_inv_cancel_right P _ hP).symm
      _ = 1 := by rw [h, Matrix.mul_nonsing_inv _ hP]
  have hdet3 : Cm.det * C''.det = 1 := by rw [← Matrix.det_mul, e3, Matrix.det_one]
  have hC''0 : C''.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet3
  have hDTu : IsUnit DT.det := by
    rw [e1, Matrix.det_mul]
    exact (isUnit_iff_ne_zero.2 hC''0).mul hP
  have hTu : IsUnit T.det := by
    have h := hDTu
    simp only [DT, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  refine ⟨T, lam, hTu, fun i l => hKh i l, fun i => hhom i, hlam, ?_, ?_⟩
  · have : DT * P⁻¹ = C'' := by rw [e1, Matrix.mul_nonsing_inv_cancel_right P _ hP]
    show Statement.IsIntegralMatrix (DT * P⁻¹)
    rw [this]; exact fun i j => hC'1 i j
  · have : P * DT⁻¹ = Cm := by rw [e2, Matrix.mul_nonsing_inv_cancel_right DT _ hDTu]
    show Statement.IsIntegralMatrix (P * DT⁻¹)
    rw [this]; exact fun i j => hC1 i j

end Final

end Foliation.AllRanks.Local.TerminalCase

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.TerminalCase.l4_L4St (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.StableLatticeHasHomogeneousBasis K F :=
  TerminalCase.l4_L4St_by_pivot_induction K F

end Foliation.AllRanks.Local.GoodLocus
