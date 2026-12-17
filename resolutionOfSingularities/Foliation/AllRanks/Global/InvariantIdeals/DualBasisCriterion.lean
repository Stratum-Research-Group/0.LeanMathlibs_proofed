import Foliation.AllRanks.Global.InvariantIdeals.DoubleDualityOfLattices
import Foliation.AllRanks.Global.InvariantIdeals.PreGoodUnionAndDualLattice
import Foliation.AllRanks.Global.InvariantIdeals.FiniteDimensionalFoliation

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts
open Statement.CompleteModels

lemma exists_common_lower_bound {ι : Type*} [Fintype ι] (n : ι → ℤ) : ∃ M : ℤ, M ≤ 0 ∧ ∀ i, M ≤ n i := by
  classical
  refine ⟨-(∑ i, |n i|), ?_, fun i => ?_⟩
  · have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (n i))
    linarith
  · have h1 := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => abs_nonneg (n i)) (Finset.mem_univ i)
    have h2 := neg_abs_le (n i)
    linarith

lemma exists_le_val {L : Type*} [Field L] (μ : AddValuation L (WithTop ℤ)) (x : L) :
    ∃ n : ℤ, (n : WithTop ℤ) ≤ μ x := by
  cases h : μ x with
  | top => exact ⟨0, le_top⟩
  | coe n => exact ⟨n, le_rfl⟩

section Bound

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem restrictDerivationFun_bounded_on_fg (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (θ : Derivation k E E)
    (hθ : θ ∈ derivationsPreserving K') (A : Subalgebra k K') (hfg : A.FG) (hAO : ∀ a ∈ A, 0 ≤ μ a) :
    ∃ M : ℤ, M ≤ 0 ∧ ∀ a ∈ A, (M : WithTop ℤ) ≤ μ (restrictDerivationFun K' θ hθ a) := by
  classical
  obtain ⟨t, ht⟩ := hfg
  choose n hn using fun g : t => exists_le_val μ (restrictDerivationFun K' θ hθ g)
  obtain ⟨M, hM0, hM⟩ := exists_common_lower_bound n
  refine ⟨M, hM0, fun a ha => ?_⟩
  rw [← ht] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    exact le_trans (by exact_mod_cast hM ⟨x, Finset.mem_coe.1 hx⟩) (hn ⟨x, Finset.mem_coe.1 hx⟩)
  | algebraMap r =>
    have : restrictDerivationFun K' θ hθ (algebraMap k K' r) = 0 := by
      apply Subtype.ext
      have h' : ((algebraMap k K' r : K') : E) = algebraMap k E r := rfl
      show θ ((algebraMap k K' r : K') : E) = 0
      rw [h', Derivation.map_algebraMap]
    rw [this, AddValuation.map_zero]
    exact le_top
  | add x y _ _ ihx ihy =>
    have : restrictDerivationFun K' θ hθ (x + y) = restrictDerivationFun K' θ hθ x + restrictDerivationFun K' θ hθ y := by
      apply Subtype.ext
      show θ ((x + y : K') : E) = θ (x : E) + θ (y : E)
      rw [IntermediateField.coe_add, map_add]
    rw [this]
    exact le_trans (le_min ihx ihy) (AddValuation.map_add μ _ _)
  | mul x y hx hy ihx ihy =>
    rw [restrictDerivationFun_mul]
    have hx0 : 0 ≤ μ x := hAO x (ht ▸ hx)
    have hy0 : 0 ≤ μ y := hAO y (ht ▸ hy)
    refine le_trans (le_min ?_ ?_) (AddValuation.map_add μ _ _)
    · rw [AddValuation.map_mul]
      have := add_le_add hx0 ihy
      rwa [zero_add] at this
    · rw [AddValuation.map_mul]
      have := add_le_add hy0 ihx
      rwa [zero_add] at this

theorem restrictDerivationFun_bounded_on_valuationRing (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') :
    ∃ M : ℤ, ∀ x : K', 0 ≤ μ x → (M : WithTop ℤ) ≤ μ (restrictDerivationFun K' θ hθ x) := by
  obtain ⟨_, _, A, hfg, _, _, P, hP, _, hloc⟩ := hdiv
  have h1P : (1 : A) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hAO : ∀ a ∈ A, 0 ≤ μ a := by
    intro a ha
    have : a ∈ localizationSet k A P := ⟨⟨a, ha⟩, 1, h1P, by simp⟩
    rw [← hloc] at this
    exact this
  obtain ⟨M, _, hM⟩ := restrictDerivationFun_bounded_on_fg K' μ θ hθ A hfg hAO
  refine ⟨M, fun x hx => ?_⟩
  have hx' : x ∈ localizationSet k A P := by
    rw [← hloc]
    exact hx
  obtain ⟨a, b, hb, hxab⟩ := hx'
  have hb0 : (b : K') ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
  have hbO : 0 ≤ μ (b : K') := hAO b b.2
  have hbi : 0 ≤ μ (b : K')⁻¹ := by
    have : (b : K')⁻¹ ∈ localizationSet k A P := ⟨1, b, hb, by simp⟩
    rw [← hloc] at this
    exact this
  have hb_zero : μ (b : K') = 0 := by
    rw [AddValuation.map_inv] at hbi
    cases h : μ (b : K') with
    | top => exact absurd ((AddValuation.top_iff μ).1 h) hb0
    | coe n =>
      rw [h] at hbO hbi
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at hbi
      have e1 : (0 : ℤ) ≤ n := by exact_mod_cast hbO
      have e2 : (0 : ℤ) ≤ -n := by exact_mod_cast hbi
      exact_mod_cast (by omega : n = 0)
  have hD : restrictDerivationFun K' θ hθ x = (restrictDerivationFun K' θ hθ a - x * restrictDerivationFun K' θ hθ b) / b := by
    have h1 : (a : K') = x * b := by
      rw [hxab]
      field_simp
    have h2 := restrictDerivationFun_mul K' θ hθ x b
    rw [← h1] at h2
    field_simp
    linear_combination -h2
  rw [hD, AddValuation.map_div, hb_zero, sub_zero]
  refine le_trans (le_min (hM a a.2) ?_) (AddValuation.map_sub μ _ _)
  rw [AddValuation.map_mul]
  have := add_le_add hx (hM b b.2)
  rwa [zero_add] at this

theorem restrictDerivationFun_dlog_bounded (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (θ : Derivation k E E) (hθ : θ ∈ derivationsPreserving K') :
    ∃ N : ℤ, ∀ f : K', f ≠ 0 → (N : WithTop ℤ) ≤ μ (restrictDerivationFun K' θ hθ f / f) := by
  obtain ⟨M, hM⟩ := restrictDerivationFun_bounded_on_valuationRing K' μ hdiv θ hθ
  obtain ⟨u, hu⟩ := hdiv.2.1 (1 - M)
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  let D' : K' → K' := fun x => u * restrictDerivationFun K' θ hθ x
  have hmul : ∀ x y, D' (x * y) = x * D' y + y * D' x := by
    intro x y
    simp only [D', restrictDerivationFun_mul]
    ring
  have hD'O : ∀ x, 0 ≤ μ x → 0 < μ (D' x) := by
    intro x hx
    have h1 := hM x hx
    simp only [D']
    rw [AddValuation.map_mul, hu]
    cases h : μ (restrictDerivationFun K' θ hθ x) with
    | top => simp
    | coe n =>
      rw [h] at h1
      have : M ≤ n := by exact_mod_cast h1
      rw [← WithTop.coe_add]
      exact_mod_cast (by omega : (0 : ℤ) < 1 - M + n)
  have hdl := val_dlog_nonneg μ D' hmul (fun x hx => le_of_lt (hD'O x hx)) (fun x hx => hD'O x (le_of_lt hx)) s hs
  refine ⟨M - 1, fun f hf => ?_⟩
  have h2 := hdl f hf
  simp only [D'] at h2
  rw [mul_div_assoc, AddValuation.map_mul, hu] at h2
  cases h : μ (restrictDerivationFun K' θ hθ f / f) with
  | top => exact le_top
  | coe n =>
    rw [h, ← WithTop.coe_add] at h2
    have : (0 : ℤ) ≤ 1 - M + n := by exact_mod_cast h2
    exact_mod_cast (by omega : M - 1 ≤ n)

end Bound

theorem dual_mem_of_lmu_le_span (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    {ρ : ℕ} (δ : Fin ρ → Derivation k E E) (hδ : ∀ i, δ i ∈ extendedFoliation K F ∧ δ i ∈ derivationsPreserving K')
    (hind : LinearIndependent E δ) (hL : foliationValuationLattice K F K' μ ⊆ derivationSpan (valuationRingIn K' μ) (Set.range δ)) :
    ∀ j, DualVectorMemLogFormSpan K' μ δ j := by
  classical
  intro j
  obtain ⟨s, hs⟩ := hdiv.2.1 1
  choose Nf hNf using fun i => restrictDerivationFun_dlog_bounded K' μ hdiv (δ i) (hδ i).2
  obtain ⟨N, -, hN⟩ := exists_common_lower_bound Nf
  let Gf : K' → Fin ρ → K' := fun f i => restrictDerivationFun K' (δ i) (hδ i).2 f / f
  let S : Set (Fin ρ → K') := {g | ∃ f : K', f ≠ 0 ∧ g = Gf f}
  have hSb : ∀ g ∈ S, ∀ i, ((N : ℤ) : WithTop ℤ) ≤ μ (g i) := by
    rintro _ ⟨f, hf, rfl⟩ i
    exact le_trans (by exact_mod_cast hN i) (hNf i f hf)
  have hdual : ∀ a : Fin ρ → K', (∀ g ∈ S, 0 ≤ μ (∑ i, a i * g i)) →
      0 ≤ μ (∑ i, a i * (if i = j then (1 : K') else 0)) := by
    intro a ha
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    let θ : Derivation k E E := ∑ i, (a i : E) • δ i
    have hθF : θ ∈ extendedFoliation K F := Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hδ i).1)
    have hθP : θ ∈ derivationsPreserving K' := by
      intro x hx
      show (∑ i, (a i : E) • δ i) x ∈ K'
      rw [derivation_finsetSum_apply]
      refine K'.sum_mem (fun i _ => ?_)
      rw [Derivation.smul_apply, smul_eq_mul]
      exact K'.mul_mem (a i).2 ((hδ i).2 x hx)
    have hθL : θ ∈ foliationValuationLattice K F K' μ := by
      rw [lmu_eq_dlog_mem k E K F K' μ hdiv]
      refine ⟨hθF, hθP, fun f hf hf0 => ?_⟩
      have hf0' : (⟨f, hf⟩ : K') ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
      have heq : θ f / f = ((∑ i, a i * Gf ⟨f, hf⟩ i : K') : E) := by
        show (∑ i, (a i : E) • δ i) f / f = _
        rw [IntermediateField.coe_sum, derivation_finsetSum_apply, Finset.sum_div]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, mul_div_assoc]
        rfl
      rw [heq]
      exact ⟨Subtype.prop _, ha _ ⟨⟨f, hf⟩, hf0', rfl⟩⟩
    obtain ⟨n, c, δ', hc, hδ', hθeq⟩ := hL hθL
    choose σ hσ using hδ'
    let b : Fin ρ → E := fun i => ∑ l, if σ l = i then c l else 0
    have hb : θ = ∑ i, b i • δ i := by
      rw [hθeq]
      simp only [b, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp [hσ]
    have hzero : ∑ i, ((a i : E) - b i) • δ i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hb]
      exact sub_self _
    have hj := (Fintype.linearIndependent_iff.1 hind) _ hzero j
    have hbj : b j ∈ valuationRingIn K' μ := valuationRingIn_sum K' μ _ _ (fun l _ => by
      split_ifs
      · exact hc l
      · exact valuationRingIn_zero K' μ)
    rw [sub_eq_zero] at hj
    rw [← hj] at hbj
    obtain ⟨_, hv⟩ := hbj
    exact hv
  obtain ⟨n, c, g, hc, hg, hφ⟩ := mem_valuationSpan_of_double_dual μ s hs ρ S N hSb _ hdual
  choose f hf0 hfg using hg
  refine ⟨n, fun l => (c l : E), fun l => (f l : E), fun l => ⟨(c l).2, hc l⟩,
    fun l => ⟨(f l).2, fun h => hf0 l (Subtype.ext h)⟩, fun i => ?_⟩
  have h1 := congrArg (fun x : K' => (x : E)) (congrFun hφ i)
  simp only [sum_smul_apply] at h1
  have hterm : ∀ l, ((c l * g l i : K') : E) = (c l : E) * (δ i (f l) / f l) := by
    intro l
    rw [hfg l, IntermediateField.coe_mul, IntermediateField.coe_div]
    rfl
  calc ∑ l, (c l : E) * (δ i (f l) / f l) = ((∑ l, c l * g l i : K') : E) := by
        rw [IntermediateField.coe_sum]
        exact Finset.sum_congr rfl (fun l _ => (hterm l).symm)
    _ = if i = j then 1 else 0 := by
        rw [← h1]
        split_ifs <;> simp

theorem dualBasisCriterion : LatticeInSpanIffDualInLogForms.{u} := by
  intro k E _ _ _ _ _ _ K hK F K' hKK' μ hdiv δ hδ hind
  exact ⟨dual_mem_of_lmu_le_span k E K F K' μ hdiv δ hδ hind, lmu_le_span_of_dual_mem_general k E K hK F K' hKK' μ hdiv δ hδ hind⟩

theorem lmuDualDescription : LatticeDualInLogForms.{u} := lmuDualDescription_of_dualBasisCriterion dualBasisCriterion

end Foliation.AllRanks.Global.InvariantIdeals
