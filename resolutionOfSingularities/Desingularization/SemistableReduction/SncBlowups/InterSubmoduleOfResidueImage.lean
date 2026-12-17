import Desingularization.SemistableReduction.SncBlowups.RadicalOfProductDivPow
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_div_pow_of_mem_adjoin {O : Subalgebra k K} {J : Submodule O K} {j : K} (hj : j ∈ J) (hj0 : j ≠ 0) {z : K}
    (hz : z ∈ Algebra.adjoin k ((O : Set K) ∪ (fun f => f / j) '' (J : Set K))) :
    ∃ n₀, ∀ n ≥ n₀, ∃ g ∈ J ^ n, z = g / j ^ n := by
  obtain ⟨m, g, hg, rfl⟩ := exists_eq_div_pow_of_mem_adjoin_div hj hj0 z hz
  refine ⟨m, fun n hn => ⟨g * j ^ (n - m), ?_, ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]; exact Submodule.mul_mem_mul hg (Submodule.pow_mem_pow _ hj d)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, pow_add]; field_simp

theorem mem_nonUnits_of_mem_span_nonUnits {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) : ∀ z ∈ Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ), z ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact zero_mem_nonUnits ξ
  | add x y _ _ a b => exact add_mem_nonUnits hξ a b
  | smul r x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_nonUnits r.2 hx

theorem mem_nonUnits_of_mem_span_nonUnits_sq {ξ : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) :
    ∀ z ∈ Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ), z ∈ Desingularization.LogRegularModels.nonUnits ξ := by
  intro z hz
  refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun x y a b => add_mem_nonUnits hξ a b)
  rw [mul_comm]; exact mul_mem_nonUnits (mem_nonUnits_of_mem_span_nonUnits hξ b hb).1 (mem_nonUnits_of_mem_span_nonUnits hξ a ha)

theorem prod_mem_pow_card {O : Subalgebra k K} {J : Submodule O K} {ι : Type*} (s : Finset ι) (a : ι → K) {M : ℕ}
    (h : ∀ i ∈ s, a i ∈ J ^ M) : ∏ i ∈ s, a i ∈ J ^ (M * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero]; exact mem_one_of_mem (O.one_mem)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_add, mul_one, add_comm, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self i s)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (a : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (a i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitIn_mul (h i (Finset.mem_insert_self i s)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem exists_mul_mem_interSubmodule_of_nonUnits_le_span {O ξ B : Subalgebra k K} (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ) {Jset : Set K} {j : K} {r : ℕ}
    (x : Fin r → K) (hcl0 : ∀ h ∈ O, h ∈ Desingularization.LogRegularModels.nonUnits ξ → h ∈ Desingularization.LogRegularModels.spanIn ξ (Set.range x)) (y : Fin 0 → K) :
    ∀ h ∈ nonUnitSpan O ξ, ∃ (σ : K) (α : Fin 0 → K) (N : ℕ), σ ∈ Submodule.span O Jset ^ N ∧
      (∀ l, α l ∈ Submodule.span O Jset ^ N) ∧ Desingularization.LogRegularModels.IsUnitIn B (σ / j ^ N) ∧
      σ * h - ∑ l, α l * y l ∈ interSubmodule hOξ (nonUnitSpan O ξ) (maximalIdealSqSupSpan ξ x) := by
  intro h hh
  refine ⟨1, fun l => l.elim0, 0, by rw [pow_zero]; exact mem_one_of_mem O.one_mem, fun l => l.elim0,
    by rw [pow_zero, div_one]; exact isUnitIn_one B, ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_mul]
  have := (mem_nonUnitSpan hξ hOξ).1 hh
  exact ⟨hh, Submodule.mem_sup_right (hcl0 h this.1 this.2)⟩

theorem sub_mem_nonUnits_of_map_eq {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) {a b : ξ} (h : ρ a = ρ b) :
    (a : K) - b ∈ Desingularization.LogRegularModels.nonUnits ξ :=
  ⟨ξ.sub_mem a.2 b.2, (hρ.2 (a - b)).1 (by rw [map_sub, h, sub_self])⟩

theorem exists_mul_sub_sum_mem_interSubmodule_of_residueImage {O ξ B : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hρ : IsResidueMap ξ ρ) (hξ : IsLocalSubalgebra ξ) (hOξ : O ≤ ξ)
    (hBξ : B ≤ ξ) {Jset : Set K} (hJO : Jset ⊆ O) {j : K} (hjJ : j ∈ Jset) (hj : Desingularization.LogRegularModels.IsUnitIn ξ j)
    (hcl2 : ∀ z ∈ B, ∃ n ∈ blowupChart O Jset j, ∃ s ∈ blowupChart O Jset j, Desingularization.LogRegularModels.IsUnitIn B s ∧ z - n / s ∈ closureIdeal ξ B)
    {c : ℕ} (f : Fin c → K) (hf : ∀ i, f i ∈ closureIdeal ξ O)
    (hα : ∀ h ∈ closureIdeal ξ O, ∃ α : Fin c → ξ, (∀ i, ρ (α i) ∈ residueImage ρ B) ∧ h - ∑ i, (α i : K) * f i ∈
      ((Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) : Submodule ξ K) : Set K))
    {r : ℕ} (x : Fin r → K) :
    ∀ h ∈ nonUnitSpan O ξ, ∃ (σ : K) (α : Fin c → K) (N : ℕ), σ ∈ Submodule.span O Jset ^ N ∧
      (∀ l, α l ∈ Submodule.span O Jset ^ N) ∧ Desingularization.LogRegularModels.IsUnitIn B (σ / j ^ N) ∧
      σ * h - ∑ l, α l * f l ∈ interSubmodule hOξ (nonUnitSpan O ξ) (maximalIdealSqSupSpan ξ x) := by
  intro h hh
  have hh' := (mem_nonUnitSpan hξ hOξ).1 hh
  obtain ⟨α, hαT, hαm⟩ := hα h ⟨hh'.1, fun _ => hh'.2⟩
  have hw : ∀ i, ∃ w : ξ, (w : K) ∈ B ∧ ρ w = ρ (α i) := fun i => mem_residueImage.1 (hαT i)
  choose w hwB hwρ using hw
  have hns : ∀ i, ∃ n ∈ blowupChart O Jset j, ∃ s ∈ blowupChart O Jset j, Desingularization.LogRegularModels.IsUnitIn B s ∧ (w i : K) - n / s ∈ closureIdeal ξ B :=
    fun i => hcl2 _ (hwB i)
  choose n hn s hs hsU hcl using hns
  have hjJ' : j ∈ Submodule.span O Jset := Submodule.subset_span hjJ
  have hj0 := hj.2.1
  have hJ1 : Submodule.span O Jset ≤ 1 := Submodule.span_le.2 fun f hf => mem_one_of_mem (hJO hf)
  have hJO' : ∀ N, ∀ z ∈ Submodule.span O Jset ^ N, z ∈ O := fun N z hz =>
    mem_of_mem_one (pow_le_one_of_le_one hJ1 N hz)
  choose Mn hMn using fun i => exists_eq_div_pow_of_mem_adjoin hjJ' hj0 (hn i)
  choose Ms hMs using fun i => exists_eq_div_pow_of_mem_adjoin hjJ' hj0 (hs i)
  set M := Finset.univ.sup (fun i => max (Mn i) (Ms i))
  have hMi : ∀ i, Mn i ≤ M ∧ Ms i ≤ M := fun i =>
    ⟨(le_max_left _ _).trans (Finset.le_sup (f := fun i => max (Mn i) (Ms i)) (Finset.mem_univ i)),
     (le_max_right _ _).trans (Finset.le_sup (f := fun i => max (Mn i) (Ms i)) (Finset.mem_univ i))⟩
  choose ν hνJ hνe using fun i => hMn i M (hMi i).1
  choose sg hsgJ hsge using fun i => hMs i M (hMi i).2
  have hjM : j ^ M ≠ 0 := pow_ne_zero _ hj0
  have hsgU : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (sg i) := by
    intro i
    have e1 : sg i = s i * j ^ M := by rw [hsge i, div_mul_cancel₀ _ hjM]
    rw [e1]; exact isUnitIn_mul (isUnitIn_of_le hBξ (hsU i)) (isUnitIn_pow hj M)
  refine ⟨∏ i, sg i, fun l => ν l * ∏ i ∈ Finset.univ.erase l, sg i, M * c, ?_, fun l => ?_, ?_, ?_⟩
  · have := prod_mem_pow_card (J := Submodule.span O Jset) Finset.univ sg (M := M) (fun i _ => hsgJ i)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · have hcard : (Finset.univ.erase l).card = c - 1 := by simp
    have := prod_mem_pow_card (J := Submodule.span O Jset) (Finset.univ.erase l) sg (M := M) (fun i _ => hsgJ i)
    rw [hcard] at this
    have hc : M * c = M + M * (c - 1) := by
      have : c - 1 + 1 = c := by have := l.pos; omega
      calc M * c = M * (c - 1 + 1) := by rw [this]
        _ = M + M * (c - 1) := by ring
    rw [hc, pow_add]; exact Submodule.mul_mem_mul (hνJ l) this
  · have e1 : (∏ i, sg i) / j ^ (M * c) = ∏ i, s i := by
      simp only [hsge]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    rw [e1]; exact isUnitIn_prod _ _ fun i _ => hsU i
  · have hσO : (∏ i, sg i) ∈ O := Subalgebra.prod_mem _ fun i _ => hJO' M _ (hsgJ i)
    have hdiff : ∀ l, (∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i ∈ Desingularization.LogRegularModels.nonUnits ξ := by
      intro l
      have hsg0 := (hsgU l).2.1
      have e1 : (∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i =
          (∏ i, sg i) * ((α l : K) - ν l / sg l) := by
        rw [← Finset.mul_prod_erase Finset.univ sg (Finset.mem_univ l)]
        field_simp
      rw [e1]
      refine mul_mem_nonUnits (hOξ hσO) ?_
      have h1 : (α l : K) - w l ∈ Desingularization.LogRegularModels.nonUnits ξ := sub_mem_nonUnits_of_map_eq hρ (hwρ l).symm
      have h2 : (w l : K) - n l / s l ∈ Desingularization.LogRegularModels.nonUnits ξ := ((mem_closureIdeal hBξ).1 (hcl l)).2
      have e2 : n l / s l = ν l / sg l := by rw [hνe l, hsge l]; field_simp
      have e3 : (α l : K) - ν l / sg l = ((α l : K) - w l) + ((w l : K) - n l / s l) := by rw [e2]; ring
      rw [e3]; exact add_mem_nonUnits hξ h1 h2
    have eT : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l =
        (∏ i, sg i) * (h - ∑ l, (α l : K) * f l) +
          ∑ l, ((∏ i, sg i) * (α l : K) - ν l * ∏ i ∈ Finset.univ.erase l, sg i) * f l := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
      ring
    have hT2 : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l ∈
        Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) * Submodule.span ξ (Desingularization.LogRegularModels.nonUnits ξ) := by
      rw [eT]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun l _ => Submodule.mul_mem_mul
        (Submodule.subset_span (hdiff l)) (Submodule.subset_span ((hf l).2 hOξ)))
      have := Submodule.smul_mem _ (⟨_, hOξ hσO⟩ : ξ) hαm
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
    have hTO : (∏ i, sg i) * h - ∑ l, ν l * (∏ i ∈ Finset.univ.erase l, sg i) * f l ∈ O :=
      O.sub_mem (O.mul_mem hσO hh'.1) (Subalgebra.sum_mem _ fun l _ =>
        O.mul_mem (O.mul_mem (hJO' M _ (hνJ l)) (Subalgebra.prod_mem _ fun i _ => hJO' M _ (hsgJ i))) (hf l).1)
    exact ⟨(mem_nonUnitSpan hξ hOξ).2 ⟨hTO, mem_nonUnits_of_mem_span_nonUnits_sq hξ _ hT2⟩, Submodule.mem_sup_left hT2⟩
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc
