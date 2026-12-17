import Desingularization.SemistableReduction.SameTranscendenceDegree.RootCountTaylor
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.GoodCharts.AdicExpansion
open Desingularization.SemistableReduction.GoodCharts

theorem valuation_coeff_eval₂_le_one {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {R : Subalgebra k Ω} (Θ : R →ₐ[k] PowerSeries Ω) {T : Ω} (hT1 : w T ≤ 1)
    (hΘ1 : ∀ f i, w (PowerSeries.coeff i (Θ f)) ≤ 1) (P : Polynomial R) :
    ∀ j, w (PowerSeries.coeff j (P.eval₂ Θ.toRingHom (PowerSeries.C T))) ≤ 1 := by
  intro j
  rw [eval₂_eq_sum_range, map_sum]
  refine w.map_sum_le fun i _ => ?_
  rw [← map_pow, PowerSeries.coeff_mul_C, map_mul, map_pow]
  exact mul_le_one₀ (hΘ1 _ _) zero_le (pow_le_one₀ zero_le hT1)

end Desingularization.SemistableReduction.GoodCharts.AdicExpansion

namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.AdicExpansion

theorem adicExpansionRootCount_of_topDominantIndexCalculus {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed Ω]
    (hT : TopDominantIndexCalculus Ω w) : AdicExpansionRootCount k Ω w p := by
  classical
  intro l A T a ψ j hAl hT1 ha hψ0 hψA hTa hroot
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have hσ : 0 < w (T ^ p ^ j - a) := valuation_pos (sub_ne_zero.2 hTa)
  set σ := w (T ^ p ^ j - a) with hσdef
  let ι : A →+* Ω := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨ψA, hψA'⟩ : ∃ ψA : Polynomial A, ψA.map ι = ψ := by
    have h : ψ ∈ Polynomial.lifts ι := (lifts_iff_coeff_lifts ψ).2 fun n => ⟨⟨_, hψA n⟩, rfl⟩
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx⟩
  let a' : A := ⟨a, ha⟩
  let G : Polynomial A := X ^ p ^ j - C a'
  have hGm : G.Monic := monic_X_pow_sub_C a' hq.ne'
  have hGd : G.natDegree = p ^ j := natDegree_X_pow_sub_C _
  obtain ⟨Pi, hPideg, hexp⟩ := exists_adic_expansion_of_monic G hGm (ψA.natDegree + 1) ψA
    (Or.inr (by rw [hGd]; nlinarith))
  let n : ℕ → ℕ → A := fun k i => (taylor a' ((Pi k).map (iterateFrobenius A p j))).coeff i
  let Dk : ℕ → ℕ := fun k => (taylor a' ((Pi k).map (iterateFrobenius A p j))).natDegree + 1
  have hfrob : ∀ k, Pi k ^ p ^ j = ∑ i ∈ Finset.range (Dk k), C (n k i) * G ^ i :=
    fun k => pow_eq_sum_taylor_iterateFrobenius p j a' (Pi k)
  let Z := (Finset.range (ψA.natDegree + 1)).filter (fun k => Pi k ≠ 0)
  have hZ : ∀ k, k ∈ Z ↔ k ∈ Finset.range (ψA.natDegree + 1) ∧ Pi k ≠ 0 :=
    fun k => Finset.mem_filter
  have hmapn : ∀ k i, ι (n k i) =
      (taylor a (((Pi k).map ι).map (iterateFrobenius Ω p j))).coeff i := by
    intro k i
    have h1 : ((taylor a' ((Pi k).map (iterateFrobenius A p j))).map ι) =
        taylor a (((Pi k).map ι).map (iterateFrobenius Ω p j)) := by
      rw [taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_map]
      have h2 : ι.comp (iterateFrobenius A p j) = (iterateFrobenius Ω p j).comp ι := by
        ext x; simp [iterateFrobenius_def, ι]
      rw [h2]; simp [a', ι]
    rw [← h1, coeff_map]
  have hPdeg : ∀ k, Pi k ≠ 0 → ((Pi k).map ι).natDegree < p ^ j := by
    intro k hk
    rw [natDegree_map_eq_of_injective hι, natDegree_lt_iff_degree_lt hk]
    have h1 := hPideg k
    rwa [show G.degree = ((p ^ j : ℕ) : WithBot ℕ) from degree_X_pow_sub_C hq a'] at h1
  have hdomk : ∀ k ∈ Z, ι (n k 0) ≠ 0 ∧ ∀ i, 0 < i → w (ι (n k i)) * σ ^ i < w (ι (n k 0)) := by
    intro k hk
    have hPk := ((hZ k).1 hk).2
    have hne : (Pi k).map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).2 hPk
    have hcf : CoeffsMem l ((Pi k).map ι) := by
      intro i; rw [coeff_map]; exact hAl ((Pi k).coeff i).2
    have h1 := taylor_iterateFrobenius_coeff_zero_dominates p hT hσ ((Pi k).map ι) hne
      (fun τ hτ => hroot _ hne hcf (hPdeg k hPk) τ hτ)
    simp only [hmapn]; exact h1
  have hZne : Z.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    apply hψ0
    rw [← hψA', hexp]
    have h0 : ∀ k ∈ Finset.range (ψA.natDegree + 1), Pi k = 0 := by
      intro k hk; by_contra h
      have h3 := (hZ k).2 ⟨hk, h⟩
      rw [hc] at h3; simp at h3
    rw [Finset.sum_eq_zero (fun k hk => by rw [h0 k hk, zero_mul]), Polynomial.map_zero]
  let V : ℕ → ℝ≥0 := fun k => w (ι (n k 0)) * (σ ^ k) ^ p ^ j
  let M := Z.sup' hZne V
  have hZ2 : (Z.filter (fun k => V k = M)).Nonempty := by
    obtain ⟨i, hi, hM⟩ := Finset.exists_mem_eq_sup' hZne V
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hM.symm⟩⟩
  let m := (Z.filter (fun k => V k = M)).max' hZ2
  have hm' := Finset.mem_filter.1 (Finset.max'_mem _ hZ2)
  have hm : m ∈ Z := hm'.1
  have hVm : V m = M := hm'.2
  have hV : ∀ k ∈ Z, V k ≤ V m := fun k hk => hVm ▸ Finset.le_sup' V hk
  have hV' : ∀ k ∈ Z, m < k → V k < V m := by
    intro k hk hmk
    refine lt_of_le_of_ne (hV k hk) fun h => ?_
    have h3 : k ≤ m := Finset.le_max' _ k (Finset.mem_filter.2 ⟨hk, h.trans hVm⟩)
    omega
  let N : Finset Ω :=
    (Z.biUnion fun k => (Finset.range (Dk k)).image fun i => ι (n k i)).filter (· ≠ 0)
  have hNmem : ∀ k ∈ Z, ∀ i ∈ Finset.range (Dk k), ι (n k i) ≠ 0 → ι (n k i) ∈ N := by
    intro k hk i hi h0
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩, h0⟩
  refine ⟨N, m, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hx1
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨(n k i).2, hx2⟩
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hq
    set s := w (T - b) with hsdef
    have hsq : s ^ p ^ j = σ := by
      rw [hsdef, ← map_pow, sub_pow_char_pow, hb]
    have hs : 0 < s := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with h | h
      · rw [← h, zero_pow hq.ne'] at hsq; exact absurd hsq hσ.ne
      · exact h
    let HT : Polynomial A →+* PowerSeries Ω :=
      coeToPowerSeries.ringHom.comp ((compRingHom (X + C b)).comp (mapRingHom ι))
    have hTaylorSeriesEq : ∀ P, HT P = ((taylor b (P.map ι) : Polynomial Ω) : PowerSeries Ω) := by
      intro P
      simp only [HT, RingHom.comp_apply, coe_mapRingHom, coe_compRingHom_apply,
        coeToPowerSeries.ringHom_apply, taylor_apply]
    have hHG : HT G = PowerSeries.X ^ p ^ j := by
      rw [hTaylorSeriesEq]
      have h1 : taylor b (G.map ι) = X ^ p ^ j := by
        simp only [G, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, taylor_apply, sub_comp,
          pow_comp, X_comp, C_comp]
        rw [add_pow_char_pow, ← C_pow, hb]
        simp [a', ι]
      rw [h1, Polynomial.coe_pow, Polynomial.coe_X]
    obtain ⟨γ, hγ, htop⟩ := exists_isTopDominantIndex_of_adic_expansion hT ι hι HT hs hσ hq hq G ψA Pi hexp n Dk hfrob
      (fun k => Nat.succ_pos _) Z hZ (fun k hk => (hdomk k hk).1) (fun k hk => (hdomk k hk).2)
      (by rw [hHG, ← hsq]; exact isTopDominantIndex_X_pow s hs _)
      (fun k hk i hi h0 => by
        have h1 : HT (C (n k i)) = PowerSeries.C (ι (n k i)) := by
          rw [hTaylorSeriesEq, Polynomial.map_C, taylor_C, Polynomial.coe_C]
        rw [h1]; exact isTopDominantIndex_C s h0)
      (fun k hk => by
        rw [hTaylorSeriesEq] at hk ⊢
        have hne : taylor b ((Pi k).map ι) ≠ 0 := by
          intro h; rw [h] at hk; exact hk (by simp)
        exact (hT s hs).2.2.2.2.1 _ hne)
      hm hV hV'
    rw [hTaylorSeriesEq, hψA'] at htop
    have hc := ((hT s hs).2.2.2.2.2.1 _ _ _ htop).2
    rw [← hc]
    exact rootCount_taylor_le ψ rfl hsq
  · intro R hR Θ r hr0 hr1 hΘ1 hga hNtop φ hφ
    let ιR : A →+* R := (Subalgebra.inclusion hR).toRingHom
    let H : Polynomial A →+* PowerSeries Ω :=
      (eval₂RingHom Θ.toRingHom (PowerSeries.C T)).comp (mapRingHom ιR)
    have hHdef : ∀ P, H P = (P.map ιR).eval₂ Θ.toRingHom (PowerSeries.C T) := fun P => rfl
    have hφ' : φ = ψA.map ιR := by
      apply Polynomial.map_injective R.val.toRingHom Subtype.val_injective
      rw [hφ, Polynomial.map_map, ← hψA']
      rfl
    have hHG : H G = PowerSeries.C (T ^ p ^ j) - Θ (ιR a') := by
      rw [hHdef]
      simp [G, map_pow]
    have hHComp : ∀ x, H (C x) = Θ (ιR x) := by
      intro x; rw [hHdef]; simp
    obtain ⟨γ, hγ, htop⟩ := exists_isTopDominantIndex_of_adic_expansion hT ι hι H hr0 hσ hq Nat.one_pos G ψA Pi hexp n Dk hfrob
      (fun k => Nat.succ_pos _) Z hZ (fun k hk => (hdomk k hk).1) (fun k hk => (hdomk k hk).2)
      (by rw [hHG]; exact hga _ rfl)
      (fun k hk i hi h0 => by rw [hHComp]; exact hNtop _ (hNmem k hk i hi h0))
      (fun k hk => (hT r hr0).2.2.2.1 _ hk hr1 (by
          intro i; rw [hHdef]; exact valuation_coeff_eval₂_le_one Θ hT1 hΘ1 _ i))
      hm hV hV'
    refine ⟨γ, hγ, ?_⟩
    rw [hφ', ← hHdef]
    simpa using htop

end Desingularization.SemistableReduction.GoodCharts
