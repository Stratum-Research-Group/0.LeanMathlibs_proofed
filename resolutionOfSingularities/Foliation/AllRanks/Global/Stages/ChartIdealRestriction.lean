import Foliation.AllRanks.Global.Stages.ChartDataNearPrime
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution AnyUniverse Stages

universe u

theorem filtrationLeAt_trans {M : Type*} [CommRing M] {P : Ideal M} [hP : P.IsPrime] {A B C : ℚ → Ideal M}
    (h1 : FiltrationLeAt P A B) (h2 : FiltrationLeAt P B C) : FiltrationLeAt P A C := by
  intro e y hy
  obtain ⟨u1, hu1, h1'⟩ := h1 e y hy
  obtain ⟨u2, hu2, h2'⟩ := h2 e _ h1'
  exact ⟨u2 * u1, fun h => (hP.mem_or_mem h).elim hu2 hu1, by rw [mul_assoc]; exact h2'⟩

theorem filtrationLeAt_map {M M' : Type*} [CommRing M] [CommRing M'] (π : M →+* M') (hπ : Function.Surjective π)
    (P' : Ideal M') {A B : ℚ → Ideal M} (h : FiltrationLeAt (P'.comap π) A B) :
    FiltrationLeAt P' (fun e => (A e).map π) (fun e => (B e).map π) := by
  intro e y hy
  obtain ⟨y0, hy0, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hy
  obtain ⟨u, hu, hu'⟩ := h e y0 hy0
  exact ⟨π u, hu, by rw [← map_mul]; exact Ideal.mem_map_of_mem π hu'⟩

theorem le_of_local_multiple {M' : Type*} [CommRing M'] (I J : Ideal M')
    (h : ∀ y ∈ I, ∀ P' : Ideal M', P'.IsPrime → ∃ u ∉ P', u * y ∈ J) : I ≤ J := by
  intro y hy
  by_contra hyJ
  set K : Ideal M' := Ideal.span {u | u * y ∈ J} with hK
  have hKmem : ∀ u ∈ K, u * y ∈ J := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact J.add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left a hb
  have hKtop : K ≠ ⊤ := by
    intro htop
    apply hyJ
    have := hKmem 1 (by rw [htop]; exact Submodule.mem_top)
    rwa [one_mul] at this
  obtain ⟨P', hP'max, hKP'⟩ := Ideal.exists_le_maximal K hKtop
  obtain ⟨u, hu, huy⟩ := h y hy P' hP'max.isPrime
  exact hu (hKP' (Ideal.subset_span huy))

theorem pow_mem_rees {M : Type*} [CommRing M] (S : Set (M × ℚ)) (f : M) (hf : f ∈ reesOfGens S 1) :
    ∀ n : ℕ, f ^ n ∈ reesOfGens S n := by
  intro n
  induction n with
  | zero => rw [pow_zero, StageStability.rees_eq_top_of_nonpos S (by norm_num)]; exact Submodule.mem_top
  | succ n ih =>
    have := StageStability.rees_mul_le_rees_add S n 1 (Ideal.mul_mem_mul ih hf)
    rw [pow_succ]
    push_cast
    exact this

theorem jr_isRestriction {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M)
    (Δ' : DerivationDatum M') (π : M →+* M') (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))
    (hD : Δ.IsLieDatum) (hD' : Δ'.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ) {r r' : ℕ}
    (hr : Δ.rank = r) (hr' : Δ'.rank = r') (c : BlowupChartData M r) (c' : BlowupChartData M' r') (v' : List ℚ)
    (hc : c.ChartHypotheses Δ hr (1 :: v')) (hc' : c'.ChartHypotheses Δ' hr' v') :
    ∀ e, c'.reesIdeal e = (c.reesIdeal e).map π := by
  classical
  have hsurj : Function.Surjective π := hres.2.2.1
  have hRR : Δ'.ideal = Δ.ideal.map π := hres.2.2.2.2.2.2.2.2.2
  have hRJ : ∀ f ∈ Δ.ideal, f ∈ c.reesIdeal 1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRJ' : ∀ f ∈ Δ'.ideal, f ∈ c'.reesIdeal 1 := hc'.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro e
  have key : ∀ P' : Ideal M', P'.IsPrime →
      (∃ u ∉ P', u ∈ c'.reesIdeal e ∧ u ∈ (c.reesIdeal e).map π) ∨
        FiltrationEqAt P' c'.reesIdeal (fun e => (c.reesIdeal e).map π) := by
    intro P' hP'
    haveI := hP'
    by_cases hR' : Δ'.ideal ≤ P'
    · set P := P'.comap π with hPdef
      haveI hP : P.IsPrime := Ideal.comap_isPrime π P'
      have hRP : Δ.ideal ≤ P := by
        intro f hf
        show π f ∈ P'
        apply hR'
        rw [hRR]
        exact Ideal.mem_map_of_mem π hf
      have hPP : P.map π = P' := Ideal.map_comap_of_surjective π hsurj P'
      obtain ⟨-, -, -, hinv, hJq⟩ := invariantEqOneConsOfRestriction Δ x Y Δ' π ρ P hD hD' hres hP hRP
      rw [hPP] at hinv hJq
      obtain ⟨hle', heq', hlt'⟩ := chartHypotheses_at_prime' hc' P' hP' hR'
      obtain ⟨-, heq, hlt⟩ := chartHypotheses_at_prime' hc P hP hRP
      rcases hle' with h1 | h1
      · right
        have hA := (heq' h1).1
        have hB := (heq (by rw [hinv, h1])).1
        have hBm1 := filtrationLeAt_map π hsurj P' hB.1
        have hBm2 := filtrationLeAt_map π hsurj P' hB.2
        exact ⟨filtrationLeAt_trans (filtrationLeAt_trans hA.1 hJq.1) hBm2, filtrationLeAt_trans (filtrationLeAt_trans hBm1 hJq.2) hA.2⟩
      · left
        have hT' := hlt' h1
        have hT := hlt (by rw [hinv]; exact invariantLexLt_append_left [1] h1)
        obtain ⟨u1, hu1J, hu1P⟩ := Set.not_subset.mp (hT' e)
        obtain ⟨f, hfJ, hfP⟩ := Set.not_subset.mp (hT e)
        have hfP' : π f ∉ P' := hfP
        refine ⟨u1 * π f, fun h => (hP'.mem_or_mem h).elim hu1P hfP', ?_, ?_⟩
        · exact Ideal.mul_mem_right _ _ hu1J
        · exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem π hfJ)
    · left
      obtain ⟨r1, hr1R, hr1P⟩ := Set.not_subset.mp hR'
      have hr1R' := hr1R
      rw [hRR] at hr1R'
      obtain ⟨r0, hr0R, hr0⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hr1R'
      subst hr0
      have hen : e ≤ ((⌈e⌉₊ : ℕ) : ℚ) := Nat.le_ceil e
      refine ⟨π r0 ^ ⌈e⌉₊, fun h => hr1P (hP'.mem_of_pow_mem _ h), ?_, ?_⟩
      · exact StageStability.rees_antitone _ hen (pow_mem_rees _ _ (hRJ' _ hr1R) _)
      · rw [← map_pow]
        exact Ideal.mem_map_of_mem π (StageStability.rees_antitone _ hen (pow_mem_rees _ _ (hRJ _ hr0R) _))
  apply le_antisymm
  · apply le_of_local_multiple
    intro y hy P' hP'
    rcases key P' hP' with ⟨u, hu, -, hu2⟩ | hEq
    · exact ⟨u, hu, Ideal.mul_mem_right y _ hu2⟩
    · exact hEq.1 e y hy
  · apply le_of_local_multiple
    intro y hy P' hP'
    rcases key P' hP' with ⟨u, hu, hu1, -⟩ | hEq
    · exact ⟨u, hu, Ideal.mul_mem_right y _ hu1⟩
    · exact hEq.2 e y hy

end Foliation.AllRanks.Global.Stages
