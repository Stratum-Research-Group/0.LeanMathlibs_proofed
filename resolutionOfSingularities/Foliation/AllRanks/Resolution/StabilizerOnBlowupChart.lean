import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum
import Foliation.AllRanks.Resolution.StagesUnderSymmetries

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

section lg
variable {M : Type u} [CommRing M]

def colonIdealOfElement (I : Ideal M) (z : M) : Ideal M where
  carrier := {u | u * z ∈ I}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, add_mul] at *
    exact I.add_mem ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_assoc] at *
    exact I.mul_mem_left c ha

lemma mem_of_forall_isMaximal_exists_notMem_mul_mem (I : Ideal M) (z : M) (h : ∀ P : Ideal M, P.IsMaximal → ∃ u ∉ P, u * z ∈ I) :
    z ∈ I := by
  by_contra hz
  have hne : colonIdealOfElement I z ≠ ⊤ := by
    intro htop
    have h1 : (1 : M) ∈ colonIdealOfElement I z := htop ▸ Submodule.mem_top
    change (1 : M) * z ∈ I at h1
    rw [one_mul] at h1
    exact hz h1
  obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨u, hu, huz⟩ := h P hPm
  exact hu (hle huz)

lemma pow_mem_rees_of_mem_rees_one (S : Set (M × ℚ)) {f : M} (hf : f ∈ reesOfGens S 1) (n : ℕ) :
    f ^ n ∈ reesOfGens S n := by
  induction n with
  | zero => simpa using one_mem_rees S (le_refl (0 : ℚ))
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_rees S ih hf
    push_cast
    exact this

end lg

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {v : List ℚ}

lemma hasDegree_zero_of_act_preserves_R (hH : ci.ChartHypotheses Δ rfl v) (Θ : Fin Δ.rank → M) (hΘ : ∀ f ∈ Δ.ideal, Δ.action Θ f ∈ Δ.ideal) :
    Δ.HasDegree ci.reesIdeal Θ 0 := by
  intro e y hy
  rw [sub_zero]
  obtain ⟨hD, -, -, -, -, -, -, -, -, -, -, -, hRJ, -, -, hP⟩ := hH
  apply mem_of_forall_isMaximal_exists_notMem_mul_mem
  intro P hPm
  have hPp : P.IsPrime := hPm.isPrime
  by_cases hRP : Δ.ideal ≤ P
  · obtain ⟨hle, heq, hlt⟩ := hP P hPp hRP
    rcases hle with h | h
    · obtain ⟨⟨h1, h2⟩, -⟩ := heq h
      obtain ⟨u1, hu1, hy1⟩ := h1 e y hy
      have h5 := (symmetryHasDegreeZero Δ P hD hPp hRP Θ hΘ).2
      obtain ⟨u2, hu2, hy2⟩ := h5 e _ hy1
      rw [sub_zero] at hy2
      obtain ⟨u3, hu3, hy3⟩ := h2 e _ hy2
      refine ⟨u3 * u2 * u1, ?_, ?_⟩
      · exact fun hm => hPp.mem_or_mem hm |>.elim
          (fun hm' => (hPp.mem_or_mem hm').elim hu3 hu2) hu1
      · rw [act_mul_right] at hy3
        have hyΘ : u3 * u2 * (y * Δ.action Θ u1) ∈ ci.reesIdeal e := Ideal.mul_mem_left _ _
          (Ideal.mul_mem_right _ _ hy)
        have := sub_mem hy3 hyΘ
        convert this using 1
        ring
    · have ht := hlt h e
      obtain ⟨u, hu, huP⟩ := Set.not_subset.mp ht
      exact ⟨u, huP, Ideal.mul_mem_right _ _ hu⟩
  · obtain ⟨f, hfR, hfP⟩ := Set.not_subset.mp hRP
    have hf1 := hRJ f hfR
    obtain ⟨n, hn⟩ := exists_nat_ge e
    have hfn : f ^ n ∈ ci.reesIdeal e := rees_le_rees_of_le ci.reesGens hn (pow_mem_rees_of_mem_rees_one ci.reesGens hf1 n)
    refine ⟨f ^ n, fun h => hfP (hPp.mem_of_pow_mem n h), Ideal.mul_mem_right _ _ hfn⟩

variable (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma actionLocal_mul_radicalZpow_neg_natCast (ξ : Fin Δ.rank → ci.AdjoinRadicalAway) {ℓ : ci.AdjoinRadicalAway} (hs : ci.actionLocal Dt ξ ci.radical = ci.radical * ℓ)
    (g : ci.AdjoinRadicalAway) (n : ℕ) :
    ci.actionLocal Dt ξ (g * ci.radicalZpow (-(n : ℤ))) =
      ci.radicalZpow (-(n : ℤ)) * ci.actionLocal Dt ξ g - (n : ci.AdjoinRadicalAway) * ℓ * (g * ci.radicalZpow (-(n : ℤ))) := by
  rw [actionLocal_apply_mul, BlowupChartRing.radicalZpow_neg_natCast, actionLocal_apply_pow, actionLocal_apply_radicalInv, hs]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hp : ci.radicalInv ^ n = ci.radicalInv ^ (n - 1) * ci.radicalInv := by
      rw [← pow_succ]; congr 1; omega
    rw [hp]
    linear_combination (-(n : ci.AdjoinRadicalAway) * g * ci.radicalInv ^ (n - 1) * ci.radicalInv * ℓ) * BlowupChartRing.radical_mul_radicalInv ci

end

open Resolution in
theorem mem_chartFields_and_preserves_R1_of_act_preserves_R : AnyUniverse.SymmetryLiftsToBlowupChart.{u} := by
  intro M _ Δ r hr ci v hH Dt hE Θ hΘ
  subst hr
  have hdeg := hasDegree_zero_of_act_preserves_R hH Θ hΘ
  have e0 : (fun i => ci.toAdjoinRadicalAway (Θ (Fin.cast rfl.symm i))) = kummerRootPowSmulField ci 0 Θ := by
    funext i; simp [kummerRootPowSmulField]
  rw [e0]
  have hdeg0 : Δ.HasDegree ci.reesIdeal Θ (((0 : ℕ) : ℚ) / ci.denominator) := by simpa using hdeg
  refine ⟨kummerRootPowSmulField_mem_chartFields_of_hasDegree hH 0 Θ hdeg0, ?_⟩
  obtain ⟨hst, ℓ, hℓ, hs⟩ := kummerRootPowSmulField_stabilizes_chartRing Δ ci Dt (hyp_isUnit_natCast hH) (hyp_one_le_weight hH) (hyp_one_le_order hH) hE 0 Θ hdeg0 (hyp_F_mem_Jr hH)
  let δ : IntDerivation ci.chartRing := derivationRestrictToSubalgebra ci.chartRing (ci.actionLocal Dt (kummerRootPowSmulField ci 0 Θ)) (actionLocal_apply_add ci Dt _)
    (actionLocal_apply_mul ci Dt _) hst
  have hδ : ∀ y ∈ ci.chartIdeal Δ, δ y ∈ ci.chartIdeal Δ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨f, hfR, hmf⟩ := hm
      have hΘf : Δ.action Θ f ∈ ci.reesIdeal (((ci.denominator : ℤ) : ℚ) / ci.denominator) := by
        have h1 := hH.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hΘ f hfR)
        have hw0' := weight_cast_ne_zero ci (hyp_one_le_weight hH)
        rw [Int.cast_natCast, div_self hw0']
        exact h1
      have hmem : ci.toAdjoinRadicalAway (Δ.action Θ f) * ci.radicalZpow (-(ci.denominator : ℤ)) ∈ ci.chartRing := BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci (hyp_one_le_weight hH) hΘf
      have hgen : (⟨_, hmem⟩ : ci.chartRing) ∈ ci.chartIdeal Δ :=
        Ideal.subset_span ⟨Δ.action Θ f, hΘ f hfR, rfl⟩
      have heq : δ m = (⟨_, hmem⟩ : ci.chartRing) + (-( (ci.denominator : ci.chartRing)) * ⟨ℓ, hℓ⟩) * m := by
        apply Subtype.ext
        have hc : ((ci.denominator : ci.chartRing) : ci.AdjoinRadicalAway) = (ci.denominator : ci.AdjoinRadicalAway) := _root_.map_natCast ci.chartRing.val ci.denominator
        simp only [δ, derivationRestrictToSubalgebra_coe, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_neg, hc]
        rw [hmf, actionLocal_mul_radicalZpow_neg_natCast Dt _ hs, actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE]
        ring
      rw [heq]
      exact Ideal.add_mem _ hgen (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hfR, hmf⟩))
    | zero => rw [_root_.map_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [_root_.map_add]; exact Ideal.add_mem _ hx hy
    | smul a x hx ihx =>
      rw [smul_eq_mul, BlowupChartRing.der_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_right _ _ hx)
  intro y hy
  exact ⟨δ y, hδ y hy, rfl⟩

end Foliation.AllRanks.Resolution
