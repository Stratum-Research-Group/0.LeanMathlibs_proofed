import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteTypeSubring
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

set_option maxHeartbeats 1600000 in
theorem newton_lift_exists {p : ℕ} [Fact p.Prime] (hLat : LatticeFiniteGeneration.{u} p) (hBA : BestApproximation.{u}) :
    WindowRestriction.{u} p := by
  intro M _ _ _ K' K1 hsph hsurj hKK j e r u s β hu hs hsK hβ himm N c d α hα hani ξ hξ hP
  have H : GeneratorSystem K' s := ⟨hs, fun i => (hsK i).2⟩
  have hα1 : ∀ l i b, ‖α l i b‖ ≤ 1 := fun l i b => (hα l i b).2
  have hD0 : p ^ d ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have happ : ∀ ib : Fin (d + 1) × Fin c × Fin N × Fin r,
      ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'), ‖aeval s h‖ = 1 ∧
        ‖α ib.2.2.1 ib.1 ib.2.1 * β ib.2.2.2 ^ p ^ (ib.1 : ℕ) -
          ∑ j, β j * aeval s (a j) / aeval s h‖ < 1 / 2 := fun ib =>
    hβ.2.2 _ (K1.mul_mem (hα _ _ _).1 (K1.pow_mem (hβ.1 _).1 _)) (1 / 2) (by norm_num)
  choose numeratorPoly h0' hh0' happ' using happ
  obtain ⟨γn, h0, hh0, hγn⟩ := exists_common_denominator (s := s)
    (fun x : (Fin (d + 1) × Fin c × Fin N × Fin r) × Fin r => aeval s (numeratorPoly x.1 x.2) / aeval s (h0' x.1))
    (fun x => ⟨_, _, hh0' x.1, rfl⟩)
  have happ2 : ∀ ib : Fin (d + 1) × Fin c × Fin N × Fin r,
      ‖α ib.2.2.1 ib.1 ib.2.1 * β ib.2.2.2 ^ p ^ (ib.1 : ℕ) -
        ∑ j, β j * (aeval s (γn (ib, j)) / aeval s h0)‖ < 1 / 2 := by
    intro ib
    have := happ' ib
    rwa [show ∑ j, β j * aeval s (numeratorPoly ib j) / aeval s (h0' ib) =
      ∑ j, β j * (aeval s (γn (ib, j)) / aeval s h0) by
        apply Finset.sum_congr rfl; intro j _; rw [← hγn (ib, j), mul_div_assoc]] at this
  have hγn1 : ∀ ib j, ‖aeval s (γn (ib, j)) / aeval s h0‖ ≤ 1 := by
    intro ib j
    have hx : ‖α ib.2.2.1 ib.1 ib.2.1 * β ib.2.2.2 ^ p ^ (ib.1 : ℕ)‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact mul_le_one₀ (hα1 _ _ _) (by positivity) (pow_le_one₀ (norm_nonneg _) (hβ.1 _).2)
    have hS : ‖∑ j, β j * (aeval s (γn (ib, j)) / aeval s h0)‖ ≤ 1 := by
      rw [show ∑ j, β j * (aeval s (γn (ib, j)) / aeval s h0) =
        α ib.2.2.1 ib.1 ib.2.1 * β ib.2.2.2 ^ p ^ (ib.1 : ℕ) -
          (α ib.2.2.1 ib.1 ib.2.1 * β ib.2.2.2 ^ p ^ (ib.1 : ℕ) -
            ∑ j, β j * (aeval s (γn (ib, j)) / aeval s h0)) by ring]
      exact (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.norm_sub_le _ _).trans (max_le hx ((happ2 ib).le.trans (by norm_num)))
    exact (orthonormal_residueLift hβ H (fun j => aeval s (γn (ib, j)) / aeval s h0)
      (fun j => ⟨_, _, hh0, rfl⟩) j).trans hS
  set γq : ℕ → Fin c → Fin N → Fin r → Fin r → MvPolynomial (Fin e) K' := fun i b l i' j =>
    if hi : i < d + 1 then γn ((⟨i, hi⟩, b, l, i'), j) else 0 with hγqd
  set Q := Finset.univ.sup (fun x => (γn x).totalDegree) with hQd
  have hγq : ∀ i b l i' j, (γq i b l i' j).totalDegree ≤ Q := by
    intro i b l i' j; simp only [hγqd]; split_ifs
    · exact Finset.le_sup (f := fun x => (γn x).totalDegree) (Finset.mem_univ _)
    · simp
  have hγc : ∀ i < d, ∀ b l i', ‖α l i b * β i' ^ p ^ i -
      ∑ j, β j * (aeval s (γq i b l i' j) / aeval s h0)‖ ≤ 1 / 2 := by
    intro i hi b l i'
    have := happ2 (⟨i, by omega⟩, b, l, i')
    simp only [hγqd, dif_pos (show i < d + 1 by omega)]; exact this.le
  set γd : Fin c → Fin N → Fin r → Fin r → M := fun b l i' j =>
    aeval s (γq d b l i' j) / aeval s h0 with hγdd
  have hγdI : ∀ b l i' j, MemScalars K' s (γd b l i' j) := by
    intro b l i' j
    have := hγn1 (⟨d, by omega⟩, b, l, i') j
    exact H.mem_unitBall_of_mem_residueLift ⟨_, _, hh0, rfl⟩ (by simp only [hγdd, hγqd, dif_pos (show d < d + 1 by omega)]; exact this)
  have hγda : ∀ b l i', ‖α l d b * β i' ^ p ^ d - ∑ j, β j * γd b l i' j‖ < 1 := by
    intro b l i'
    have := happ2 (⟨d, by omega⟩, b, l, i')
    simp only [hγdd, hγqd, dif_pos (show d < d + 1 by omega)]; linarith
  have := charP_residueField K' p
  set A : Fin N → Fin r → Fin c → Fin r → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e := fun l i' b j => radius K' s (γd b l i' j)
    with hAd
  set e1 := (finProdFinEquiv : Fin N × Fin r ≃ Fin (N * r))
  set e2 := (finProdFinEquiv : Fin c × Fin r ≃ Fin (c * r))
  set A' : Fin (N * r) → Fin (c * r) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e := fun a b' =>
    A (e1.symm a).1 (e1.symm a).2 (e2.symm b').1 (e2.symm b').2 with hA'd
  have hsum1 : ∀ f : Fin (N * r) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e, ∑ a, f a = ∑ l, ∑ i', f (e1 (l, i')) := by
    intro f; rw [← Fintype.sum_prod_type']; exact (e1.sum_comp f).symm
  have haniso : ∀ y : Fin (N * r) → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e, (∀ b', ∑ a, A' a b' * y a ^ p ^ d = 0) → y = 0 := by
    intro y hy
    have h0 := H.anisotropic hβ α hα hani γd hγdI hγda (fun l i' => y (e1 (l, i'))) (fun b j => by
      have := hy (e2 (b, j)); rw [hsum1] at this
      simp only [hA'd, hAd, Equiv.symm_apply_apply] at this; exact this)
    funext a
    have := congrFun (congrFun h0 (e1.symm a).1) (e1.symm a).2
    simpa using this
  obtain ⟨hpb1, hpb2⟩ := residue_isPBasis (p := p) u hu
  obtain ⟨Δ, C, t, lam, lev, π, hΔ0, hπ, hlamdeg, hLiftSpec⟩ :=
    hLat (localField K') j (fun m => initialRadius K' (u m)) hpb1 hpb2 e (N * r) (c * r) d (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e) A' haniso
  obtain ⟨Δt, hΔtI, hΔtr, -⟩ := exists_lift K' Δ
  choose lt hltI hltr hltd using fun i a => exists_lift K' (lam i a)
  choose πt hπtI hπtr hπtd using fun i b' => exists_lift K' (π i b')
  have hΔt : ‖aeval s Δt‖ = 1 := (H.norm_eq_one_iff Δt).2 ⟨hΔtI, by rw [hΔtr]; exact hΔ0⟩
  have hdeg : ∀ i a, (lt i a).totalDegree ≤ lev i + C := fun i a => (hltd i a).trans (hlamdeg i a)
  have hπdeg : ∀ i b', (πt i b').totalDegree ≤ p ^ d * lev i := fun i b' =>
    (hπtd i b').trans (hπ i b').2
  have hclose : ∀ ib : Fin t × Fin c, ‖∑ l, α l d ib.2 * (∑ i', β i' *
      (aeval s (lt ib.1 (e1 (l, i'))) / aeval s Δt)) ^ p ^ d -
      ∑ j, β j * aeval s (πt ib.1 (e2 (ib.2, j)))‖ < 1 := by
    rintro ⟨i, b⟩
    have hIn : ∀ l i', MemScalars K' s (aeval s (lt i (e1 (l, i'))) / aeval s Δt) := fun l i' =>
      ⟨_, _, hltI _ _, hΔt, rfl⟩
    have hRl : ∀ l, representative K' s β (∑ i', β i' * (aeval s (lt i (e1 (l, i'))) / aeval s Δt))
        (fun i' => fractionalPart K' e (lam i (e1 (l, i'))) / fractionalPart K' e Δ) := by
      intro l
      have := isRepresentative_exact (β := β) (hIn l)
      have hf : (fun i' => radius K' s (aeval s (lt i (e1 (l, i'))) / aeval s Δt)) =
          fun i' => fractionalPart K' e (lam i (e1 (l, i'))) / fractionalPart K' e Δ :=
        funext fun i' => by rw [H.residueProj_spec (hltI _ _) hΔt rfl, hltr, hΔtr]
      rwa [hf] at this
    have hT := H.isRepresentative_top d (fun l => α l d b) (fun l => hα1 l d b) (γd b) (hγdI b) (hγda b) _ _ hRl
    have hπ' : (fun j => ∑ l, ∑ i', radius K' s (γd b l i' j) *
        (fractionalPart K' e (lam i (e1 (l, i'))) / fractionalPart K' e Δ) ^ p ^ d) = fun j => fractionalPart K' e (π i (e2 (b, j))) := by
      funext j
      have := (hπ i (e2 (b, j))).1
      rw [hsum1] at this
      simp only [hA'd, hAd, Equiv.symm_apply_apply] at this
      exact this
    rw [hπ'] at hT
    have hE : representative K' s β (∑ j, β j * aeval s (πt i (e2 (b, j))))
        (fun j => fractionalPart K' e (π i (e2 (b, j)))) := by
      have := isRepresentative_exact (β := β) (fun j => (H.mem_unitBall_of_polynomial (hπtI i (e2 (b, j)))).1)
      have hf : (fun j => radius K' s (aeval s (πt i (e2 (b, j))))) = fun j => fractionalPart K' e (π i (e2 (b, j))) :=
        funext fun j => by rw [(H.mem_unitBall_of_polynomial (hπtI _ _)).2, hπtr]
      rwa [hf] at this
    exact H.isRepresentative_of_norm_sub_lt hβ hT hE
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_bound_of_finite _ hclose
  obtain ⟨R, hR1, hRθ, hR2⟩ := exists_subring (p ^ d) hD0 hθ1
  choose c₀ hc₀K hc₀ using fun l => exists_degree_bound (lt_of_le_of_lt (hξ l) hR1)
  set ξ' : Fin N → M := ξ - c₀ with hξ'd
  have hξ'R : ∀ l, ‖ξ' l‖ ≤ R := fun l => (hc₀ l).le
  have hPc₀ : ∀ b, ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * c₀ l ^ p ^ i ∈ K1 := fun b =>
    K1.sum_mem fun l _ => K1.sum_mem fun i _ => K1.mul_mem (hα l i b).1 (K1.pow_mem (hc₀K l) _)
  have hn : ∀ b, ∃ n ∈ K1, ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ' l ^ p ^ i - n‖ < 1 := by
    intro b
    obtain ⟨n, hnK, hn⟩ := exists_degree_bound (hP b)
    refine ⟨n - ∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * c₀ l ^ p ^ i, K1.sub_mem hnK (hPc₀ b), ?_⟩
    have := polynomial_sub (p := p) α d ξ c₀ b
    simp only [hξ'd, Pi.sub_apply, this]
    convert hn using 2; ring
  choose n hnK hnn using hn
  have happn : ∀ b, ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ‖n b - ∑ j, β j * aeval s (a j) / aeval s h‖ < 1 := fun b =>
    hβ.2.2 _ (hnK b) 1 one_pos
  choose An hn' hhn' happn' using happn
  obtain ⟨G, hnp, hhnp, hG⟩ := exists_common_denominator (s := s)
    (fun x : Fin c × Fin r => aeval s (An x.1 x.2) / aeval s (hn' x.1)) (fun x => ⟨_, _, hhn' x.1, rfl⟩)
  have hξG : ∀ b, ‖∑ l, ∑ i ∈ Finset.range (d + 1), α l i b * ξ' l ^ p ^ i -
      ∑ j, β j * (aeval s (G (b, j)) / aeval s hnp)‖ < 1 := by
    intro b
    have e3 : ∑ j, β j * aeval s (An b j) / aeval s (hn' b) =
        ∑ j, β j * (aeval s (G (b, j)) / aeval s hnp) := by
      apply Finset.sum_congr rfl; intro j _; rw [← hG (b, j), mul_div_assoc]
    rw [← e3, show ∀ x y z : M, x - z = (x - y) + (y - z) from fun x y z => by ring]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hnn b) (happn' b))
  set Gd := Finset.univ.sup (fun x => (G x).totalDegree) with hGdd
  set δ := hnp.totalDegree + h0.totalDegree + Δt.totalDegree with hδd
  set m₀ := Q + C + Gd with hm₀d
  set m' := 2 * δ + m₀ with hm'd
  set h := hnp * h0 * Δt with hhd
  have hh1 : ‖aeval s h‖ = 1 := by
    rw [hhd, map_mul, map_mul, norm_mul, norm_mul, hhnp, hh0, hΔt]; simp
  set Wa : Fin t × (Fin e → Fin (m' + 1)) → Fin N → Fin r → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e :=
    Wall K' e lam lev Δ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction K' h) 2 with hWad
  set wa : Fin t × (Fin e → Fin (m' + 1)) → Fin N → M :=
    fun k l => ∑ i', β i' * weightedValuation s lt lev Δt h 2 k l i' with hwad
  have hwaR : ∀ k l, representative K' s β (wa k l) (Wa k l) := by
    intro k l
    have hI := fun i' => H.valuation_residueProj lt lev lam (fun i a => ⟨hltI i a, hltr i a⟩) Δt h Δ hΔt hΔtr hh1 2 k l i'
    have := isRepresentative_exact (β := β) (fun i' => (hI i').1)
    have hf : (fun i' => radius K' s (weightedValuation s lt lev Δt h 2 k l i')) = Wa k l := funext fun i' => (hI i').2
    rwa [hf] at this
  obtain ⟨T, kk, hli, hspan⟩ := exists_linearIndependent_subset (K' := K') Wa
  obtain ⟨a, hmin⟩ := hBA M K' hsph N T (fun q => wa (kk q)) ξ'
  set cc : Fin N → M := ∑ q, (a q : M) • wa (kk q) with hccd
  have hR0 : 0 ≤ R := by linarith
  have hξ'n : ‖ξ'‖ ≤ R := (pi_norm_le_iff_of_nonneg hR0).2 hξ'R
  have h0c : ‖ξ' - cc‖ ≤ R := by
    have := hmin 0; simp only [Pi.zero_apply, ZeroMemClass.coe_zero, zero_smul,
      Finset.sum_const_zero, sub_zero] at this
    exact this.trans hξ'n
  have hcl : ∀ l, ‖cc l‖ ≤ R := by
    intro l
    have h1 : ‖(ξ' - cc) l‖ ≤ R := (norm_le_pi_norm _ l).trans h0c
    rw [show cc l = ξ' l - (ξ' - cc) l by simp]
    exact (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.norm_sub_le _ _).trans (max_le (hξ'R l) h1)
  have hccn : ‖cc‖ ≤ R := (pi_norm_le_iff_of_nonneg hR0).2 hcl
  have ha : ∀ q, ‖(a q : M)‖ ≤ R := fun q =>
    (H.sub_orthonormal hβ hsurj (fun q => wa (kk q)) (fun q => Wa (kk q)) (fun q l => hwaR (kk q) l) hli
      a q).trans hccn
  have hnear := fun b => H.dist_lt hβ α hα1 hnp h0 Δt hhnp hh0 hΔt hδd (le_refl 2) (le_refl _) hm'd
    lt lev hdeg πt hπdeg hθ0 hR1.le hRθ hR2 (fun i b => hθ (i, b)) γq hγq hγc
    (fun b j => G (b, j)) (fun b j => Finset.le_sup (f := fun x => (G x).totalDegree)
      (Finset.mem_univ (b, j))) ξ' hξG kk a ha hcl b
  have hlift : ∀ (y : Fin N → Fin r → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.FunctionField K' e) (z : Fin c → Fin r → MvPolynomial (Fin e) (localField K')),
      (∀ b j, (z b j).totalDegree ≤ p ^ d * 2 * δ + p ^ d * m₀) →
      (∀ b j, ∑ l, ∑ i', radius K' s (γd b l i' j) * (fractionalPart K' e (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction K' h) ^ 2 * y l i') ^ p ^ d =
        fractionalPart K' e (z b j)) → y ∈ Submodule.span (localField K') (Set.range (fun q => Wa (kk q))) := by
    intro y z hz heq
    have hhr : fractionalPart K' e (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction K' h) ≠ 0 := normalizedLift_ne_zero ((H.norm_eq_one_iff h).1 hh1).2
    have hmem := span_lift (m'' := m') A lam lev Δ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers.reduction K' h) 2
      (fun y z hy hz => hLiftSpec m' y z hy hz) y z
      (fun b j => (hz b j).trans (le_of_eq (by rw [hm'd]; ring))) heq hhr
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨k, rfl⟩; exact hspan k
  have hstep := H.exists_closer_approximation hβ himm hsurj α hα1 γd hγdI hγda hh1 (fun q => wa (kk q)) (fun q => Wa (kk q))
    (fun q l => hwaR (kk q) l) hlift ξ' a hmin hnear
  have hmemc : ∀ l, cc l ∈ K1 := by
    intro l; rw [hccd, Finset.sum_apply]
    apply K1.sum_mem; intro q _
    simp only [Pi.smul_apply, smul_eq_mul]
    apply K1.mul_mem (hKK (a q).2)
    simp only [hwad]; apply K1.sum_mem; intro i' _
    apply K1.mul_mem (hβ.1 i').1
    unfold weightedValuation; split_ifs
    · exact K1.div_mem (aeval_mem hKK (fun i => (hsK i).1) _) (aeval_mem hKK (fun i => (hsK i).1) _)
    · exact K1.zero_mem
  intro l
  refine InfimumDistance.infDist_lt_of_attained K1 himm (ξ l) (c₀ l + cc l) (K1.add_mem (hc₀K l) (hmemc l)) 1
    one_pos ?_
  have := (norm_le_pi_norm (ξ' - cc) l).trans hstep
  simpa [hξ'd, sub_sub] using this

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
