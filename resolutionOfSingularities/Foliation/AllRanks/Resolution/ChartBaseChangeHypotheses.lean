import Foliation.AllRanks.Resolution.ChartBaseChangeDegrees

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ChartBaseChange

open Polynomial Resolution BlowupChartGenerators

variable {M M' : Type u} [CommRing M] [CommRing M']

theorem filtrationLeAt_map (σ : M →+* M') (P : Ideal M') (hP : P.IsPrime) (C C' : ℚ → Ideal M)
    (h : FiltrationLeAt (P.comap σ) C C') : FiltrationLeAt P (fun e => (C e).map σ) (fun e => (C' e).map σ) := by
  intro e y hy
  simp only at hy ⊢
  rw [Ideal.map, Ideal.span] at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨u, hu, huz⟩ := h e z hz
    exact ⟨σ u, fun hm => hu (Ideal.mem_comap.mpr hm), by rw [← _root_.map_mul]; exact Ideal.mem_map_of_mem σ huz⟩
  | zero => exact ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1), by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨u1, hu1, h1⟩ := hx
    obtain ⟨u2, hu2, h2⟩ := hz
    refine ⟨u1 * u2, fun hm => (hP.mem_or_mem hm).elim hu1 hu2, ?_⟩
    have : u1 * u2 * (x + z) = u2 * (u1 * x) + u1 * (u2 * z) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  | smul a x _ hx =>
    obtain ⟨u, hu, h1⟩ := hx
    refine ⟨u, hu, ?_⟩
    rw [smul_eq_mul, show u * (a * x) = a * (u * x) by ring]
    exact Ideal.mul_mem_left _ _ h1

theorem filtrationLeAt_trans (P : Ideal M') (hP : P.IsPrime) (A B C : ℚ → Ideal M') (h1 : FiltrationLeAt P A B)
    (h2 : FiltrationLeAt P B C) : FiltrationLeAt P A C := by
  intro e y hy
  obtain ⟨u, hu, huy⟩ := h1 e y hy
  obtain ⟨u', hu', h'⟩ := h2 e _ huy
  exact ⟨u' * u, fun hm => (hP.mem_or_mem hm).elim hu' hu, by rw [mul_assoc]; exact h'⟩

theorem isUnit_natCast_of_isLieDatum (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) {B : Type*} [CommRing B] (κ : M →+* B) (n : ℕ)
    (hn : n ≠ 0) : IsUnit ((n : ℕ) : B) := by
  have := (hD.2.1 n hn).map κ
  rwa [_root_.map_natCast] at this

variable (Δ : DerivationDatum M) (σ : M →+* M') (D' : Fin Δ.rank → IntDerivation M') (ci : BlowupChartData M Δ.rank)

theorem hyp_chartInputMap (v : List ℚ) (h : ci.ChartHypotheses Δ rfl v) (hD' : (Δ.baseChange σ D').IsLieDatum)
    (hC : Δ.CompatibleDerivations σ D') (h3 : AnyUniverse.InvariantBaseChange.{u}) : (chartInputMap σ ci).ChartHypotheses (Δ.baseChange σ D') rfl v := by
  obtain ⟨h1, h2, h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨hD', h2, h3', h4, h5, ?_, ?_, existsUnique_decomposition_mapped_basis Δ σ ci h8, h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ l i : Fin ci.numContacts, (Δ.baseChange σ D').action (fun j => σ (ci.transversalField l (Fin.cast rfl j))) (σ (ci.contact i)) =
      if l = i then 1 else 0
    intro l i
    refine (act_map_baseChange Δ σ D' hC (fun j => ci.transversalField l (Fin.cast rfl j)) (ci.contact i)).trans ?_
    rw [h6 l i]
    split_ifs <;> simp
  · show ∀ (t : Fin ci.complementRank) (i : Fin ci.numContacts),
      (Δ.baseChange σ D').action (fun j => σ (ci.β t (Fin.cast rfl j))) (σ (ci.contact i)) = 0
    intro t i
    refine (act_map_baseChange Δ σ D' hC (fun j => ci.β t (Fin.cast rfl j)) (ci.contact i)).trans ?_
    rw [h7 t i, _root_.map_zero]
  · intro q hq
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    exact h10 q0 hq0
  · rw [jr_chartInputMap]
    exact Ideal.mem_map_of_mem σ h11
  · intro l
    rw [jr_chartInputMap]
    exact Ideal.mem_map_of_mem σ (h12 l)
  · intro f hf
    rw [jr_chartInputMap]
    exact Ideal.map_mono (fun g hg => h13 g hg) hf
  · intro i
    have hd : 0 ≤ 1 / ci.invariant i := by
      rcases le_or_gt 0 (ci.invariant i) with ha | ha
      · exact one_div_nonneg.mpr ha
      · exfalso
        have hw : (0 : ℚ) < ci.denominator := by exact_mod_cast h2
        have := h9 i
        have h0 : (ci.denominator : ℚ) / ci.invariant i < 0 := div_neg_of_pos_of_neg hw ha
        have : (0 : ℚ) ≤ (ci.scaledWeight i : ℚ) := Nat.cast_nonneg _
        linarith
    exact hasDegree_Jr_baseChange Δ σ D' ci hC h8 h6 h7 i _ hd (h14 i)
  · have ht : ∀ {α : Type u} (x : Fin ci.numContacts → α), ((List.ofFn x).take ci.numContacts).reverse = (List.ofFn x).reverse := by
      intro α x
      rw [List.take_of_length_le (by simp)]
    have := hasDegree_Jr_baseChange Δ σ D' ci hC h8 h6 h7 ci.numContacts 0 le_rfl (by
      rw [ht]; exact h15)
    have ht' : ((List.ofFn (chartInputMap σ ci).contact).take ci.numContacts).reverse = (List.ofFn (chartInputMap σ ci).contact).reverse := by
      have hlen : (List.ofFn (chartInputMap σ ci).contact).length ≤ ci.numContacts := (List.length_ofFn).le
      rw [List.take_of_length_le hlen]
    rw [ht'] at this
    exact this
  · intro P hP hRP
    have hq : (P.comap σ).IsPrime := Ideal.comap_isPrime σ P
    have hRq : Δ.ideal ≤ P.comap σ := Ideal.map_le_iff_le_comap.mp hRP
    obtain ⟨hrun, hinv, hJq⟩ := h3 Δ σ D' (P.comap σ) P h1 hD' hC hq hRq hP rfl
    obtain ⟨hle, heq, hlt⟩ := h16 (P.comap σ) hq hRq
    rw [hinv]
    have hJ' : (chartInputMap σ ci).reesIdeal = fun e => (ci.reesIdeal e).map σ := _root_.funext (jr_chartInputMap σ ci)
    refine ⟨hle, fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨hE, hrun0⟩ := heq hv
      refine ⟨?_, ?_⟩
      · rw [hJ']
        exact ⟨filtrationLeAt_trans P hP _ _ _ (filtrationLeAt_map σ P hP _ _ hE.1) hJq.2,
          filtrationLeAt_trans P hP _ _ _ hJq.1 (filtrationLeAt_map σ P hP _ _ hE.2)⟩
      · have hxs : (chartInputMap σ ci).contactList = ci.contactList.map σ := by
          simp only [BlowupChartData.contactList, chartInputMap, List.map_reverse, List.map_ofFn]
        rw [hxs]
        exact (hrun ci.contactList hrun0).1
    · intro e hle'
      rw [jr_chartInputMap] at hle'
      exact hlt hv e (Ideal.map_le_iff_le_comap.mp hle')

end Foliation.AllRanks.Resolution.ChartBaseChange
