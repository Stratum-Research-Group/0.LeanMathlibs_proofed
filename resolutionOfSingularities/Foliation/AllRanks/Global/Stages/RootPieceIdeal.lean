import Foliation.AllRanks.Global.Stages.IdealComparisonAlongMaps
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem filtrationLeAt_map_exists_unit {M M' : Type u} [CommRing M] [CommRing M'] (σ : M →+* M') (P : Ideal M') (hP : P.IsPrime)
    {C C' : ℚ → Ideal M} (h : FiltrationLeAt (P.comap σ) C C') (e : ℚ) :
    ∀ t ∈ (C e).map σ, ∃ u ∉ P, u * t ∈ (C' e).map σ := by
  intro t ht
  have ht' : t ∈ Ideal.span (σ '' (C e : Set M)) := ht
  clear ht
  induction ht' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨w, hw, hwa⟩ := h e a ha
    exact ⟨σ w, hw, by rw [← map_mul]; exact Ideal.mem_map_of_mem σ hwa⟩
  | zero => exact ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), by rw [mul_zero]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u1, hu1, h1⟩ := hx
    obtain ⟨u2, hu2, h2⟩ := hy
    refine ⟨u1 * u2, fun hm => (hP.mem_or_mem hm).elim hu1 hu2, ?_⟩
    have e1 : u1 * u2 * (x + y) = u2 * (u1 * x) + u1 * (u2 * y) := by ring
    rw [e1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  | smul c x _ hx =>
    obtain ⟨u1, hu1, h1⟩ := hx
    refine ⟨u1, hu1, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ h1

set_option maxHeartbeats 1600000 in

theorem rootPiece_ideal_eq {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (hΔ : Δ.IsLieDatum) (σ : M →+* M')
    (Dh : Fin Δ.rank → IntDerivation M') (hcomp : Δ.CompatibleDerivations σ Dh) (hΔh : (Δ.baseChange σ Dh).IsLieDatum)
    (π : M →+* E) (π' : M' →+* E) (hπ : ∀ m, π' (σ m) = π m) (hRker : (Δ.baseChange σ Dh).ideal ≤ RingHom.ker π')
    (v : List ℚ) (ci : BlowupChartData M' Δ.rank) (hci : ci.ChartHypotheses (Δ.baseChange σ Dh) rfl v) (Js : ℚ → Ideal M)
    (hJs : ∀ P' : Ideal M, P'.IsPrime → ¬ (Δ.ideal ≤ P' ∧ InvariantLexLt v (Δ.invariantAt P')) →
      ((Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v → FiltrationEqAt P' Js (Δ.terminalReesAt P')) ∧ (¬ (Δ.ideal ≤ P' ∧ Δ.invariantAt P' = v) → FiltrationTrivialAt P' Js)))
    (Bh : Subalgebra k E) (hBh : ∀ m, π' m ∈ Bh) :
    spanIn Bh (π' '' (ci.reesIdeal ci.exponent : Set M')) = spanIn Bh (π '' (Js ci.exponent : Set M)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlast⟩ := hci
  have hboth : ∀ P : Ideal M', P.IsPrime → RingHom.ker π' ≤ P →
      (((∀ y ∈ ci.reesIdeal ci.exponent, ∃ u ∉ P, u * y ∈ (Js ci.exponent).map σ) ∧
        (∀ y ∈ (Js ci.exponent).map σ, ∃ u ∉ P, u * y ∈ ci.reesIdeal ci.exponent)) ∨
      ((∃ z ∈ Js ci.exponent, σ z ∉ P) ∧ (∃ z ∈ ci.reesIdeal ci.exponent, z ∉ P))) := by
    intro P hP hker
    have hRP : (Δ.baseChange σ Dh).ideal ≤ P := hRker.trans hker
    have hRq : Δ.ideal ≤ P.comap σ := Ideal.map_le_iff_le_comap.1 hRP
    have hqP : (P.comap σ).IsPrime := Ideal.comap_isPrime σ P
    obtain ⟨-, hinv, hEqJ⟩ := AnyUniverse.invariantBaseChange Δ σ Dh (P.comap σ) P hΔ hΔh hcomp hqP hRq hP rfl
    obtain ⟨hle, hEq, hLt⟩ := hlast P hP hRP
    have hnot : ¬ (Δ.ideal ≤ P.comap σ ∧ InvariantLexLt v (Δ.invariantAt (P.comap σ))) :=
      fun h => not_invariantLexLt_swap_of_invariantLexLe (by rw [← hinv]; exact hle) h.2
    obtain ⟨hJsEq, hJsTriv⟩ := hJs _ hqP hnot
    have hmul : ∀ a b : M', a ∉ P → b ∉ P → a * b ∉ P := fun a b ha hb hm => (hP.mem_or_mem hm).elim ha hb
    rcases hle with heq | hlt
    · have hq : Δ.invariantAt (P.comap σ) = v := hinv ▸ heq
      obtain ⟨hJ1, hJ2⟩ := hJsEq ⟨hRq, hq⟩
      obtain ⟨hC1, hC2⟩ := (hEq heq).1
      obtain ⟨hB1, hB2⟩ := hEqJ
      left
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨u1, hu1, h1⟩ := hC1 _ y hy
        obtain ⟨u2, hu2, h2⟩ := hB1 _ _ h1
        obtain ⟨u3, hu3, h3⟩ := filtrationLeAt_map_exists_unit σ P hP hJ2 _ _ h2
        refine ⟨u3 * u2 * u1, hmul _ _ (hmul _ _ hu3 hu2) hu1, ?_⟩
        have e1 : u3 * u2 * u1 * y = u3 * (u2 * (u1 * y)) := by ring
        rw [e1]; exact h3
      · obtain ⟨u1, hu1, h1⟩ := filtrationLeAt_map_exists_unit σ P hP hJ1 _ y hy
        obtain ⟨u2, hu2, h2⟩ := hB2 _ _ h1
        obtain ⟨u3, hu3, h3⟩ := hC2 _ _ h2
        refine ⟨u3 * u2 * u1, hmul _ _ (hmul _ _ hu3 hu2) hu1, ?_⟩
        have e1 : u3 * u2 * u1 * y = u3 * (u2 * (u1 * y)) := by ring
        rw [e1]; exact h3
    · right
      have hne : Δ.invariantAt (P.comap σ) ≠ v := by
        intro h
        rw [← hinv] at h
        rw [h] at hlt
        unfold InvariantLexLt at hlt
        exact lt_irrefl _ hlt
      have hT := hJsTriv (fun h => hne h.2)
      obtain ⟨z, hz, hzq⟩ := SetLike.not_le_iff_exists.1 (hT (ci.exponent : ℚ))
      obtain ⟨z', hz', hz'P⟩ := SetLike.not_le_iff_exists.1 (hLt hlt (ci.exponent : ℚ))
      exact ⟨⟨z, hz, hzq⟩, ⟨z', hz', hz'P⟩⟩
  apply Set.Subset.antisymm
  · refine spanIn_le_of_local σ π π' hπ Bh hBh (Js ci.exponent) (ci.reesIdeal ci.exponent) (fun P hP hker => ?_)
    rcases hboth P hP hker with ⟨h1, -⟩ | ⟨h2, -⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · have h1 : spanIn Bh (π '' (Js ci.exponent : Set M)) ⊆ spanIn Bh (π' '' ((Js ci.exponent).map σ : Set M')) := by
      intro x hx
      have hx' : x ∈ Submodule.span Bh (π '' (Js ci.exponent : Set M)) := hx
      clear hx
      show x ∈ Submodule.span Bh (π' '' ((Js ci.exponent).map σ : Set M'))
      refine Submodule.span_le.2 ?_ hx'
      rintro _ ⟨z, hz, rfl⟩
      exact Submodule.subset_span ⟨σ z, Ideal.mem_map_of_mem σ hz, hπ z⟩
    refine h1.trans (spanIn_le_of_local (RingHom.id M') π' π' (fun _ => rfl) Bh hBh (ci.reesIdeal ci.exponent) ((Js ci.exponent).map σ)
      (fun P hP hker => ?_))
    rcases hboth P hP hker with ⟨-, h1⟩ | ⟨-, h2⟩
    · left
      intro y hy
      obtain ⟨u, hu, huy⟩ := h1 y hy
      exact ⟨u, hu, by rw [Ideal.map_id]; exact huy⟩
    · right
      exact h2

end Foliation.AllRanks.Global.Stages

end
