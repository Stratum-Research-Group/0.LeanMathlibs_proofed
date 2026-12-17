import LargeCharacteristic.Mixed.LogGerm.ConeRank

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section ConeRankS0

variable {D : Type u} [CommRing D] [IsLocalRing D] {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin 0 → ℕ}

theorem coneRankS0_monomial (Y : Fin a → D) (nY : Fin a → ℕ) (e : Fin 0 → D) (nE : Fin 0 → ℕ)
    {N l : ℕ} (hN : 0 < N) {g : D}
    (hg : g ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) :
    g ∈ weightedMonomialIdeal Y (fun j => (nY j : ℝ) / N) l := by
  classical
  unfold valuativeMonomialIdeal at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    set βY : Fin a → ℕ := fun j => β j with hβY
    have hY : ∀ i : Fin (a + 0), Fin.append Y e i = Y i := fun i => by
      rw [Fin.append_right_nil Y e rfl]
      rfl
    have hn : ∀ i : Fin (a + 0), Fin.append nY nE i = nY i := fun i => by
      rw [Fin.append_right_nil nY nE rfl]
      rfl
    have hprod : ∏ i, Fin.append Y e i ^ β i = ∏ j, Y j ^ βY j :=
      Finset.prod_congr rfl fun i _ => by rw [hY]
    have hsum : ∑ i, Fin.append nY nE i * β i = ∑ j, nY j * βY j :=
      Finset.sum_congr rfl fun i _ => by rw [hn]
    rw [hprod]
    refine Ideal.subset_span ⟨Finsupp.equivFunOnFinite.symm βY, ?_, by simp [Finsupp.coe_equivFunOnFinite_symm]⟩
    have h1 : ((l * N : ℕ) : ℝ) ≤ ∑ j, ((nY j * βY j : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsum ▸ hβ
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ j, ((Finsupp.equivFunOnFinite.symm βY) j : ℝ) * ((nY j : ℝ) / N) =
        (∑ j, ((nY j * βY j : ℕ) : ℝ)) / N := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finsupp.coe_equivFunOnFinite_symm, Nat.cast_mul]
      ring
    rw [h2, le_div_iff₀ hNpos]
    push_cast at h1 ⊢
    linarith
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => exact Ideal.mul_mem_left _ r hx

def coneRankS0Data [IsReduced D] [IsNoetherianRing D] (e : Fin 0 → D) (nE : Fin 0 → ℕ)
    (x : Fin m → D) (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ) (hN : 0 < N)
    (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) :
    ConeRankData D where
  m := m
  μ := fun i => (coneRank_exists_relation e nE x Y N nY hmem i).choose
  e := a
  x := x
  Y := Y
  N := N
  n := nY
  N_pos := hN
  n_pos := hnY
  c := fun i l => (coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose l
  c_mem := fun i l _ _ => coneRankS0_monomial Y nY e nE hN
    ((coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose_spec.2.1 l)
  relation := fun i => (coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose_spec.2.2

theorem coneRankS0_P [IsReduced D] [IsNoetherianRing D] {e : Fin 0 → D} (hN : 0 < N)
    (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (hker : logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})) :
    (coneRankS0Data e nE x Y N nY hN hnY hmem).P =
      RingHom.ker (algebraMap D (logGr x Y e N nY nE)) := by
  change _ = logConeKer x Y e N nY nE
  rw [hker]
  have h0 : {z | ∃ j : Fin 0, 0 < nE j ∧ z = e j} = (∅ : Set D) := by
    ext z
    simp
  rw [h0, Set.union_empty]
  rfl

end ConeRankS0

end LargeCharacteristic.Mixed

end
