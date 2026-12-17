import LargeCharacteristic.Mixed.LogGerm.CompareLevels
import LargeCharacteristic.Mixed.LogGerm.Compare

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropRecognise

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem logDropRecognise_rat (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w)
    (hx' : ∀ i, x' i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1)
    (hY' : ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) (w' j))
    (q : Fin s → ℚ) (hq : ∀ j, ε j < q j) :
    (fun j => (q j : ℝ)) ∈ logOmega (e := e) x' Y' w' := by
  classical
  have hqL : (fun j => (q j : ℝ)) ∈ logOmega (e := e) x Y w :=
    compareLevels_omega_mono hε fun j => (hq j).le
  have hq0 : ∀ j, 0 < q j := fun j => by
    have := lt_of_le_of_lt (hε.1 j) (hq j)
    exact_mod_cast this
  set M : ℕ := (∏ j, (w j).den) * ∏ j, (q j).den with hM
  have hMpos : 0 < M := Nat.mul_pos (Finset.prod_pos fun j _ => (w j).den_pos)
    (Finset.prod_pos fun j _ => (q j).den_pos)
  obtain ⟨nY, hnY⟩ := compareLevels_common_den w (fun j => (hL.2.2.1 j).1.le) M hMpos
    (fun j => Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  obtain ⟨nE, hnE⟩ := compareLevels_common_den q (fun j => (hq0 j).le) M hMpos
    (fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _)
  have hqR : (fun j => (q j : ℝ)) = fun j => (nE j : ℝ) / M := by
    funext j
    rw [hnE j]
    push_cast
    rfl
  have hMq : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hEpos : ∀ j, 0 < nE j := fun j => by
    have h := hq0 j
    rw [hnE j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hMq).1 h
  have hmem : (fun j => (nE j : ℝ) / M) ∈ logOmega (e := e) x Y w := by
    rw [← hqR]
    exact hqL
  have hS := compareLevels_setting g hD hL hMpos hnY hEpos hmem
  have hlev : ∀ (c : ℝ) (z : D), 0 < c → c ≤ 1 →
      z ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) c →
      z ∈ logFiltration (e := e) x Y w (fun j => (nE j : ℝ) / M) c := by
    intro c z hc hc1 hz
    rw [← hqR, ← logLevel_eq_logFiltration g hD hL hqL hc hc1]
    exact compareLevels_level_mono (fun k => by
      induction k using Fin.addCases with
      | left j => simp
      | right j => simpa using (hq j).le) c hz
  have hch := (logCompare_change g hS hNg hg hL' (fun i => hlev 1 _ one_pos le_rfl (hx' i))
    (fun j => hlev _ _ (by exact_mod_cast (hL'.2.2.1 j).1) (by exact_mod_cast (hL'.2.2.1 j).2)
      (hY' j))).1
  rw [hqR]
  exact hch

theorem logDropRecognise_of_levels (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL : IsLogGermLift (e := e) g x Y u w)
    {m' a' f' : ℕ} {x' : Fin m' → D} {Y' : Fin a' → D} {u' : Fin f' → D} {w' : Fin a' → ℚ}
    (hL' : IsLogGermLift (e := e) g x' Y' u' w') {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w)
    (hx' : ∀ i, x' i ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) 1)
    (hY' : ∀ j, Y' j ∈ valuativeLevel (Fin.append Y e) (Fin.append (fun j => (w j : ℝ)) ε) (w' j)) :
    ε ∈ logOmega (e := e) x' Y' w' := by
  have hclosed := logOmega_isClosed g hD hL'
  have hex : ∀ (n : ℕ) (j : Fin s), ∃ r : ℚ, ε j < r ∧ (r : ℝ) < ε j + 1 / ((n : ℝ) + 1) :=
    fun n j => exists_rat_btwn (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  choose q hq using hex
  refine hclosed.mem_of_tendsto (f := fun n : ℕ => fun j => ((q n j : ℚ) : ℝ))
    (b := Filter.atTop) ?_ (Filter.Eventually.of_forall fun n =>
      logDropRecognise_rat g hD hNg hg hL hL' hε hx' hY' (q n) fun j => (hq n j).1)
  refine tendsto_pi_nhds.2 fun j => ?_
  have h2 : Filter.Tendsto (fun n : ℕ => ε j + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (ε j)) := by
    simpa using (tendsto_const_nhds (x := ε j)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hq n j).1.le) (fun n => (hq n j).2.le)

end DropRecognise

end LargeCharacteristic.Mixed

end
