import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

namespace LargeCharacteristic.Excellent

section Filtration

variable {A : Type*} [CommRing A] (G : ℝ → Ideal A)

variable {n : ℕ} (g : Fin n → A) (lev : Fin n → ℕ)

variable {N : ℕ}

end Filtration

section Generators

variable {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)

end Generators

section Centre

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem filtrationGen_phaseOne [IsNoetherianRing R] [Fact (IsExcellentRing R)]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt (st := st) I q hq)
    {N : ℕ} (hNe : Even N) (hN : 0 < N)
    (hconst : ∀ q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
      0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
        haveI := hq
        I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N)) :
    (∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N))) ∧
    (∀ i : ℤ, i ≤ 0 → generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N) = ⊤) ∧
    ∃ (n : ℕ) (g : Fin n → st.algebra) (lev : Fin n → ℕ),
      (∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous ∧ 1 ≤ lev t ∧ lev t ≤ N) ∧
      ∀ i : ℤ, generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (i / N) =
        Ideal.span {x | ∃ β : Fin n →₀ ℕ, i ≤ ∑ t, (β t : ℤ) * lev t ∧ x = ∏ t, g t ^ β t} := by
  classical
  have := phaseOneSigma_isNoetherianRing st hS1
  set C := AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ with hC
  obtain ⟨M, hM⟩ := hNe
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMr : (N : ℝ) = M + M := by exact_mod_cast hM
  have hMz : (N : ℤ) = M + M := by exact_mod_cast hM
  obtain ⟨hmin, -⟩ := phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle

  have hround : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ j : ℕ, j < M ∧ b ≤ (2 * (j : ℝ) + 2) / N ∧
      C b = C ((2 * (j : ℝ) + 2) / N) := by
    intro b hb0 hb1
    set c : ℤ := ⌈b * N / 2⌉ with hc
    have hc1 : b * N / 2 ≤ (c : ℝ) := Int.le_ceil _
    have hc2 : (c : ℝ) < b * N / 2 + 1 := Int.ceil_lt_add_one _
    have hbN : b * N ≤ N := by nlinarith
    have hcM : c ≤ (M : ℤ) := Int.ceil_le.2 (by push_cast; linarith)
    have hc0 : 0 < c := Int.ceil_pos.2 (by positivity)
    have hz0 : (0 : ℤ) ≤ c - 1 := by omega
    have hzN : 2 * (c - 1) + 2 ≤ (N : ℤ) := by omega
    have hlt : 2 * ((c - 1 : ℤ) : ℝ) / N < b := by
      rw [div_lt_iff₀ hNr]
      push_cast
      linarith
    have hle' : b ≤ (2 * ((c - 1 : ℤ) : ℝ) + 2) / N := by
      rw [le_div_iff₀ hNr]
      push_cast
      linarith
    have hjc : (((c - 1).toNat : ℕ) : ℝ) = ((c - 1 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz0
    refine ⟨(c - 1).toNat, by omega, ?_, ?_⟩
    · rw [hjc]; exact hle'
    · rw [hjc]
      ext x
      rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle,
        phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
      refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun hq => ?_
      rw [hconst q (hmin hq) ‹_› (c - 1) b hz0 hzN hlt hle']

  have hlevel : ∀ j : ℕ, j < M → 0 < (2 * (j : ℝ) + 2) / N ∧ (2 * (j : ℝ) + 2) / N ≤ 1 := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNr]
    have : 2 * j + 2 ≤ N := by omega
    exact_mod_cast this
  have hF : ∀ j : ℕ, ∃ F : Finset st.algebra, j < M →
      (∀ x ∈ F, (x : Laurent R r).IsHomogeneous) ∧
        Ideal.span (F : Set st.algebra) = C ((2 * (j : ℝ) + 2) / N) := by
    intro j
    by_cases hj : j < M
    · obtain ⟨F, hF1, hF2⟩ := filtrationGen_exists_finset st _
        (phaseOneSigma_isHomogeneous_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle
          (hlevel j hj).1 (hlevel j hj).2)
      exact ⟨F, fun _ => ⟨hF1, hF2⟩⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose F hF using hF
  set P : Finset (st.algebra × ℕ) :=
    (Finset.range M).biUnion fun j => (F j).image fun x => (x, 2 * j + 2) with hP
  have hPmem : ∀ p ∈ P, ∃ j, j < M ∧ p.1 ∈ F j ∧ p.2 = 2 * j + 2 := by
    intro p hp
    obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨j, Finset.mem_range.1 hj, hx, rfl⟩
  have hPin : ∀ j, j < M → ∀ x ∈ F j, (x, 2 * j + 2) ∈ P := fun j hj x hx =>
    Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩
  let g : Fin P.card → st.algebra := fun t => (P.equivFin.symm t).1.1
  let lev : Fin P.card → ℕ := fun t => (P.equivFin.symm t).1.2
  have hgl : ∀ t, ∃ j, j < M ∧ g t ∈ F j ∧ lev t = 2 * j + 2 := fun t =>
    hPmem _ (P.equivFin.symm t).2
  have hlev : ∀ t, 1 ≤ lev t ∧ lev t ≤ N := by
    intro t
    obtain ⟨j, hj, -, hl⟩ := hgl t
    omega
  have hgC : ∀ t, g t ∈ C ((lev t : ℝ) / N) := by
    intro t
    obtain ⟨j, hj, hx, hl⟩ := hgl t
    have hcast : ((lev t : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by rw [hl]; push_cast; ring
    rw [hcast, ← (hF j hj).2]
    exact Ideal.subset_span (Finset.mem_coe.2 hx)
  have hcover : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ L : ℤ, b ≤ (L : ℝ) / N ∧
      C b ≤ filtrationGen_monomialIdeal g lev L := by
    intro b hb0 hb1
    obtain ⟨j, hj, hbj, hCb⟩ := hround b hb0 hb1
    refine ⟨2 * j + 2, by push_cast; exact hbj, ?_⟩
    rw [hCb, ← (hF j hj).2]
    refine Ideal.span_le.2 fun x hx => ?_
    have hxP := hPin j hj x (Finset.mem_coe.1 hx)
    have hgx : g (P.equivFin ⟨_, hxP⟩) = x := by simp [g]
    have hlx : lev (P.equivFin ⟨_, hxP⟩) = 2 * j + 2 := by simp [lev]
    have := filtrationGen_mem_monomialIdeal g lev (P.equivFin ⟨_, hxP⟩)
    rw [hgx, hlx] at this
    exact_mod_cast this
  have hrep := filtrationGen_eq_monomialIdeal C g lev hN hlev hgC hcover
  refine ⟨fun i => ?_, fun i hi => ?_, P.card, g, lev, fun t => ⟨?_, hlev t⟩, hrep⟩
  · rw [hrep i]
    refine phaseOneA_isHomogeneous_span st.algebra_isGraded _ ?_
    rintro x ⟨β, -, rfl⟩
    refine filtrationGen_isHomogeneous_prod st g (fun t => ?_) β
    obtain ⟨j, hj, hx, -⟩ := hgl t
    exact (hF j hj).1 _ hx
  · refine filtrationGen_eq_top C ?_
    have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
    exact div_nonpos_of_nonpos_of_nonneg this hNr.le
  · obtain ⟨j, hj, hx, -⟩ := hgl t
    exact (hF j hj).1 _ hx

end Centre

end LargeCharacteristic.Excellent

end
