import LargeCharacteristic.Stage.PhaseOneCentreIdeals

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

section Filtration

variable {A : Type*} [CommRing A] (G : ℝ → Ideal A)

theorem filtrationGen_term_le {a : ℝ} {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 < b i ∧ b i ≤ 1)
    (hab : a ≤ ∑ i, b i) : ∏ i, G (b i) ≤ generatedFiltration G a :=
  le_iSup_of_le m (le_iSup_of_le b (le_iSup_of_le ⟨hb, hab⟩ le_rfl))

theorem filtrationGen_eq_top {a : ℝ} (ha : a ≤ 0) : generatedFiltration G a = ⊤ := by
  have h := filtrationGen_term_le G (a := a) (m := 0) (fun i => i.elim0) (fun i => i.elim0)
    (by simpa using ha)
  rw [eq_top_iff, ← Ideal.one_eq_top]
  simpa using h

theorem filtrationGen_antitone {a a' : ℝ} (h : a ≤ a') :
    generatedFiltration G a' ≤ generatedFiltration G a := by
  unfold generatedFiltration
  refine iSup_le fun m => iSup_le fun b => iSup_le fun hb => ?_
  exact le_iSup_of_le m (le_iSup_of_le b (le_iSup_of_le ⟨hb.1, h.trans hb.2⟩ le_rfl))

theorem filtrationGen_mul_le (a a' : ℝ) :
    generatedFiltration G a * generatedFiltration G a' ≤ generatedFiltration G (a + a') := by
  unfold generatedFiltration
  rw [Ideal.iSup_mul]
  refine iSup_le fun m => ?_
  rw [Ideal.iSup_mul]
  refine iSup_le fun b => ?_
  rw [Ideal.iSup_mul]
  refine iSup_le fun hb => ?_
  rw [Ideal.mul_iSup]
  refine iSup_le fun m' => ?_
  rw [Ideal.mul_iSup]
  refine iSup_le fun b' => ?_
  rw [Ideal.mul_iSup]
  refine iSup_le fun hb' => ?_
  refine le_iSup_of_le (m + m') (le_iSup_of_le (Fin.append b b') (le_iSup_of_le ⟨?_, ?_⟩ ?_))
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Fin.append_left] using hb.1 i
    · simpa [Fin.append_right] using hb'.1 i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith [hb.2, hb'.2]
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact le_rfl

theorem filtrationGen_le_of_level {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    G b ≤ generatedFiltration G b := by
  have h := filtrationGen_term_le G (a := b) (m := 1) (fun _ => b) (fun _ => ⟨hb, hb'⟩) (by simp)
  simpa using h

theorem filtrationGen_pow_mem {x : A} {c : ℝ} (hx : x ∈ generatedFiltration G c) (k : ℕ) :
    x ^ k ∈ generatedFiltration G (k * c) := by
  induction k with
  | zero => simp [filtrationGen_eq_top G (le_refl (0 : ℝ))]
  | succ k ih =>
    rw [pow_succ]
    have := filtrationGen_mul_le G (k * c) c (Ideal.mul_mem_mul ih hx)
    convert this using 2
    push_cast
    ring

variable {n : ℕ} (g : Fin n → A) (lev : Fin n → ℕ)

def filtrationGen_monomialIdeal (L : ℤ) : Ideal A :=
  Ideal.span {x | ∃ β : Fin n →₀ ℕ, L ≤ ∑ t, (β t : ℤ) * lev t ∧ x = ∏ t, g t ^ β t}

theorem filtrationGen_monomialIdeal_antitone {L L' : ℤ} (h : L ≤ L') :
    filtrationGen_monomialIdeal g lev L' ≤ filtrationGen_monomialIdeal g lev L := by
  refine Ideal.span_mono ?_
  rintro x ⟨β, hβ, rfl⟩
  exact ⟨β, h.trans hβ, rfl⟩

theorem filtrationGen_monomialIdeal_mul (L L' : ℤ) :
    filtrationGen_monomialIdeal g lev L * filtrationGen_monomialIdeal g lev L' ≤
      filtrationGen_monomialIdeal g lev (L + L') := by
  unfold filtrationGen_monomialIdeal
  rw [Ideal.span_mul_span']
  refine Ideal.span_le.2 ?_
  rintro _ ⟨x, ⟨β, hβ, rfl⟩, y, ⟨β', hβ', rfl⟩, rfl⟩
  refine Ideal.subset_span ⟨β + β', ?_, ?_⟩
  · simp only [Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem filtrationGen_one_mem_monomialIdeal :
    (1 : A) ∈ filtrationGen_monomialIdeal g lev 0 :=
  Ideal.subset_span ⟨0, by simp, by simp⟩

theorem filtrationGen_mem_monomialIdeal (t : Fin n) :
    g t ∈ filtrationGen_monomialIdeal g lev (lev t) := by
  classical
  refine Ideal.subset_span ⟨Finsupp.single t 1, ?_, ?_⟩
  · simp [Finsupp.single_apply]
  · rw [Finset.prod_eq_single t (fun s _ hs => by simp [Ne.symm hs])
      (by simp)]
    simp

variable {N : ℕ}

theorem filtrationGen_prod_mem (hN : 0 < N) (hlev : ∀ t, 1 ≤ lev t ∧ lev t ≤ N)
    (hg : ∀ t, g t ∈ G ((lev t : ℝ) / N)) (β : Fin n →₀ ℕ) :
    ∏ t, g t ^ β t ∈ generatedFiltration G (((∑ t, (β t : ℤ) * lev t : ℤ) : ℝ) / N) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlv : ∀ t, g t ∈ generatedFiltration G ((lev t : ℝ) / N) := by
    intro t
    have h1 : (1 : ℝ) ≤ lev t := by exact_mod_cast (hlev t).1
    have h2 : (lev t : ℝ) ≤ N := by exact_mod_cast (hlev t).2
    refine filtrationGen_le_of_level G ?_ ?_ (hg t)
    · exact div_pos (by linarith) hNr
    · rw [div_le_one hNr]; exact h2
  have key : ∀ s : Finset (Fin n), ∏ t ∈ s, g t ^ β t ∈
      generatedFiltration G (∑ t ∈ s, (β t : ℝ) * ((lev t : ℝ) / N)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp [filtrationGen_eq_top G (le_refl (0 : ℝ))]
    · intro t s ht ih
      rw [Finset.prod_insert ht, Finset.sum_insert ht]
      exact filtrationGen_mul_le G _ _
        (Ideal.mul_mem_mul (filtrationGen_pow_mem G (hlv t) _) ih)
  convert key Finset.univ using 2
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem filtrationGen_eq_monomialIdeal (hN : 0 < N) (hlev : ∀ t, 1 ≤ lev t ∧ lev t ≤ N)
    (hg : ∀ t, g t ∈ G ((lev t : ℝ) / N))
    (hcover : ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ L : ℤ, b ≤ (L : ℝ) / N ∧
      G b ≤ filtrationGen_monomialIdeal g lev L)
    (i : ℤ) : generatedFiltration G ((i : ℝ) / N) = filtrationGen_monomialIdeal g lev i := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply le_antisymm
  · unfold generatedFiltration
    refine iSup_le fun m => iSup_le fun b => iSup_le fun hb => ?_
    choose L hL hGL using fun k : Fin m => hcover (b k) (hb.1 k).1 (hb.1 k).2
    have key : ∀ s : Finset (Fin m), ∏ k ∈ s, G (b k) ≤
        filtrationGen_monomialIdeal g lev (∑ k ∈ s, L k) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · rw [Finset.prod_empty, Finset.sum_empty, Ideal.one_eq_top, top_le_iff,
          Ideal.eq_top_iff_one]
        exact filtrationGen_one_mem_monomialIdeal g lev
      · intro t s ht ih
        rw [Finset.prod_insert ht, Finset.sum_insert ht]
        exact (Ideal.mul_mono (hGL t) ih).trans (filtrationGen_monomialIdeal_mul g lev _ _)
    refine (key Finset.univ).trans (filtrationGen_monomialIdeal_antitone g lev ?_)
    have h1 : (i : ℝ) / N ≤ ((∑ k, L k : ℤ) : ℝ) / N := by
      refine hb.2.trans ?_
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun k _ => hL k
    have h2 := (div_le_div_iff_of_pos_right hNr).1 h1
    exact_mod_cast h2
  · refine Ideal.span_le.2 ?_
    rintro x ⟨β, hβ, rfl⟩
    refine filtrationGen_antitone G ?_ (filtrationGen_prod_mem G g lev hN hlev hg β)
    refine div_le_div_of_nonneg_right ?_ hNr.le
    exact_mod_cast hβ

end Filtration

section Generators

variable {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)

theorem filtrationGen_exists_finset [IsNoetherianRing st.algebra] (J : Ideal st.algebra)
    (hJ : IsHomogeneousIdealOf J) :
    ∃ F : Finset st.algebra, (∀ x ∈ F, (x : Laurent R r).IsHomogeneous) ∧
      Ideal.span (F : Set st.algebra) = J := by
  classical
  obtain ⟨F0, hF0⟩ := (IsNoetherian.noetherian J : Submodule.FG J)
  refine ⟨F0.biUnion fun x => (x : Laurent R r).coeff.support.image
      fun l => (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ :
        st.algebra), ?_, ?_⟩
  · intro y hy
    obtain ⟨x, -, hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨l, gradedSub_component_isHomogeneous _ _⟩
  · apply le_antisymm
    · refine Ideal.span_le.2 fun y hy => ?_
      obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
      have hxJ : x ∈ J := by
        rw [← hF0]
        exact Submodule.subset_span (Finset.mem_coe.2 hx)
      exact hJ x hxJ l _
    · rw [← hF0]
      refine Submodule.span_le.2 fun x hx => ?_
      rw [SetLike.mem_coe, gradedSub_eq_sum_component st.algebra_isGraded x]
      refine Ideal.sum_mem _ fun l hl => Ideal.subset_span ?_
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)

theorem filtrationGen_isHomogeneous_prod {n : ℕ} (g : Fin n → st.algebra)
    (hg : ∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous) (β : Fin n →₀ ℕ) :
    (((∏ t, g t ^ β t : st.algebra)) : Laurent R r).IsHomogeneous := by
  classical
  have hone : ((1 : st.algebra) : Laurent R r).IsHomogeneous := by
    refine ⟨0, ?_⟩
    rw [Subalgebra.coe_one, AddMonoidAlgebra.one_def]
    exact Laurent.monomial_isHomogeneousOfDegree _ _
  have hmul : ∀ x y : st.algebra, (x : Laurent R r).IsHomogeneous →
      (y : Laurent R r).IsHomogeneous → ((x * y : st.algebra) : Laurent R r).IsHomogeneous := by
    rintro x y ⟨l, hl⟩ ⟨m, hm⟩
    rw [Subalgebra.coe_mul]
    exact ⟨l + m, isHomogeneousOfDegree_mul hl hm⟩
  have hpow : ∀ (x : st.algebra) (k : ℕ), (x : Laurent R r).IsHomogeneous →
      ((x ^ k : st.algebra) : Laurent R r).IsHomogeneous := by
    intro x k hx
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hx
  have key : ∀ s : Finset (Fin n), (((∏ t ∈ s, g t ^ β t : st.algebra)) : Laurent R r).IsHomogeneous := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using hone
    · intro t s ht ih
      rw [Finset.prod_insert ht]
      exact hmul _ _ (hpow _ _ (hg t)) ih
  exact key Finset.univ

end Generators

section Centre

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem filtrationGen_phaseOne [IsNoetherianRing R] [Algebra.FiniteType k R]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      EFTLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ st.ioAt I q hq)
    {N : ℕ} (hNe : Even N) (hN : 0 < N)
    (hconst : ∀ q ∈ st.phaseOneSigma I io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
      0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
        haveI := hq
        I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N)) :
    (∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (i / N))) ∧
    (∀ i : ℤ, i ≤ 0 → generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (i / N) = ⊤) ∧
    ∃ (n : ℕ) (g : Fin n → st.algebra) (lev : Fin n → ℕ),
      (∀ t, ((g t : st.algebra) : Laurent R r).IsHomogeneous ∧ 1 ≤ lev t ∧ lev t ≤ N) ∧
      ∀ i : ℤ, generatedFiltration (st.phaseOneCentreIdeal I io₀ ep₀) (i / N) =
        Ideal.span {x | ∃ β : Fin n →₀ ℕ, i ≤ ∑ t, (β t : ℤ) * lev t ∧ x = ∏ t, g t ^ β t} := by
  classical
  have := phaseOneSigma_isNoetherianRing st hS1
  set C := st.phaseOneCentreIdeal I io₀ ep₀ with hC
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

end LargeCharacteristic

end
