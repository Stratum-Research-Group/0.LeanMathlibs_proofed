import LargeCharacteristic.Mixed.LogGerm.Graded
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Mixed.LogGerm.SolveCoreFlat
import LargeCharacteristic.LimitLemma.ExpansionContinuity

noncomputable section

universe u

open scoped ENNReal Classical

namespace LargeCharacteristic.Mixed

section SolveCore

variable {κ : Type u} [Field κ] {a t b : ℕ}

def solveCoreHomogeneous (nY : Fin a → ℕ) (nE : Fin t → ℕ) (d : ℕ)
    (P : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) : Prop :=
  ∀ (mE : Fin t →₀ ℕ) (mYU : (Fin a ⊕ Fin b) →₀ ℕ),
    MvPowerSeries.coeff mYU (MvPowerSeries.coeff mE P) ≠ 0 →
      ∑ j, mE j * nE j + ∑ j, mYU (Sum.inl j) * nY j = d

def solveCoreDegreeZero (δ : Fin t → ℤ)
    (P : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) : Prop :=
  ∀ (mE : Fin t →₀ ℕ) (mYU : (Fin a ⊕ Fin b) →₀ ℕ),
    MvPowerSeries.coeff mYU (MvPowerSeries.coeff mE P) ≠ 0 → ∑ j, (mE j : ℤ) * δ j = 0

def solveCoreUEmb : MvPowerSeries (Fin b) κ →+*
    MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ) :=
  (MvPowerSeries.C).comp (MvPowerSeries.rename (R := κ) (Function.Embedding.inr)).toRingHom

def solveCoreY (j : Fin a) : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ) :=
  MvPowerSeries.C (MvPowerSeries.X (Sum.inl j))

private theorem solveCoreTr_coeff (P : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ))
    (mYU : Fin a ⊕ Fin b →₀ ℕ) (mE : Fin t →₀ ℕ) :
    MvPowerSeries.coeff mYU (MvPowerSeries.coeff mE P) =
      MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (mYU, mE))
        (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ P) := by
  rw [solveCoreFlat_coeff, Equiv.apply_symm_apply]

private theorem solveCoreTr_deg (nY : Fin a → ℕ) (nE : Fin t → ℕ) (m : (Fin a ⊕ Fin b) ⊕ Fin t →₀ ℕ) :
    ∑ s, m s * solveCoreDeg (b := b) nY nE s =
      ∑ j, (Finsupp.sumFinsuppEquivProdFinsupp m).2 j * nE j +
        ∑ j, (Finsupp.sumFinsuppEquivProdFinsupp m).1 (Sum.inl j) * nY j := by
  simp only [Fintype.sum_sum_type, solveCoreDeg, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.snd_sumFinsuppEquivProdFinsupp]
  ring

private theorem solveCoreTr_degZ (δ : Fin t → ℤ) (m : (Fin a ⊕ Fin b) ⊕ Fin t →₀ ℕ) :
    ∑ s, (m s : ℤ) * Sum.elim (0 : Fin a ⊕ Fin b → ℤ) δ s =
      ∑ j, ((Finsupp.sumFinsuppEquivProdFinsupp m).2 j : ℤ) * δ j := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, Finsupp.snd_sumFinsuppEquivProdFinsupp]

private theorem solveCoreTr_hom (nY : Fin a → ℕ) (nE : Fin t → ℕ) (D : ℕ)
    (P : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) :
    solveCoreHomogeneous nY nE D P ↔
      solveCoreHom (solveCoreDeg (b := b) nY nE) D (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ P) := by
  constructor
  · intro H m hm
    rw [solveCoreFlat_coeff] at hm
    rw [solveCoreTr_deg]
    exact H _ _ hm
  · intro H mE mYU hm
    rw [solveCoreTr_coeff] at hm
    have := H _ hm
    rw [solveCoreTr_deg, Equiv.apply_symm_apply] at this
    exact this

private theorem solveCoreTr_homZ (δ : Fin t → ℤ)
    (P : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) :
    solveCoreDegreeZero δ P ↔
      solveCoreHomZ (Sum.elim (0 : Fin a ⊕ Fin b → ℤ) δ) (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ P) := by
  constructor
  · intro H m hm
    rw [solveCoreFlat_coeff] at hm
    rw [solveCoreTr_degZ]
    exact H _ _ hm
  · intro H mE mYU hm
    rw [solveCoreTr_coeff] at hm
    have := H _ hm
    rw [solveCoreTr_degZ, Equiv.apply_symm_apply] at this
    exact this

private theorem solveCoreTr_sum_inl (x : Fin a ⊕ Fin b →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.embDomain (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) x) =
        (x, 0) := by
  apply Prod.ext
  · ext s
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    exact Finsupp.embDomain_apply_self _ _ _
  · ext j
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    exact Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨s, hs⟩; cases hs)

private theorem solveCoreTr_kill :
    (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)).toRingHom.comp
        (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ).toRingHom =
      (MvPowerSeries.constantCoeff : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ) →+* _) := by
  ext P x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  rw [MvPowerSeries.coeff_killCompl, solveCoreFlat_coeff, solveCoreTr_sum_inl,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem solveCoreTr_C (q : MvPowerSeries (Fin a ⊕ Fin b) κ) :
    solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ (MvPowerSeries.C q) =
      MvPowerSeries.rename (R := κ)
        ⇑(Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) q := by
  classical
  ext m
  rw [solveCoreFlat_coeff, MvPowerSeries.coeff_C]
  by_cases hm : (Finsupp.sumFinsuppEquivProdFinsupp m).2 = 0
  · rw [if_pos hm]
    have hme : m = Finsupp.embDomain
        (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)
          (Finsupp.sumFinsuppEquivProdFinsupp m).1 := by
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      rw [solveCoreTr_sum_inl, ← hm]
    conv_rhs => rw [hme]
    rw [MvPowerSeries.coeff_embDomain_rename]
  · rw [if_neg hm]
    symm
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply hm
    rw [← Finsupp.embDomain_eq_mapDomain] at hx
    rw [← hx, solveCoreTr_sum_inl]

private theorem solveCoreTr_spanX {g : MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)}
    (h0 : MvPowerSeries.constantCoeff g = 0) : g ∈ Ideal.span (Set.range MvPowerSeries.X) := by
  rw [ExpansionContinuity.eq_sum_X_mul_part h0]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem solveCoreTr_inv_le {N₀ : ℕ} (g : Gauge N₀) {m : ℕ}
    (f : MonicSystem (MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) (Fin m)) :
    (f.map (solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ).toRingHom).inv g ≤ logSystemInv g f := by
  simp only [logSystemInv, le_iInf_iff]
  intro κ' hκ' τ hτ Φ'
  set Φ := solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ with hΦ
  have hc : Fintype.card ((Fin a ⊕ Fin b) ⊕ Fin t) = Fintype.card τ := by
    have h1 := ringKrullDim_eq_of_ringEquiv (Φ.symm.trans Φ')
    rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries] at h1
    exact_mod_cast h1
  have hmap : f.map Φ'.toRingHom = (f.map Φ.toRingHom).map (Φ.symm.trans Φ').toRingHom := by
    rw [MonicSystem.map_map]
    congr 1
    ext x
    simp
  rw [hmap, MonicSystem.inv_map_ringEquiv _ (Φ.symm.trans Φ') (Fintype.equivOfCardEq hc) g]

theorem logSolveCore {p : ℕ} [Fact p.Prime] [CharP κ p] [Infinite κ] {N₀ : ℕ} [NeZero N₀]
    (g : Gauge N₀) (hg : g.Good p) (hvars : a + t + b ≤ N₀ - 1) (nY : Fin a → ℕ)
    (hnY : ∀ j, 0 < nY j) (nE : Fin t → ℕ) (hnE : ∀ j, 0 < nE j) (N : ℕ) (hN : 0 < N)
    (w : Fin a → ℚ) (hw : ∀ j, w j = (nY j : ℚ) / N) (hw1 : ∀ j, w j ≤ 1) {m : ℕ}
    (f : MonicSystem (MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)) (Fin m))
    (hhom : ∀ i l, l ≤ f.deg → solveCoreHomogeneous nY nE (l * N) ((f.f i).coeff (f.deg - l)))
    (hopt : ∃ C : Centre (Fin a ⊕ Fin b) κ, C.Y = MvPowerSeries.X ∧
      C.w = Sum.elim (fun j => (w j : ℝ)) (fun _ => 0) ∧
      (f.map MvPowerSeries.constantCoeff).IsOptimal g 0 C)
    (hinv : logSystemInv g f ≤ ENNReal.ofReal (g.psi fun j => (w j : ℝ)))
    {r : ℕ} (Δ : Fin r → Fin t → ℤ)
    (hΔ : ∀ k i n, solveCoreDegreeZero (Δ k) ((f.f i).coeff n)) :
    ∃ (h : Fin a → MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ))
      (c : Fin m → MvPowerSeries (Fin t) (MvPowerSeries (Fin a ⊕ Fin b) κ)),
      (∀ j, h j ∈ Ideal.span (Set.range MvPowerSeries.X) ∧
        solveCoreHomogeneous nY nE (nY j) (h j) ∧ ∀ k, solveCoreDegreeZero (Δ k) (h j)) ∧
      (∀ i, c i ∈ Ideal.span (Set.range MvPowerSeries.X) ∧
        solveCoreHomogeneous nY nE N (c i) ∧ ∀ k, solveCoreDegreeZero (Δ k) (c i)) ∧
      ∀ i l, 1 ≤ l → l ≤ f.deg →
        ∃ P : MvPolynomial (Fin a) (MvPowerSeries (Fin b) κ),
          P.IsWeightedHomogeneous (fun j => nY j) (l * N) ∧
          (Polynomial.taylor (c i) (f.f i)).coeff (f.deg - l) =
            MvPolynomial.eval₂ solveCoreUEmb (fun j => solveCoreY j + h j) P := by
  classical
  have hvars' : a + b + t ≤ N₀ := by omega
  set Φ := solveCoreFlat (Fin a ⊕ Fin b) (Fin t) κ with hΦ
  set F := f.map Φ.toRingHom with hF
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hw' : ∀ j, (N : ℝ) * ((w j : ℚ) : ℝ) = nY j := fun j => by
    rw [hw j]
    push_cast
    field_simp
  have hw1' : ∀ j, ((w j : ℚ) : ℝ) ≤ 1 := fun j => by exact_mod_cast hw1 j
  have hwR0 : ∀ s, 0 ≤ Sum.elim (fun j => ((w j : ℚ) : ℝ)) (0 : Fin b → ℝ) s := by
    rintro (j | j)
    · have h1 := hw' j
      have h2 : (0 : ℝ) ≤ nY j := Nat.cast_nonneg _
      show 0 ≤ ((w j : ℚ) : ℝ)
      by_contra hneg
      push Not at hneg
      nlinarith
    · exact le_rfl
  obtain ⟨C, hCY, hCw, hCopt⟩ := hopt
  have hCstd : C = Centre.standard (Sum.elim (fun j => ((w j : ℚ) : ℝ)) (0 : Fin b → ℝ)) hwR0 :=
    MonicSystem.scaling_centre_eq hCY (by rw [hCw]; rfl)
  have hf0 : f.map MvPowerSeries.constantCoeff = F.map (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)).toRingHom := by
    rw [hF, MonicSystem.map_map, solveCoreTr_kill]
  have hoptF : (F.map (MvPowerSeries.killCompl (R := κ)
      (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t)).toRingHom).IsOptimal g 0
        (Centre.standard (Sum.elim (fun j => ((w j : ℚ) : ℝ)) (0 : Fin b → ℝ)) hwR0) := by
    rw [← hf0, ← hCstd]
    exact hCopt
  have hinvF : F.inv g ≤ ENNReal.ofReal (g.psi fun j => ((w j : ℚ) : ℝ)) :=
    (solveCoreTr_inv_le g f).trans hinv
  have hhomF : ∀ i l, l ≤ F.deg →
      solveCoreHom (solveCoreDeg (b := b) nY nE) (l * N) ((F.f i).coeff (F.deg - l)) := by
    intro i l hl
    rw [hF, MonicSystem.map_deg] at hl ⊢
    rw [MonicSystem.map_f, Polynomial.coeff_map]
    exact (solveCoreTr_hom nY nE (l * N) _).1 (hhom i l hl)
  have hΔF : ∀ k i n, solveCoreHomZ (Sum.elim (0 : Fin a ⊕ Fin b → ℤ) (Δ k)) ((F.f i).coeff n) := by
    intro k i n
    rw [hF, MonicSystem.map_f, Polynomial.coeff_map]
    exact (solveCoreTr_homZ (Δ k) _).1 (hΔ k i n)
  obtain ⟨hW, cW, hhW, hcW, hP⟩ := solveCore_flat g hg hvars' nY hnY nE hnE N hN
    (fun j => ((w j : ℚ) : ℝ)) hw' hw1' F hhomF hwR0 hoptF hinvF Δ hΔF
  have hcc : ∀ x, MvPowerSeries.constantCoeff (Φ.symm x) =
      MvPowerSeries.killCompl (R := κ)
        (Function.Embedding.inl : Fin a ⊕ Fin b ↪ (Fin a ⊕ Fin b) ⊕ Fin t) x := by
    intro x
    rw [← solveCoreTr_kill, RingHom.comp_apply, ← hΦ]
    simp
  refine ⟨fun j => Φ.symm (hW j), fun i => Φ.symm (cW i), fun j => ⟨?_, ?_, fun k => ?_⟩,
    fun i => ⟨?_, ?_, fun k => ?_⟩, ?_⟩
  · exact solveCoreTr_spanX (by rw [hcc]; exact (hhW j).1)
  · rw [solveCoreTr_hom, RingEquiv.apply_symm_apply]
    exact (hhW j).2.1
  · rw [solveCoreTr_homZ, RingEquiv.apply_symm_apply]
    exact (hhW j).2.2 k
  · exact solveCoreTr_spanX (by rw [hcc]; exact (hcW i).1)
  · rw [solveCoreTr_hom, RingEquiv.apply_symm_apply]
    exact (hcW i).2.1
  · rw [solveCoreTr_homZ, RingEquiv.apply_symm_apply]
    exact (hcW i).2.2 k
  · intro i l hl1 hl
    have hl' : l ≤ F.deg := by rw [hF, MonicSystem.map_deg]; exact hl
    obtain ⟨P, hPh, hPeq⟩ := hP i l hl1 hl'
    refine ⟨P, hPh, Φ.injective ?_⟩
    have hL : Φ ((Polynomial.taylor (Φ.symm (cW i)) (f.f i)).coeff (f.deg - l)) =
        (Polynomial.taylor (cW i) (F.f i)).coeff (F.deg - l) := by
      rw [hF, MonicSystem.map_deg, MonicSystem.map_f]
      have := Polynomial.coeff_map (p := Polynomial.taylor (Φ.symm (cW i)) (f.f i)) (f := Φ.toRingHom) (f.deg - l)
      rw [Polynomial.map_taylor] at this
      refine this.symm.trans ?_
      congr 2
      simp
    rw [hL, hPeq]
    have hU : (Φ.toRingHom).comp solveCoreUEmb =
        (MvPowerSeries.rename (R := κ) (solveCoreUEmbF a b t)).toRingHom := by
      ext q x
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, solveCoreUEmb,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hΦ, solveCoreTr_C, MvPowerSeries.rename_rename]
      rfl
    have hYh : ∀ j, Φ (solveCoreY j + Φ.symm (hW j)) =
        MvPowerSeries.X (Sum.inl (Sum.inl j)) + hW j := by
      intro j
      rw [map_add, RingEquiv.apply_symm_apply, solveCoreY, hΦ, solveCoreTr_C,
        MvPowerSeries.rename_X]
      rfl
    have := MvPolynomial.eval₂_comp_left Φ.toRingHom solveCoreUEmb
      (fun j => solveCoreY j + Φ.symm (hW j)) P
    rw [hU] at this
    refine Eq.trans ?_ this.symm
    congr 1
    funext j
    exact (hYh j).symm

end SolveCore

end LargeCharacteristic.Mixed

end
