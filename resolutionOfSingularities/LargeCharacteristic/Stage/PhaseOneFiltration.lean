import LargeCharacteristic.Stage.PhaseOneB
import LargeCharacteristic.Stage.GeneralStepPoints
import LargeCharacteristic.Stage.IdealLevels
import LargeCharacteristic.Stage.LevelSuccessorGood

noncomputable section

universe u

namespace LargeCharacteristic

section Generated

variable {A B : Type*} [CommRing A] [CommRing B]

theorem generatedFiltration_antitone (G : ℝ → Ideal A) : Antitone (generatedFiltration G) :=
  fun _ _ h => iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hc => ⟨⟨hc.1, h.trans hc.2⟩, le_rfl⟩

theorem generatedFiltration_congr {G G' : ℝ → Ideal A} (h : ∀ b, 0 < b → b ≤ 1 → G b = G' b)
    (a : ℝ) : generatedFiltration G a = generatedFiltration G' a := by
  unfold generatedFiltration
  refine iSup_congr fun m => iSup_congr fun b => iSup_congr fun hc => ?_
  exact Finset.prod_congr rfl fun i _ => h (b i) (hc.1 i).1 (hc.1 i).2

theorem generatedFiltration_map (G : ℝ → Ideal A) (φ : A →+* B) (a : ℝ) :
    (generatedFiltration G a).map φ = generatedFiltration (fun b => (G b).map φ) a := by
  unfold generatedFiltration
  simp only [Ideal.map_iSup]
  refine iSup_congr fun m => iSup_congr fun b => iSup_congr fun _ => ?_
  exact map_prod (Ideal.mapHom φ) _ _

theorem generatedFiltration_mul_le (G : ℝ → Ideal A) (a a' : ℝ) :
    generatedFiltration G a * generatedFiltration G a' ≤ generatedFiltration G (a + a') := by
  unfold generatedFiltration
  simp only [Ideal.iSup_mul, Ideal.mul_iSup, iSup_le_iff]
  intro m' b' hb' m b hb
  refine le_trans (le_of_eq ?_) (le_iSup_of_le (m + m') (le_iSup_of_le (Fin.append b b')
    (le_iSup_of_le ⟨?_, ?_⟩ le_rfl)))
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  · intro i
    refine Fin.addCases (fun c => ?_) (fun c => ?_) i
    · simpa using hb.1 c
    · simpa using hb'.1 c
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linarith [hb.2, hb'.2]

end Generated

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ENNReal)) (ep₀ : Fin r → ℝ)

theorem phaseOne_tau_mem_filtration (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) (j : Fin r) :
    st.tauElem j ∈ phaseOneFiltration I st io₀ ep₀ N (e j) := by
  classical
  unfold phaseOneFiltration generatedFiltration
  have hN : (0 : ℝ) < N := by exact_mod_cast hD.pos_N
  by_cases hne : (st.phaseOneSigma I io₀ ep₀).Nonempty
  · by_cases hj : e j = 0
    · have hlev : (∀ i : Fin 0, 0 < (Fin.elim0 i : ℝ) ∧ (Fin.elim0 i : ℝ) ≤ 1) ∧
          (((e j : ℤ) : ℝ) / N) ≤ ∑ i : Fin 0, (Fin.elim0 i : ℝ) := by
        refine ⟨fun i => i.elim0, ?_⟩
        simp [hj]
      have hone : st.tauElem j ∈ ∏ i : Fin 0, st.phaseOneCentreIdeal I io₀ ep₀ (Fin.elim0 i) := by
        simp
      exact Ideal.mem_iSup_of_mem 0 (Ideal.mem_iSup_of_mem Fin.elim0
        (Ideal.mem_iSup_of_mem hlev hone))
    · obtain ⟨q, hq, hpt, hio, hep⟩ := hne
      have hle1 : ep₀ j ≤ 1 := by
        rw [← hep]
        exact Real.sSup_le (fun a ha => ha.2.1) zero_le_one
      have hej : ((e j : ℤ) : ℝ) / N = ep₀ j := by
        rw [Int.cast_natCast, hD.e_eq j]
        field_simp
      have hpos : 0 < ep₀ j := by
        rw [← hej]
        exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) hN
      have hmem := phaseOne_tau_mem_centreIdeal I st io₀ ep₀ h ⟨q, hq, hpt, hio, hep⟩ j hpos
      have hlev : (∀ i : Fin 1, 0 < ep₀ j ∧ ep₀ j ≤ 1) ∧
          (((e j : ℤ) : ℝ) / N) ≤ ∑ _i : Fin 1, ep₀ j := by
        refine ⟨fun _ => ⟨hpos, hle1⟩, ?_⟩
        have hej' : (e j : ℝ) / N = ep₀ j := by simpa using hej
        simpa using hej'.le
      have hone : st.tauElem j ∈ ∏ _i : Fin 1, st.phaseOneCentreIdeal I io₀ ep₀ (ep₀ j) := by
        simpa using hmem
      exact Ideal.mem_iSup_of_mem 1 (Ideal.mem_iSup_of_mem (fun _ => ep₀ j)
        (Ideal.mem_iSup_of_mem hlev hone))
  · have htop : ∀ a, st.phaseOneCentreIdeal I io₀ ep₀ a = ⊤ := by
      intro a
      have hs : st.phaseOneSigmaIdeal I io₀ ep₀ = ⊤ := by
        rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [AffineStage.phaseOneSigmaIdeal, hne]
      simp [AffineStage.phaseOneCentreIdeal, hs, Ideal.minimalPrimes_top]
    have hlev : (∀ i : Fin (e j), 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
        (((e j : ℤ) : ℝ) / N) ≤ ∑ _i : Fin (e j), (1 : ℝ) := by
      refine ⟨fun _ => ⟨one_pos, le_rfl⟩, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Int.cast_natCast]
      exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hD.pos_N)
    have hone : st.tauElem j ∈ ∏ _i : Fin (e j), st.phaseOneCentreIdeal I io₀ ep₀ 1 := by
      simp only [htop, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Ideal.top_pow]
      exact Submodule.mem_top
    exact Ideal.mem_iSup_of_mem (e j) (Ideal.mem_iSup_of_mem (fun _ => (1 : ℝ))
      (Ideal.mem_iSup_of_mem hlev hone))

def phaseOneStageFiltration (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) : st.StageFiltration where
  N := N
  nu := 1
  eps := e
  FF := phaseOneFiltration I st io₀ ep₀ N
  m := (phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose
  gen := (phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose
  lvl := (phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose
  one_le_N := hD.pos_N
  one_le_nu := le_rfl
  FF_of_nonpos := (phaseOne_filtration_generated I st io₀ ep₀ h hD).2.1
  FF_antitone := fun i i' hii' => generatedFiltration_antitone _
    (div_le_div_of_nonneg_right (by exact_mod_cast hii') (Nat.cast_nonneg N))
  FF_mul := fun i i' => by
    refine (generatedFiltration_mul_le _ _ _).trans (le_of_eq ?_)
    unfold phaseOneFiltration
    congr 1
    push_cast
    ring
  FF_homogeneous := (phaseOne_filtration_generated I st io₀ ep₀ h hD).1
  gen_homogeneous t :=
    ((phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose_spec.1 t).1
  one_le_lvl t :=
    ((phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose_spec.1 t).2.1
  lvl_le t :=
    ((phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose_spec.1 t).2.2
  FF_eq_span i := by
    rw [(phaseOne_filtration_generated I st io₀ ep₀ h hD).2.2.choose_spec.choose_spec.choose_spec.2 i]
    congr 1
    ext x
    exact exists_congr fun β => and_congr_right fun _ => eq_comm
  tau_mem := phaseOne_tau_mem_filtration I st io₀ ep₀ h hD

theorem StageInvariant.ideal_eq_of_den (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O]
    (hE : EFTLocal k d O) (i : ℕ) (a : ℝ)
    (ha : (i : ℝ) / I.den (I.inv O) < a) (ha' : a ≤ (i + 1 : ℝ) / I.den (I.inv O))
    (h1 : (i + 1 : ℝ) / I.den (I.inv O) ≤ 1) :
    I.ideal O a = I.ideal O ((i + 1 : ℝ) / I.den (I.inv O)) := by
  exact I.idealLevels_eq_of_den O hE i a ha ha' h1

theorem phaseOne_isLevelSuccessor_next (D : st.StageFiltration) {N : ℕ} {e : Fin r → ℕ}
    (hFF : D.FF = phaseOneFiltration I st io₀ ep₀ N) (hnu : D.nu = 1) (he : D.eps = e)
    (M j : ℕ) (hM : 1 ≤ M) :
    IsLevelSuccessor st (phaseOneFiltration I st io₀ ep₀ N) e (D.next M j hM) := by
  intro l c a
  have hw : D.degreeMap (Fin.snoc l c) = Fin.snoc l (c - ∑ i, (e i : ℤ) * l i) := by
    simp [AffineStage.StageFiltration.degreeMap, hnu, he]
  show a ∈ D.plusIdeal (D.degreeMap (Fin.snoc l c)) ↔ _
  rw [hw]
  simp only [AffineStage.StageFiltration.plusIdeal, Fin.init_snoc, Fin.snoc_last, neg_sub,
    Submodule.mem_inf, Submodule.mem_comap, AffineStage.idealImage, Submodule.mem_map,
    Submodule.restrictScalars_mem, hFF]
  constructor
  · rintro ⟨ha, y, hy, hyx⟩
    refine ⟨st.monomial_mem_algebra ha, ?_⟩
    have : y = ⟨_, st.monomial_mem_algebra ha⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · rintro ⟨h, hmem⟩
    refine ⟨?_, ⟨_, h⟩, hmem, rfl⟩
    have := h l
    simpa [Laurent.monomial, AddMonoidAlgebra.coeff_single] using this

theorem phaseOne_isLevelSuccessorGood_next (D : st.StageFiltration) {e : Fin r → ℕ}
    (hnu : D.nu = 1) (he : D.eps = e) {M j : ℕ} (hM : 1 ≤ M) (hl : D.Link M j hM) :
    IsLevelSuccessorGood st e (D.next M j hM) := by
  exact D.levelSuccessorGood_next hnu he hM hl

theorem phaseOne_filtration_trivial (h : PhaseOneSetting I st io₀) {N : ℕ} {e : Fin r → ℕ}
    (hD : PhaseOneStepData I st io₀ ep₀ N e) (Z : Set (Ideal R)) (hS4 : st.S4 Z)
    (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) :
    ∀ x ∈ Z, ∀ i : ℤ, ∃ s : R, s ∉ x ∧
      algebraMap R st.algebra s ∈ phaseOneFiltration I st io₀ ep₀ N i := by
  classical
  intro x hx i
  have hxp := (hreg x hx).1
  obtain ⟨s, hs, hsx⟩ := SetLike.not_le_iff_exists.1
    (phaseOne_centreIdeal_not_le I st io₀ ep₀ h Z hS4 hZ hreg one_pos le_rfl x hx)
  rw [Ideal.mem_comap] at hs
  refine ⟨s ^ i.toNat, fun hmem => hsx (hxp.mem_of_pow_mem _ hmem), ?_⟩
  unfold phaseOneFiltration generatedFiltration
  have hlev : (∀ _t : Fin i.toNat, 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1) ∧
      ((i : ℝ) / N) ≤ ∑ _t : Fin i.toNat, (1 : ℝ) := by
    refine ⟨fun _ => ⟨one_pos, le_rfl⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hD.pos_N
    rcases le_or_gt i 0 with hi | hi
    · have : (i : ℝ) ≤ 0 := by exact_mod_cast hi
      exact (div_nonpos_of_nonpos_of_nonneg this (by linarith)).trans (Nat.cast_nonneg _)
    · have h1 : ((i.toNat : ℕ) : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hi.le
      rw [h1]
      exact div_le_self (by exact_mod_cast hi.le) hN
  have hone : algebraMap R st.algebra (s ^ i.toNat) ∈
      ∏ _t : Fin i.toNat, st.phaseOneCentreIdeal I io₀ ep₀ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
    exact Ideal.pow_mem_pow hs _
  exact Ideal.mem_iSup_of_mem i.toNat (Ideal.mem_iSup_of_mem (fun _ => (1 : ℝ))
    (Ideal.mem_iSup_of_mem hlev hone))

end LargeCharacteristic

end
