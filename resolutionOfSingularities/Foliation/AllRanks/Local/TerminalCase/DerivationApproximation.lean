import Foliation.AllRanks.Local.TerminalCase.GaloisStableGradedLattice
import Foliation.AllRanks.Local.TerminalCase.EntrywiseNormBounds

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix Local.Statement Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem nu_eq_neg_log_norm_of_ne_zero (hNu : AddValBasicProperties (k := k) (Ω := Ω)) {a : Ω} (ha : a ≠ 0) :
    addVal a = ((-Real.log ‖a‖ : ℝ) : EReal) := (hNu inferInstance).2.2.1 a ha

theorem le_derivationOrderOn_of_norm_le_exp_mul (hNu : AddValBasicProperties (k := k) (Ω := Ω)) {L : IntermediateField k Ω} {θ : L → Ω} {s : ℝ}
    (h : ∀ y : L, ‖θ y‖ ≤ Real.exp (-s) * ‖(y : Ω)‖) : ((s : ℝ) : EReal) ≤ derivationOrderOn L θ := by
  have H := hNu inferInstance
  refine (H.2.2.2.2.2.2.2.2.2.2 L θ _).mpr fun y hy => ?_
  have hy0 : (y : Ω) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  rw [nu_eq_neg_log_norm_of_ne_zero hNu hy0, ← EReal.coe_add]
  refine (H.2.2.2.2.2.2.2.1 (θ y) _).mpr ?_
  have : Real.exp (-(s + -Real.log ‖(y : Ω)‖)) = Real.exp (-s) * ‖(y : Ω)‖ := by
    rw [show -(s + -Real.log ‖(y : Ω)‖) = -s + Real.log ‖(y : Ω)‖ by ring, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr hy0)]
  rw [this]; exact h y

theorem norm_le_exp_mul_of_le_derivationOrderOn (hNu : AddValBasicProperties (k := k) (Ω := Ω)) {L : IntermediateField k Ω} {θ : L → Ω} {s : EReal}
    {s' : ℝ} (hs : ((s' : ℝ) : EReal) ≤ s) (h : s ≤ derivationOrderOn L θ) (h0 : θ 0 = 0) (y : L) :
    ‖θ y‖ ≤ Real.exp (-s') * ‖(y : Ω)‖ := by
  have H := hNu inferInstance
  by_cases hy : y = 0
  · subst hy; rw [h0]; simp
  have hy0 : (y : Ω) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  have h1 := (H.2.2.2.2.2.2.2.2.2.2 L θ _).mp (hs.trans h) y hy
  rw [nu_eq_neg_log_norm_of_ne_zero hNu hy0, ← EReal.coe_add] at h1
  have h2 := (H.2.2.2.2.2.2.2.1 (θ y) _).mp h1
  have : Real.exp (-(s' + -Real.log ‖(y : Ω)‖)) = Real.exp (-s') * ‖(y : Ω)‖ := by
    rw [show -(s' + -Real.log ‖(y : Ω)‖) = -s' + Real.log ‖(y : Ω)‖ by ring, Real.exp_add,
      Real.exp_log (norm_pos_iff.mpr hy0)]
  rwa [this] at h2

theorem derivation_finsetSum_apply' {k' A M : Type*} [CommRing k'] [CommRing A] [AddCommGroup M] [Algebra k' A] [Module A M]
    [Module k' M] {ι : Type*} (s : Finset ι) (D : ι → Derivation k' A M) (y : A) :
    (∑ e ∈ s, D e) y = ∑ e ∈ s, D e y := by
  rw [show ((∑ e ∈ s, D e) y) = (Derivation.coeFnAddMonoidHom (∑ e ∈ s, D e)) y from rfl, map_sum,
    Finset.sum_apply]
  rfl

theorem isBasisDerivation_basisDerivation_of_exists {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    (h : ∃ θ, c.IsBasisDerivation e θ) : c.IsBasisDerivation e (c.basisDerivation e) := by
  classical
  unfold TowerChart.basisDerivation; rw [dif_pos h]; exact h.choose_spec

theorem coord_mem_topField {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hB : TowerFieldsBasicFacts K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    (c : TowerChart F T) (hc : c.IsTowerChart) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField F T.numBlocks := by
  have hL0 : frameFieldAlgClosure F ≤ T.stageField F T.numBlocks := (hB.2.2.2.1 T hT 0 T.numBlocks (Nat.zero_le _)).1
  rcases e with i | j | p
  · exact hL0 (hB.1 _ (hc.isBaseChart.exponent_mem i))
  · apply hL0
    apply Curves.Local.Derivations.le_relAlgClosure (frameField F)
    exact IntermediateField.subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  · exact (hB.2.2.2.2 T hT c hc p).2.2

theorem coord_inl_ne_zero {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) {T : BlockTower Ω} (c : TowerChart F T) (hc : c.IsTowerChart)
    (i : Fin F.valueRank) : c.coord (.inl i) ≠ 0 := hstd.2.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)

theorem exists_derivation_topField_approx {F : MonomialFrame K} (hstd : IsStandardFramedSetup K F) (hD8 : ExistsChartSmallEtaWithRequirements K F) (hL10 : ChartDerivationLatticeBasis K F)
    (hL14 : ChartDerivationsMonomialAndBounded K F) (hL15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hNu : AddValBasicProperties (k := k) (Ω := Ω))
    {T : BlockTower Ω} (hT : T.IsMaximalThick F) (D : Derivation k Ω Ω) (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) {η : ℝ} (hη : 0 < η) :
    ∃ Dfl : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks), ∀ y : T.stageField F T.numBlocks,
      ‖D y - ((Dfl y : T.stageField F T.numBlocks) : Ω)‖ ≤ η * ‖(y : Ω)‖ := by
  classical
  obtain ⟨c, hc, hceta, -⟩ := hD8 T hT.1 hT.2.1 1 one_pos (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (by simp) (by simp) (by simp) (by simp)
  set L := T.stageField F T.numBlocks with hLdef
  have hbas : ∀ e, c.IsBasisDerivation e (c.basisDerivation e) := fun e => isBasisDerivation_basisDerivation_of_exists c e ((hL10 T hT.1 c hc).1 e).exists
  have hext : ∀ e, ∃ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ ∀ a : L, θ a = ((c.basisDerivation e a : L) : Ω) := by
    intro e
    obtain ⟨θ, ⟨h1, h2⟩, -⟩ := (hL15.2.2.1 T hT).1 ((Algebra.linearMap L Ω).compDer (c.basisDerivation e))
    exact ⟨θ, h1, fun a => by rw [h2 a]; simp⟩
  choose θh hθh using hext
  let fam : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Curves.Local.Derivations.boundedDerivations k Ω := fun e => ⟨θh e, (hθh e).1⟩
  have hli : LinearIndependent Ω fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e'
    obtain ⟨s, hs⟩ : ∃ s : L, (s : Ω) = c.coord e' := ⟨⟨_, coord_mem_topField hstd hB hT.1 c hc e'⟩, rfl⟩
    have h1 := congrArg (fun θ : Curves.Local.Derivations.boundedDerivations k Ω => (θ : Derivation k Ω Ω) (s : Ω)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, Derivation.zero_apply] at h1
    rw [derivation_finsetSum_apply'] at h1
    simp only [Derivation.smul_apply, smul_eq_mul, fam] at h1
    have h2 : ∀ e, θh e (s : Ω) = if e = e' then (if e.isLeft then c.coord e else 1) else 0 := by
      intro e; rw [(hθh e).2 s]; exact hbas e e' s hs
    simp only [h2, mul_ite, MulZeroClass.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    split_ifs at h1 with hl
    · rcases e' with i | j | p
      · exact (mul_eq_zero.mp h1).resolve_right (coord_inl_ne_zero hstd c hc i)
      · simp at hl
      · simp at hl
    · simpa using h1
  have hfd := (hL15.2.2.2.1 T hT)
  have : FiniteDimensional Ω (Curves.Local.Derivations.boundedDerivations k Ω) := hfd.1
  have hspan : Submodule.span Ω (Set.range fam) = ⊤ := by
    refine hli.span_eq_top_of_card_eq_finrank' ?_
    rw [hfd.2, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, BlockTower.numElems]
    ring
  have hDmem : (⟨D, hD⟩ : Curves.Local.Derivations.boundedDerivations k Ω) ∈ Submodule.span Ω (Set.range fam) := by rw [hspan]; trivial
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hDmem
  have hDy : ∀ y : L, D y = ∑ e, f e * ((c.basisDerivation e y : L) : Ω) := by
    intro y
    have := congrArg (fun θ : Curves.Local.Derivations.boundedDerivations k Ω => (θ : Derivation k Ω Ω) (y : Ω)) hf
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [derivation_finsetSum_apply'] at this
    simp only [Derivation.smul_apply, smul_eq_mul, fam, (hθh _).2] at this
    exact this.symm

  have hbd : ∀ e (y : L), ‖((c.basisDerivation e y : L) : Ω)‖ ≤ Real.exp 1 * ‖(y : Ω)‖ := by
    intro e y
    have h1 := hL14.2.1 T hT.1 hT.2.1 c hc e
    have h2 : ((-1 : ℝ) : EReal) ≤ -c.totalGap := by
      rw [EReal.coe_neg, EReal.neg_le_neg_iff]; exact hceta.le
    have := norm_le_exp_mul_of_le_derivationOrderOn hNu h2 h1 (by simp) y
    simpa using this
  have hdense := hL15.2.1 T hT
  have happ : ∀ e, ∃ z ∈ (L : Set Ω), dist (f e) z < η / Real.exp 1 :=
    fun e => hdense.exists_dist_lt (f e) (div_pos hη (Real.exp_pos 1))
  choose z hzL hz using happ
  refine ⟨∑ e, (⟨z e, hzL e⟩ : L) • c.basisDerivation e, fun y => ?_⟩
  rw [derivation_finsetSum_apply', hDy y]
  simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul]
  rw [← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e _ => ?_
  rw [← _root_.sub_mul, norm_mul]
  have h1 : ‖f e - z e‖ ≤ η / Real.exp 1 := by rw [← dist_eq_norm]; exact (hz e).le
  calc ‖f e - z e‖ * ‖((c.basisDerivation e y : L) : Ω)‖ ≤ (η / Real.exp 1) * (Real.exp 1 * ‖(y : Ω)‖) :=
        mul_le_mul h1 (hbd e y) (norm_nonneg _) (by positivity)
    _ = η * ‖(y : Ω)‖ := by field_simp

theorem entrywiseDeriv_sub (δ : Derivation k Ω Ω) {m n : Type} (A A' : Matrix m n Ω) :
    entrywiseDeriv δ (A - A') = entrywiseDeriv δ A - entrywiseDeriv δ A' := by
  funext i j; simp [entrywiseDeriv]

theorem EntriesNormLe.entrywiseDeriv {δ : Derivation k Ω Ω} (hδ : ∀ h, ‖δ h‖ ≤ ‖h‖) {m n : Type} {A : Matrix m n Ω} {c : ℝ}
    (hA : EntriesNormLe A c) : EntriesNormLe (Statement.entrywiseDeriv δ A) c := fun i j => (hδ _).trans (hA i j)

theorem entriesNormLe_of_near {m n : Type*} {A A' : Matrix m n Ω} {c η : ℝ} (hA : EntriesNormLe A c) (hAA : EntriesNormLe (A' - A) η)
    (hη : η ≤ c) : EntriesNormLe A' c := by
  have : A' = A + (A' - A) := by abel
  rw [this]; exact hA.add (hAA.mono hη)

theorem isIntegralMatrix_connectionMatrix_of_approx {n : Type} [Fintype n] [DecidableEq n] {δ : Derivation k Ω Ω} (hδ : ∀ h, ‖δ h‖ ≤ ‖h‖)
    (T S U B Bfl XS : Matrix n n Ω) {A Bb η : ℝ} (hA : 1 ≤ A) (hBb : 1 ≤ Bb) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hT : EntriesNormLe T A) (hTi : EntriesNormLe T⁻¹ A) (hB : EntriesNormLe B Bb) (hG : IsIntegralMatrix ((entrywiseDeriv δ T + T * B) * T⁻¹))
    (hST : EntriesNormLe (S - T) η) (hU : EntriesNormLe U A) (hUT : EntriesNormLe (U - T⁻¹) (A * η * A)) (hBfl : EntriesNormLe (Bfl - B) η)
    (hXS : EntriesNormLe (XS - entrywiseDeriv δ S) (η * A)) (hsmall : η * (A * A * A * Bb) < 1) :
    IsIntegralMatrix ((XS + S * Bfl) * U) := by
  have hA0 : 0 ≤ A := by linarith
  have hS : EntriesNormLe S A := entriesNormLe_of_near hT hST (by linarith)
  have hBf : EntriesNormLe Bfl Bb := entriesNormLe_of_near hB hBfl (by linarith)
  set Y := entrywiseDeriv δ T + T * B with hY
  set X := XS + S * Bfl with hX
  have hXY : EntriesNormLe (X - Y) (η * A * Bb) := by
    have e : X - Y = (XS - entrywiseDeriv δ S) + entrywiseDeriv δ (S - T) + (S - T) * Bfl + T * (Bfl - B) := by
      rw [hX, hY, entrywiseDeriv_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    have hηA : 0 ≤ η * A := mul_nonneg hη hA0
    have i1 : η * A ≤ η * A * Bb := le_mul_of_one_le_right hηA hBb
    have i0 : η ≤ η * A := le_mul_of_one_le_right hη hA
    have c1 : EntriesNormLe (XS - entrywiseDeriv δ S) (η * A * Bb) := hXS.mono i1
    have c2 : EntriesNormLe (entrywiseDeriv δ (S - T)) (η * A * Bb) := (hST.entrywiseDeriv hδ).mono (i0.trans i1)
    have c3 : EntriesNormLe ((S - T) * Bfl) (η * A * Bb) := (hST.mul hBf hη (by linarith)).mono
      (mul_le_mul_of_nonneg_right i0 (by linarith))
    have c4 : EntriesNormLe (T * (Bfl - B)) (η * A * Bb) := (hT.mul hBfl hA0 hη).mono (by rw [mul_comm A η]; exact i1)
    exact ((c1.add c2).add c3).add c4
  have hYb : EntriesNormLe Y (A * Bb) := by
    have c1 : EntriesNormLe (entrywiseDeriv δ T) (A * Bb) := (hT.entrywiseDeriv hδ).mono (le_mul_of_one_le_right hA0 hBb)
    have c2 : EntriesNormLe (T * B) (A * Bb) := hT.mul hB hA0 (by linarith)
    exact c1.add c2
  have e2 : X * U = Y * T⁻¹ + ((X - Y) * U + Y * (U - T⁻¹)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e2]
  have hd : EntriesNormLe ((X - Y) * U + Y * (U - T⁻¹)) (η * (A * A * A * Bb)) := by
    have hB0 : 0 ≤ Bb := by linarith
    have c1 : EntriesNormLe ((X - Y) * U) (η * (A * A * A * Bb)) := by
      refine (hXY.mul hU (by positivity) hA0).mono ?_
      have h1 : A * A * Bb ≤ A * A * A * Bb := by
        have : A * A * Bb * 1 ≤ A * A * Bb * A := mul_le_mul_of_nonneg_left hA (by positivity)
        nlinarith
      calc η * A * Bb * A = η * (A * A * Bb) := by ring
        _ ≤ η * (A * A * A * Bb) := mul_le_mul_of_nonneg_left h1 hη
    have c2 : EntriesNormLe (Y * (U - T⁻¹)) (η * (A * A * A * Bb)) :=
      (hYb.mul hUT (by positivity) (by positivity)).mono (le_of_eq (by ring))
    exact c1.add c2
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hG i j) ((hd i j).trans hsmall.le))

theorem entriesNormLe_curvature_defect_of_approx {n : Type} [Fintype n] [DecidableEq n] {ρ : ℕ} (δ : Fin ρ → Derivation k Ω Ω)
    (hδ : ∀ j h, ‖δ j h‖ ≤ ‖h‖) (B Bfl : Fin ρ → Matrix n n Ω) (c cfl : Fin ρ → Fin ρ → Fin ρ → Ω)
    (i j : Fin ρ) (Xi Xj : Matrix n n Ω) {η Bb : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hBb : 1 ≤ Bb)
    (hexact : entrywiseDeriv (δ i) (B j) - entrywiseDeriv (δ j) (B i) + B j * B i - B i * B j = ∑ l, c i j l • B l)
    (hB : ∀ l, EntriesNormLe (B l) Bb) (hBfl : ∀ l, EntriesNormLe (Bfl l - B l) η) (hc : ∀ l, ‖c i j l‖ ≤ 1)
    (hcfl : ∀ l, ‖cfl i j l - c i j l‖ ≤ η)
    (hXi : EntriesNormLe (Xi - entrywiseDeriv (δ i) (Bfl j)) (η * Bb)) (hXj : EntriesNormLe (Xj - entrywiseDeriv (δ j) (Bfl i)) (η * Bb)) :
    EntriesNormLe (Xi - Xj + Bfl j * Bfl i - Bfl i * Bfl j - ∑ l, cfl i j l • Bfl l) (η * Bb) := by
  have hB0 : 0 ≤ Bb := by linarith
  have i0 : η ≤ η * Bb := le_mul_of_one_le_right hη hBb
  have hBf : ∀ l, EntriesNormLe (Bfl l) Bb := fun l => entriesNormLe_of_near (hB l) (hBfl l) (by linarith)
  have hZ : entrywiseDeriv (δ i) (B j) - entrywiseDeriv (δ j) (B i) + B j * B i - B i * B j - ∑ l, c i j l • B l = 0 :=
    sub_eq_zero.mpr hexact
  have e : Xi - Xj + Bfl j * Bfl i - Bfl i * Bfl j - ∑ l, cfl i j l • Bfl l =
      ((Xi - entrywiseDeriv (δ i) (Bfl j)) + entrywiseDeriv (δ i) (Bfl j - B j))
      - ((Xj - entrywiseDeriv (δ j) (Bfl i)) + entrywiseDeriv (δ j) (Bfl i - B i))
      + ((Bfl j - B j) * Bfl i + B j * (Bfl i - B i))
      - ((Bfl i - B i) * Bfl j + B i * (Bfl j - B j))
      - ∑ l, ((cfl i j l - c i j l) • Bfl l + c i j l • (Bfl l - B l)) := by
    rw [← sub_zero (Xi - Xj + Bfl j * Bfl i - Bfl i * Bfl j - ∑ l, cfl i j l • Bfl l), ← hZ]
    simp only [entrywiseDeriv_sub, Matrix.sub_mul, Matrix.mul_sub, sub_smul, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  rw [e]
  have p1 : EntriesNormLe ((Xi - entrywiseDeriv (δ i) (Bfl j)) + entrywiseDeriv (δ i) (Bfl j - B j)) (η * Bb) :=
    hXi.add (((hBfl j).entrywiseDeriv (hδ i)).mono i0)
  have p2 : EntriesNormLe ((Xj - entrywiseDeriv (δ j) (Bfl i)) + entrywiseDeriv (δ j) (Bfl i - B i)) (η * Bb) :=
    hXj.add (((hBfl i).entrywiseDeriv (hδ j)).mono i0)
  have p3 : EntriesNormLe ((Bfl j - B j) * Bfl i + B j * (Bfl i - B i)) (η * Bb) :=
    ((hBfl j).mul (hBf i) hη hB0).add (((hB j).mul (hBfl i) hB0 hη).mono (le_of_eq (by ring)))
  have p4 : EntriesNormLe ((Bfl i - B i) * Bfl j + B i * (Bfl j - B j)) (η * Bb) :=
    ((hBfl i).mul (hBf j) hη hB0).add (((hB i).mul (hBfl j) hB0 hη).mono (le_of_eq (by ring)))
  have p5 : EntriesNormLe (∑ l, ((cfl i j l - c i j l) • Bfl l + c i j l • (Bfl l - B l))) (η * Bb) := by
    refine EntriesNormLe.sum _ (by positivity) fun l _ => ?_
    refine (((hBf l).smul _).mono ?_).add (((hBfl l).smul _).mono ?_)
    · exact mul_le_mul_of_nonneg_right (hcfl l) hB0
    · calc ‖c i j l‖ * η ≤ 1 * η := mul_le_mul_of_nonneg_right (hc l) hη
        _ ≤ η * Bb := by rw [_root_.one_mul]; exact i0
  exact (((p1.sub p2).add p3).sub p4).sub p5

theorem norm_bracket_defect_le_of_approx {L : IntermediateField k Ω} {ρ : ℕ} (δ : Fin ρ → Derivation k Ω Ω)
    (hδ : ∀ j h, ‖δ j h‖ ≤ ‖h‖) (Dfl : Fin ρ → Derivation k L L) (c cfl : Fin ρ → Fin ρ → Fin ρ → Ω)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hexact : ∀ i j (x : Ω), δ i (δ j x) - δ j (δ i x) = ∑ l, c i j l * δ l x)
    (happ : ∀ j (y : L), ‖δ j y - ((Dfl j y : L) : Ω)‖ ≤ η * ‖(y : Ω)‖)
    (hc : ∀ i j l, ‖c i j l‖ ≤ 1) (hcfl : ∀ i j l, ‖cfl i j l - c i j l‖ ≤ η) (i j : Fin ρ) (y : L) :
    ‖((Dfl i (Dfl j y) : L) : Ω) - ((Dfl j (Dfl i y) : L) : Ω) - ∑ l, cfl i j l * ((Dfl l y : L) : Ω)‖
      ≤ η * ‖(y : Ω)‖ := by
  have hy0 : 0 ≤ η * ‖(y : Ω)‖ := mul_nonneg hη (norm_nonneg _)
  have hz : ∀ j, ‖((Dfl j y : L) : Ω)‖ ≤ ‖(y : Ω)‖ := by
    intro j
    have e : ((Dfl j y : L) : Ω) = δ j y - (δ j y - ((Dfl j y : L) : Ω)) := by ring
    rw [e]
    refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le (hδ j _) ((happ j y).trans ?_))
    calc η * ‖(y : Ω)‖ ≤ 1 * ‖(y : Ω)‖ := mul_le_mul_of_nonneg_right hη1 (norm_nonneg _)
      _ = ‖(y : Ω)‖ := _root_.one_mul _
  have hdd : ∀ i j, ‖((Dfl i (Dfl j y) : L) : Ω) - δ i (δ j y)‖ ≤ η * ‖(y : Ω)‖ := by
    intro i j
    have e : ((Dfl i (Dfl j y) : L) : Ω) - δ i (δ j y) =
        -(δ i ((Dfl j y : L) : Ω) - ((Dfl i (Dfl j y) : L) : Ω)) + δ i (((Dfl j y : L) : Ω) - δ j y) := by
      rw [_root_.map_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg]
      exact (happ i _).trans (mul_le_mul_of_nonneg_left (hz j) hη)
    · refine (hδ i _).trans ?_
      rw [← norm_neg, neg_sub]; exact happ j y
  have hcc : ∀ l, ‖cfl i j l * ((Dfl l y : L) : Ω) - c i j l * δ l y‖ ≤ η * ‖(y : Ω)‖ := by
    intro l
    have e : cfl i j l * ((Dfl l y : L) : Ω) - c i j l * δ l y =
        (cfl i j l - c i j l) * ((Dfl l y : L) : Ω) - c i j l * (δ l y - ((Dfl l y : L) : Ω)) := by ring
    rw [e]
    refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (hcfl i j l) (hz l) (norm_nonneg _) hη
    · rw [norm_mul]
      calc ‖c i j l‖ * ‖δ l y - ((Dfl l y : L) : Ω)‖ ≤ 1 * (η * ‖(y : Ω)‖) :=
            mul_le_mul (hc i j l) (happ l y) (norm_nonneg _) zero_le_one
        _ = η * ‖(y : Ω)‖ := _root_.one_mul _
  have e : ((Dfl i (Dfl j y) : L) : Ω) - ((Dfl j (Dfl i y) : L) : Ω) - ∑ l, cfl i j l * ((Dfl l y : L) : Ω) =
      (((Dfl i (Dfl j y) : L) : Ω) - δ i (δ j y)) - (((Dfl j (Dfl i y) : L) : Ω) - δ j (δ i y))
      - ∑ l, (cfl i j l * ((Dfl l y : L) : Ω) - c i j l * δ l y) := by
    rw [Finset.sum_sub_distrib, ← hexact i j y]; ring
  rw [e]
  refine (norm_sub_le_max_of_ultrametric _ _).trans (max_le ((norm_sub_le_max_of_ultrametric _ _).trans (max_le (hdd i j) (hdd j i))) ?_)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hy0 fun l _ => hcc l

end Foliation.AllRanks.Local.TerminalCase
