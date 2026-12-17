import LargeCharacteristic.Mixed.LogStage.Stage
import LargeCharacteristic.Mixed.LogStage.PointTransfer
import LargeCharacteristic.Mixed.ExcellentFiniteType
import LargeCharacteristic.Excellent.LocalOnSpec
import LargeCharacteristic.Stage.PhaseOneA
import LargeCharacteristic.Stage.GradedSubalgebraIdeals

noncomputable section

universe u

open scoped Classical

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace LargeCharacteristic.Mixed

theorem logPhaseOneFinite_logLocal_reindex {p₀ d : ℕ} {O : Type u} [CommRing O] [IsLocalRing O]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι → O) (σ : ι' ≃ ι) (h : LogLocal p₀ d O e) :
    LogLocal p₀ d O (e ∘ σ) where
  isDomain := h.isDomain
  excellent := h.excellent
  dim_le := h.dim_le
  nonempty := ⟨σ.symm (Classical.choice h.nonempty)⟩
  infinite_residueField := h.infinite_residueField
  prime_residueChar := h.prime_residueChar
  le_residueChar := h.le_residueChar
  residueChar_mem := fun j => h.residueChar_mem (σ j)
  mem_maximalIdeal := fun j => h.mem_maximalIdeal (σ j)
  dim_quotient := by
    rw [σ.surjective.range_comp e, Fintype.card_congr σ]
    exact h.dim_quotient

theorem logPhaseOneFinite_logLocal_equiv {p₀ d : ℕ} {O : Type u} [CommRing O] [IsLocalRing O]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι → O) (e' : ι' → O) (σ : ι' ≃ ι)
    (he : ∀ i, e' i = e (σ i)) (hL : LogLocal p₀ d O e) : LogLocal p₀ d O e' := by
  have : e' = e ∘ σ := funext he
  subst this
  exact logPhaseOneFinite_logLocal_reindex e σ hL

variable {p₀ d : ℕ} (LI : LogStageInvariant.{u} p₀ d) {X : Scheme.{u}}

theorem logPhaseOneFinite_io_equiv {O : Type u} [CommRing O] [IsLocalRing O]
    {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι → O) (e' : ι' → O) (σ : ι' ≃ ι)
    (he : ∀ i, e' i = e (σ i)) (hL : LogLocal p₀ d O e) :
    LI.mu O e' = LI.mu O e ∧ LI.val O e' = LI.val O e := by
  have : e' = e ∘ σ := funext he
  subst this
  obtain ⟨hmu, hval, -⟩ := LI.reindex O e σ hL
  exact ⟨hmu, hval⟩

theorem logPhaseOneFinite_affine (hX : ExcellentHypotheses d X) (st : Stage X)
    (vert : Finset (Fin st.r)) (U : X.affineOpens) (hS1 : (st.affine U).S1)
    (h12 : logV12 p₀ d (st.affine U) vert)
    (hP0 : ∀ (q : Ideal (st.affine U).algebra) [q.IsPrime], (st.affine U).IsPoint q →
      (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0)
    (aa : Ideal (st.affine U).algebra) (haa : IsHomogeneousIdealOf aa) :
    {v | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
      (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) ∧ aa ≤ q ∧
        logPointIo LI st vert U q hq = v}.Finite := by
  have hS := (st.affine U).algebra_isGraded
  have hR : IsExcellentRing Γ(X, U) := Excellent.isExcellentRing_affineOpen hX.2.2.1 U
  have _ : Algebra.FiniteType Γ(X, U) (st.affine U).algebra :=
    (Subalgebra.fg_iff_finiteType _).1 hS1
  have hB : IsExcellentRing (st.affine U).algebra := excellentFiniteType_isExcellentRing hR
  have _ : IsNoetherianRing (st.affine U).algebra := hB.1
  induction aa using WellFoundedGT.induction with
  | _ aa IH =>
  have key : ∀ n ∈ aa.minimalPrimes,
      {v | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
        (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) ∧ n ≤ q ∧
          logPointIo LI st vert U q hq = v}.Finite := by
    intro n hn
    have hnp : n.IsPrime := hn.1.1
    have hnh : IsHomogeneousIdealOf n := gradedSub_minimalPrime_isHomogeneous hS aa haa n hn
    by_cases hgood : IsGoodPrime (st.affine U).lam n
    · by_cases hact : ∃ j ∈ vert, (st.affine U).tauElem j ∈ n
      · have hnpt : (st.affine U).IsPoint n := ⟨hnp, hnh, hgood⟩
        have hLL := (h12 n hnpt hact).1
        have hor : LI.mu (Localization.AtPrime n) (logVerticalFamily (st.affine U) vert n) = 1 ∨
            LI.weights (Localization.AtPrime n) (logVerticalFamily (st.affine U) vert n) ≠ 0 := by
          rcases (LI.one_le_mu _ _ hLL).eq_or_lt with h | h
          · exact Or.inl h.symm
          · exact Or.inr (hP0 n hnpt hact h)
        obtain ⟨g, hgn, hg⟩ := LI.gen (st.affine U).algebra hB
          (fun j : {j : Fin st.r // j ∈ vert ∧ (st.affine U).tauElem j ∈ n} =>
            (st.affine U).tauElem j.1) n (fun j => j.2.2) hLL hor
        obtain ⟨g', hg'⟩ : ∃ g' : (st.affine U).algebra, g' = g *
            ∏ j ∈ vert.filter (fun j => (st.affine U).tauElem j ∉ n), (st.affine U).tauElem j :=
          ⟨_, rfl⟩
        have hg'n : g' ∉ n := by
          have : g' ∈ n.primeCompl := hg' ▸ n.primeCompl.mul_mem hgn
            (n.primeCompl.prod_mem fun j hj => (Finset.mem_filter.1 hj).2)
          exact this
        obtain ⟨l, hl⟩ := phaseOneA_exists_comp_notMem hS n g' hg'n
        set gl := phaseOneA_comp hS g' l with hgl
        have hbb : IsHomogeneousIdealOf (n ⊔ Ideal.span {gl}) := by
          refine phaseOneA_isHomogeneous_sup hS hnh (phaseOneA_isHomogeneous_span hS _ ?_)
          rintro _ rfl
          exact ⟨l, phaseOneA_component_isHomogeneousOfDegree _ _⟩
        have hlt : aa < n ⊔ Ideal.span {gl} := by
          refine lt_of_le_of_ne (hn.1.2.trans le_sup_left) fun h => hl ?_
          have : gl ∈ n ⊔ Ideal.span {gl} := Ideal.mem_sup_right (Ideal.subset_span rfl)
          rw [← h] at this
          exact hn.1.2 this
        refine ((IH _ hlt hbb).union (Set.finite_singleton (logPointIo LI st vert U n hnp))).subset ?_
        rintro v ⟨q, hq, hqpt, hqact, hnq, rfl⟩
        by_cases hglq : gl ∈ q
        · left
          exact ⟨q, hq, hqpt, hqact, sup_le hnq ((Ideal.span_singleton_le_iff_mem _).2 hglq), rfl⟩
        · right
          have hg'q : g' ∉ q := fun h => hglq (phaseOneA_comp_mem hS hqpt.2.1 h l)
          have hgq : g ∉ q := fun h => hg'q (by rw [hg']; exact Ideal.mul_mem_right _ _ h)
          have hτ : ∀ j ∈ vert, (st.affine U).tauElem j ∈ q → (st.affine U).tauElem j ∈ n := by
            intro j hj hjq
            by_contra hjn
            have hmem : j ∈ vert.filter (fun j => (st.affine U).tauElem j ∉ n) :=
              Finset.mem_filter.2 ⟨hj, hjn⟩
            have hd : (st.affine U).tauElem j ∣
                ∏ i ∈ vert.filter (fun j => (st.affine U).tauElem j ∉ n), (st.affine U).tauElem i :=
              Finset.dvd_prod_of_mem _ hmem
            obtain ⟨c, hc⟩ := hd
            apply hg'q
            rw [hg', hc]
            exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hjq)
          have hiff : ∀ j, (j ∈ vert ∧ (st.affine U).tauElem j ∈ q) ↔
              (j ∈ vert ∧ (st.affine U).tauElem j ∈ n) :=
            fun j => ⟨fun h => ⟨h.1, hτ j h.1 h.2⟩, fun h => ⟨h.1, hnq h.2⟩⟩
          have hLLq := (h12 q hqpt hqact).1
          have hLLqE : LogLocal p₀ d (Localization.AtPrime q)
              (fun j : {j : Fin st.r // j ∈ vert ∧ (st.affine U).tauElem j ∈ n} =>
                algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j.1)) :=
            logPhaseOneFinite_logLocal_equiv _ _ (Equiv.subtypeEquivRight fun j => (hiff j).symm)
              (fun _ => rfl) hLLq
          have heq := hg q hnq hgq hLLqE
          obtain ⟨hmu, hval⟩ := logPhaseOneFinite_io_equiv LI _
            (fun j : {j : Fin st.r // j ∈ vert ∧ (st.affine U).tauElem j ∈ n} =>
                algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j.1))
            (Equiv.subtypeEquivRight fun j => (hiff j).symm) (fun _ => rfl) hLLq
          rw [Set.mem_singleton_iff]
          show logIoValue (LI.mu _ (logVerticalFamily (st.affine U) vert q))
              (LI.val _ (logVerticalFamily (st.affine U) vert q)) =
            logIoValue (LI.mu _ (logVerticalFamily (st.affine U) vert n))
              (LI.val _ (logVerticalFamily (st.affine U) vert n))
          rw [← hmu, ← hval]
          exact heq
      · push Not at hact
        refine (Set.Finite.biUnion vert.finite_toSet fun j hj =>
          IH (n ⊔ Ideal.span {(st.affine U).tauElem j}) ?_ ?_).subset ?_
        · refine lt_of_le_of_ne (hn.1.2.trans le_sup_left) fun h => hact j (Finset.mem_coe.1 hj) ?_
          have : (st.affine U).tauElem j ∈ n ⊔ Ideal.span {(st.affine U).tauElem j} :=
            Ideal.mem_sup_right (Ideal.subset_span rfl)
          rw [← h] at this
          exact hn.1.2 this
        · refine phaseOneA_isHomogeneous_sup hS hnh (phaseOneA_isHomogeneous_span hS _ ?_)
          rintro _ rfl
          exact ⟨_, Laurent.monomial_isHomogeneousOfDegree _ _⟩
        · rintro v ⟨q, hq, hqpt, ⟨j, hj, hjq⟩, hnq, rfl⟩
          exact Set.mem_biUnion (Finset.mem_coe.2 hj) ⟨q, hq, hqpt, ⟨j, hj, hjq⟩,
            sup_le hnq ((Ideal.span_singleton_le_iff_mem _).2 hjq), rfl⟩
    · have : {v | ∃ (q : Ideal (st.affine U).algebra) (hq : q.IsPrime), (st.affine U).IsPoint q ∧
          (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) ∧ n ≤ q ∧
            logPointIo LI st vert U q hq = v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨q, hq, hqpt, -, hnq, -⟩
        exact hgood (degreeSet_antitone hnq hqpt.2.2)
      rw [this]
      exact Set.finite_empty
  refine (Set.Finite.biUnion (Ideal.finite_minimalPrimes_of_isNoetherianRing _ aa) key).subset ?_
  rintro v ⟨q, hq, hqpt, hqact, haq, rfl⟩
  obtain ⟨n, hn, hnq⟩ := Ideal.exists_minimalPrimes_le haq
  exact Set.mem_biUnion hn ⟨q, hq, hqpt, hqact, hnq, rfl⟩

theorem logPhaseOneFinite_cover (X : Scheme.{u}) [CompactSpace X] :
    ∃ s : Finset X.affineOpens, ∀ x : X, ∃ U ∈ s, x ∈ (U : X.Opens) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X))
    (fun U => (U : X.Opens).isOpen) (fun x _ => by
      obtain ⟨W, hW, hxW, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hxW⟩)
  refine ⟨s, fun x => ?_⟩
  obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  exact ⟨U, hU, hx⟩

theorem logPhaseOneFinite_bot {R : Type*} [CommRing R] {r : ℕ}
    {S : Subalgebra R (Laurent R r)} : IsHomogeneousIdealOf (⊥ : Ideal S) := by
  intro x hx l h
  rw [Ideal.mem_bot] at hx ⊢
  subst hx
  apply Subtype.ext
  simp [Laurent.component, Laurent.monomial]

theorem logPhaseOneFinite_transfer (st : Stage X) (vert : Finset (Fin st.r))
    (h12 : ∀ U : X.affineOpens, logV12 p₀ d (st.affine U) vert) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) (q : Ideal (st.affine U).algebra) (hq : q.IsPrime)
    (hpt : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal)
    (hact : ∃ j ∈ vert, (st.affine U).tauElem j ∈ q) :
    ∃ (q' : Ideal (st.affine V).algebra) (hq' : q'.IsPrime), (st.affine V).IsPoint q' ∧
      (∃ j ∈ vert, (st.affine V).tauElem j ∈ q') ∧
        logPointIo LI st vert V q' hq' = logPointIo LI st vert U q hq := by
  obtain ⟨q', hq'pt, -, -, φ, hφ⟩ := pointTransfer_exists_point_of_mem_inter st U V x hxU hxV q hpt hqx
  have _ := hq'pt.1
  have hmem : ∀ j, (st.affine U).tauElem j ∈ q ↔ (st.affine V).tauElem j ∈ q' := by
    intro j
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q,
      ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q') q', ← hφ j,
      IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    exact not_congr (isUnit_map_iff φ _).symm
  have hact' : ∃ j ∈ vert, (st.affine V).tauElem j ∈ q' := by
    obtain ⟨j, hj, hjq⟩ := hact
    exact ⟨j, hj, (hmem j).1 hjq⟩
  refine ⟨q', hq'pt.1, hq'pt, hact', ?_⟩
  have hLL := ((h12 U) q hpt hact).1
  have hLL' := ((h12 V) q' hq'pt hact').1
  obtain ⟨hmu1, hval1, -⟩ := LI.map_ringEquiv _ _ (logVerticalFamily (st.affine U) vert q) φ hLL
  obtain ⟨hmu2, hval2⟩ := logPhaseOneFinite_io_equiv LI (logVerticalFamily (st.affine V) vert q')
    (fun j => φ (logVerticalFamily (st.affine U) vert q j))
    (Equiv.subtypeEquivRight fun j => and_congr_right fun _ => hmem j) (fun i => hφ i.1) hLL'
  show logIoValue (LI.mu _ (logVerticalFamily (st.affine V) vert q'))
      (LI.val _ (logVerticalFamily (st.affine V) vert q')) =
    logIoValue (LI.mu _ (logVerticalFamily (st.affine U) vert q))
      (LI.val _ (logVerticalFamily (st.affine U) vert q))
  rw [← hmu2, ← hval2, hmu1, hval1]

theorem logPhaseOneFinite_io (hX : ExcellentHypotheses d X) (st : Stage X)
    (vert : Finset (Fin st.r)) (U₀ : Set X) (Kb : X.IdealSheafData)
    (hst : IsLogPhaseOne p₀ d st vert U₀ Kb)
    (hP0 : ∀ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) [q.IsPrime],
      (st.affine U).IsPoint q → (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0) :
    (logIoSet LI st vert).Finite := by
  have _ : CompactSpace X := hX.1
  obtain ⟨s, hs⟩ := logPhaseOneFinite_cover X
  refine (s.finite_toSet.biUnion fun V _ => logPhaseOneFinite_affine LI hX st vert V (hst V).1
    (hst V).2.2.2.2.2.1 (hP0 V) ⊥ logPhaseOneFinite_bot).subset ?_
  rintro v ⟨U, q, hq, hpt, hact, rfl⟩
  obtain ⟨x, hx⟩ := st.exists_mem_of_isPoint U q hpt
  obtain ⟨V, hV, hxV⟩ := hs x
  obtain ⟨q', hq', hpt', hact', hio⟩ := logPhaseOneFinite_transfer LI st vert
    (fun U => (hst U).2.2.2.2.2.1) U V x x.2 hxV q hq hpt hx hact
  exact Set.mem_biUnion hV ⟨q', hq', hpt', hact', bot_le, hio⟩

theorem logPhaseOneFinite_ceil (D : ℕ) (hD : 0 < D) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ ((⌈a * D⌉ : ℤ) : ℝ) = k := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have h1 : 0 < ⌈a * D⌉ := Int.ceil_pos.2 (mul_pos ha hDpos)
  have h2 : ⌈a * D⌉ ≤ D := Int.ceil_le.2 (by push_cast; nlinarith)
  refine ⟨⌈a * D⌉.toNat, by omega, by omega, ?_⟩
  exact_mod_cast (Int.toNat_of_nonneg h1.le).symm

theorem logPhaseOneFinite_monomialIdeal_ceil {O : Type u} [CommRing O] {a : ℕ} {ι : Type}
    [Fintype ι] (Y : Fin a → O) (w : Fin a → ℚ) (e : ι → O) (ε : ι → ℚ) (D : ℕ) (hD : 0 < D)
    (hw : ∀ j, ∃ z : ℤ, (D : ℚ) * w j = z) (hε : ∀ j, ∃ z : ℤ, (D : ℚ) * ε j = z) (r : ℝ) :
    logMonomialIdeal Y w e ε r = logMonomialIdeal Y w e ε ((⌈r * D⌉ : ℤ) / D : ℝ) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  choose zw hzw using hw
  choose ze hze using hε
  have hwR : ∀ j, (w j : ℝ) * D = zw j := fun j => by
    have := congrArg (fun t : ℚ => (t : ℝ)) (hzw j)
    push_cast at this
    linarith
  have heR : ∀ j, (ε j : ℝ) * D = ze j := fun j => by
    have := congrArg (fun t : ℚ => (t : ℝ)) (hze j)
    push_cast at this
    linarith
  have key : ∀ (W : ℝ) (N : ℤ), W * D = N → (r ≤ W ↔ ((⌈r * D⌉ : ℤ) / D : ℝ) ≤ W) := by
    intro W N hWN
    rw [div_le_iff₀ hDpos, hWN]
    constructor
    · intro h
      have : r * D ≤ N := by rw [← hWN]; exact mul_le_mul_of_nonneg_right h hDpos.le
      exact_mod_cast Int.ceil_le.2 this
    · intro h
      have h' : ⌈r * D⌉ ≤ N := by exact_mod_cast h
      have h'' := Int.ceil_le.1 h'
      rw [← hWN] at h''
      exact le_of_mul_le_mul_right h'' hDpos
  unfold logMonomialIdeal
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun b => exists_congr fun c => and_congr_left fun _ => ?_
  apply key _ (∑ j, (b j : ℤ) * zw j + ∑ j, (c j : ℤ) * ze j)
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hwR]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, heR]

theorem logPhaseOneFinite_sSup {O : Type u} [CommRing O] (I : ℝ → Ideal O) (t : O) (D : ℕ)
    (hD : 0 < D) (hI : ∀ r : ℝ, 0 < r → r ≤ 1 → I r = I ((⌈r * D⌉ : ℤ) / D : ℝ)) :
    ∃ k : ℕ, k ≤ D ∧ sSup {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ I a} = (k : ℝ) / D := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set S := {a : ℝ | 0 < a ∧ a ≤ 1 ∧ t ∈ I a} with hS
  set K := (Finset.range (D + 1)).filter (fun k : ℕ => 0 < k ∧ t ∈ I ((k : ℝ) / D)) with hK
  have hmemK : ∀ a ∈ S, ∃ k ∈ K, a ≤ (k : ℝ) / D := by
    rintro a ⟨ha, ha1, hat⟩
    obtain ⟨k, hk0, hkD, hk⟩ := logPhaseOneFinite_ceil D hD a ha ha1
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk0, ?_⟩, ?_⟩
    · rw [← hk, ← hI a ha ha1]
      exact hat
    · rw [← hk, le_div_iff₀ hDpos]
      exact Int.le_ceil _
  by_cases hKn : K.Nonempty
  · have hk₀ := Finset.mem_filter.1 (K.max'_mem hKn)
    have hk₀D : K.max' hKn ≤ D := by
      have := Finset.mem_range.1 hk₀.1
      omega
    refine ⟨K.max' hKn, hk₀D, ?_⟩
    apply IsGreatest.csSup_eq
    refine ⟨⟨div_pos (by exact_mod_cast hk₀.2.1) hDpos,
      (div_le_one hDpos).2 (by exact_mod_cast hk₀D), hk₀.2.2⟩, ?_⟩
    intro a ha
    obtain ⟨k, hk, hak⟩ := hmemK a ha
    refine hak.trans ?_
    gcongr
    exact_mod_cast K.le_max' k hk
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hSe : S = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      obtain ⟨k, hk, -⟩ := hmemK a ha
      exact hKn ⟨k, hk⟩
    rw [hSe, Real.sSup_empty]
    simp

theorem logPhaseOneFinite_ep (st : Stage X) (vert : Finset (Fin st.r)) (U₀ : Set X)
    (Kb : X.IdealSheafData) (hst : IsLogPhaseOne p₀ d st vert U₀ Kb)
    (hP0 : ∀ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) [q.IsPrime],
      (st.affine U).IsPoint q → (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0)
    (v : Lex (ℕᵒᵈ × LogValue)) (hv : 1 < logIoMu v) : (logEpSet LI st vert v).Finite := by
  have hD : 0 < LI.den (ofLex v).2 := LI.den_pos _
  have hDpos : (0 : ℝ) < LI.den (ofLex v).2 := by exact_mod_cast hD
  have hB : 0 < max (LI.bound (ofLex v).2) 1 := lt_max_of_lt_right one_pos
  refine (Set.Finite.pi (t := fun _ : Fin st.r => (fun m : ℕ => (m : ℝ) / LI.den (ofLex v).2) ''
    Set.Iic (LI.den (ofLex v).2 * max (LI.bound (ofLex v).2) 1))
    fun _ => (Set.finite_Iic _).image _).subset ?_
  rintro e ⟨U, q, hq, hpt, hact, hio, rfl⟩ j -
  have hLL := ((hst U).2.2.2.2.2.1 q hpt hact).1
  have hmuq : LI.mu _ (logVerticalFamily (st.affine U) vert q) = logIoMu v := by rw [← hio]; rfl
  have hvalq : LI.val _ (logVerticalFamily (st.affine U) vert q) = (ofLex v).2 := by rw [← hio]; rfl
  have hmu1 : 1 < LI.mu _ (logVerticalFamily (st.affine U) vert q) := hmuq ▸ hv
  have hw0 := hP0 U q hpt hact hmu1
  obtain ⟨hdenw, hdenlift⟩ := LI.den_spec _ _ hLL hmu1 hw0
  rw [hvalq] at hdenw hdenlift
  unfold logPointEp
  split_ifs with h1 h2
  · obtain ⟨z, hz⟩ := hdenw ⟨j, h1⟩
    obtain ⟨hnn, hle⟩ := LI.weights_nonneg_le _ _ hLL ⟨j, h1⟩
    rw [hvalq] at hle
    set wj := LI.weights _ (logVerticalFamily (st.affine U) vert q) ⟨j, h1⟩
    have hzR : (z : ℝ) = (LI.den (ofLex v).2 : ℝ) * (wj : ℝ) := by
      have := congrArg (fun t : ℚ => (t : ℝ)) hz
      push_cast at this
      linarith
    have hz0 : (0 : ℝ) ≤ z := by rw [hzR]; exact mul_nonneg hDpos.le (by exact_mod_cast hnn)
    have hz0' : 0 ≤ z := by exact_mod_cast hz0
    have hzB : (z : ℝ) ≤ (LI.den (ofLex v).2 : ℝ) * (max (LI.bound (ofLex v).2) 1 : ℕ) := by
      rw [hzR]
      refine mul_le_mul_of_nonneg_left ?_ hDpos.le
      calc (wj : ℝ) ≤ (LI.bound (ofLex v).2 : ℝ) := by exact_mod_cast hle
        _ ≤ _ := by exact_mod_cast le_max_left _ _
    refine ⟨z.toNat, Set.mem_Iic.2 ?_, ?_⟩
    · have : z ≤ ((LI.den (ofLex v).2 * max (LI.bound (ofLex v).2) 1 : ℕ) : ℤ) := by
        have : (z : ℝ) ≤ ((LI.den (ofLex v).2 * max (LI.bound (ofLex v).2) 1 : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          exact hzB
        exact_mod_cast this
      omega
    · show ((z.toNat : ℕ) : ℝ) / LI.den (ofLex v).2 = (wj : ℝ)
      rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast Int.toNat_of_nonneg hz0', hzR]
      field_simp
  · exact ⟨0, Set.mem_Iic.2 (Nat.zero_le _), by simp⟩
  · obtain ⟨m, a, f, x, Y, u, w, hlift, hind⟩ := LI.lift _ _ hLL hmu1 hw0
    have hwD := hdenlift m a f x Y u w hlift hind
    have hI : ∀ r : ℝ, 0 < r → r ≤ 1 → LI.ideal _ (logVerticalFamily (st.affine U) vert q) r =
        LI.ideal _ (logVerticalFamily (st.affine U) vert q)
          ((⌈r * LI.den (ofLex v).2⌉ : ℤ) / LI.den (ofLex v).2 : ℝ) := by
      intro r hr hr1
      obtain ⟨k, hk0, hkD, hk⟩ := logPhaseOneFinite_ceil _ hD r hr hr1
      have hpos : (0 : ℝ) < ((⌈r * LI.den (ofLex v).2⌉ : ℤ) : ℝ) / LI.den (ofLex v).2 := by
        rw [hk]
        exact div_pos (by exact_mod_cast hk0) hDpos
      have hle1 : ((⌈r * LI.den (ofLex v).2⌉ : ℤ) : ℝ) / LI.den (ofLex v).2 ≤ 1 := by
        rw [hk]
        exact (div_le_one hDpos).2 (by exact_mod_cast hkD)
      rw [hlift.2.2.2.1 r hr hr1, hlift.2.2.2.1 _ hpos hle1,
        logPhaseOneFinite_monomialIdeal_ceil Y w _ _ _ hD hwD hdenw r]
    obtain ⟨k, hkD, hk⟩ := logPhaseOneFinite_sSup _
      (algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j)) _ hD hI
    refine ⟨k, Set.mem_Iic.2 (hkD.trans (Nat.le_mul_of_pos_right _ hB)), ?_⟩
    exact hk.symm

theorem logPhaseOneFinite_main (hX : ExcellentHypotheses d X) (st : Stage X)
    (vert : Finset (Fin st.r)) (U₀ : Set X) (Kb : X.IdealSheafData)
    (hst : IsLogPhaseOne p₀ d st vert U₀ Kb)
    (hP0 : ∀ (U : X.affineOpens) (q : Ideal (st.affine U).algebra) [q.IsPrime],
      (st.affine U).IsPoint q → (∃ j ∈ vert, (st.affine U).tauElem j ∈ q) →
      1 < LI.mu (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) →
      LI.weights (Localization.AtPrime q) (logVerticalFamily (st.affine U) vert q) ≠ 0) :
    (logIoSet LI st vert).Finite ∧ ∀ v, 1 < logIoMu v → (logEpSet LI st vert v).Finite :=
  ⟨logPhaseOneFinite_io LI hX st vert U₀ Kb hst hP0,
    fun v hv => logPhaseOneFinite_ep LI st vert U₀ Kb hst hP0 v hv⟩

end LargeCharacteristic.Mixed

end
