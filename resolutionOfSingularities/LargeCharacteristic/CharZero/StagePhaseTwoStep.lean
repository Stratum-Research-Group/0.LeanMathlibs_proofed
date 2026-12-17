import LargeCharacteristic.CharZero.StagePoints
import LargeCharacteristic.CharZero.PhaseTwoPlusTFacts

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic.CharZero

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

open Classical in

theorem regular_of_plusT_mem {R : Type*} [CommRing R] {r : ℕ} (st : AffineStage R r) {n : ℕ}
    (χ : (Fin r → ℤ) →+ ZMod n) {k : Type*} [Field k] [Algebra k R] [NeZero n] [IsNoetherianRing R] (hn : 2 ≤ n) (hχ : Function.Surjective χ)
    (hS1 : st.S1) (hS2 : st.S2) (hS3 : st.S3) (hS6 : st.S6) (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j)
    (q' : Ideal ((st.chiStageFiltration χ hS1).next M j hM).algebra) [q'.IsPrime]
    (hq' : ((st.chiStageFiltration χ hS1).next M j hM).IsPoint q')
    (qp : Ideal (st.chiStageFiltration χ hS1).plus) [qp.IsPrime]
    (hover : qp.comap ((st.chiStageFiltration χ hS1).toPlus M j hM) = q')
    (hq : st.IsPoint (qp.comap (st.chiStageFiltration χ hS1).includeBase))
    (hT : (st.chiStageFiltration χ hS1).plusT ∈ qp) :
    IsRegularLocalRing (Localization.AtPrime q') ∧
      (∀ a : Fin (r + 1) → Localization.AtPrime q',
        (∑ i ∈ Finset.univ.filter
            (fun i => ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q'),
          a i * algebraMap _ (Localization.AtPrime q')
            (((st.chiStageFiltration χ hS1).next M j hM).tauElem i)) ∈
          IsLocalRing.maximalIdeal (Localization.AtPrime q') ^ 2 →
        ∀ i, ((st.chiStageFiltration χ hS1).next M j hM).tauElem i ∈ q' →
          a i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q')) ∧
      ((degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index ≠ 0 →
        0 < (degreeGroup q').index ∧
          (degreeGroup q').index <
            (degreeGroup (qp.comap (st.chiStageFiltration χ hS1).includeBase)).index) := by
  classical
  have hBB : IsNoetherianRing st.algebra := by
    have : Algebra.FiniteType R st.algebra := ⟨(Subalgebra.fg_top _).2 hS1⟩
    exact Algebra.FiniteType.isNoetherianRing R st.algebra
  have hA : IsNoetherianRing ((st.chiStageFiltration χ hS1).next M j hM).algebra := by
    have : Algebra.FiniteType R ((st.chiStageFiltration χ hS1).next M j hM).algebra :=
      ⟨(Subalgebra.fg_top _).2 ((st.chiStageFiltration χ hS1).next_S1 hS1 M j hM)⟩
    exact Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨Q, -, -, hQh, -, huniq⟩ :=
    (st.chiStageFiltration χ hS1).exists_plus_prime hM q' hq'.2.1
  have hqph : IsHomogeneousIdealOf qp := (huniq qp inferInstance hover) ▸ hQh
  obtain ⟨hreg, hind⟩ := hS6 _ hq
  have hχ0 := PhaseTwoPlusT.chi_eq_zero_of_plusT_mem χ st hS1 qp hT
  obtain ⟨e, t, d, ι, ht, hspan, hdim, hιτ, hιinj⟩ :=
    PhaseTwoLocal.exists_homogeneous_regular_system st _ hq.2.1 hreg hind
  have hfr : Module.finrank
      (IsLocalRing.ResidueField
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase)))
      (IsLocalRing.CotangentSpace
        (Localization.AtPrime (qp.comap (st.chiStageFiltration χ hS1).includeBase))) = e := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 hreg
    rw [hdim] at h1
    exact_mod_cast h1
  have hFF := fun i =>
    st.chiFiltration_map_eq_span_monomials χ hS1 _ hq hreg hχ0 t d ht hspan hfr i
  subst hover
  obtain ⟨h1, h2⟩ := PhaseTwoPlusT.regular_core (k := k) χ st hS1 M j hM hA qp hqph hT hreg
    t d ι ht hspan hdim hιτ hιinj hFF
  exact ⟨h1, h2, fun hfin =>
    PhaseTwoPlusT.index_lt_of_plusT_mem χ st hn hS1 M j hM hj qp hT hq' t d ht hFF hfin⟩

theorem phaseTwo_next_isPhaseTwo (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM) :
    (st.next F M j hM).IsPhaseTwo U₀ II := by
  classical
  intro U
  have hl := hlink U
  have hχ0 : χ ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hχ 1
    rw [h0, AddMonoidHom.zero_apply] at hx
    have : Fact (1 < n) := ⟨by omega⟩
    exact (one_ne_zero : (1 : ZMod n) ≠ 0) hx.symm
  obtain ⟨hN, -⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  obtain ⟨h1, h2, h3, h4, h6, h7, h8⟩ := hst U
  rw [Stage.affine_next]
  rw [hF U] at hl ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AffineStage.StageFiltration.next_S1 _ h1 M j hM
  · exact AffineStage.StageFiltration.next_S2 _ hM hl
  · exact AffineStage.StageFiltration.next_S3 _ h3 hM hl
  · refine AffineStage.StageFiltration.next_S4 _ _ ?_ h4 ?_ M j hM
    · rintro x ⟨y, -, rfl⟩
      exact (U.2.primeIdealOf y).isPrime
    · intro x hx i
      obtain ⟨y, hyU, rfl⟩ := hx
      have _ := (U.2.primeIdealOf y).isPrime
      exact (st.affine U).chiFiltration_trivial_of_S4 χ _ h4 hχ0 _ ⟨y, hyU, rfl⟩ i
  · intro q' hqp hq'
    obtain ⟨Q, hQp, hQc, -, -, -⟩ :=
      @AffineStage.StageFiltration.exists_plus_prime _ _ _ _ _ M j hM q' hqp hq'.2.1
    have hQpt := (@AffineStage.StageFiltration.isPoint_next_iff _ _ _ _ _ M j hM hl q' hqp Q hQp hQc).1 hq'
    by_cases hT : ((st.affine U).chiStageFiltration χ (hst U).1).plusT ∈ Q
    · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_mem _ hM hl Q hQpt hT
      obtain ⟨hreg, hind, -⟩ := @LargeCharacteristic.CharZero.regular_of_plusT_mem _ _ _ (st.affine U) _ χ k _ _ _
        hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
    · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
      obtain ⟨hreg, hind, -⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
        (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
  · exact AffineStage.StageFiltration.next_S7 _ _ h7 hM hl
  · exact AffineStage.StageFiltration.next_S8 _ _ h8 hM hl

theorem phaseTwo_next_indexSet_nonempty (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (hne : st.indexSet.Nonempty) : (st.next F M j hM).indexSet.Nonempty := by
  classical
  obtain ⟨-, U, q, hq, -⟩ := hne
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  obtain ⟨q₀, hq₀, -, -, -, htop⟩ :=
    (st.affine U).exists_minimal_point (hst U).1 (hst U).2.1 (hst U).2.2.1 q hq
  have hχne : ¬ ∀ m ∈ degreeGroup q₀, χ m = 0 := by
    intro hall
    obtain ⟨x, hx⟩ := hχ 1
    have h0 := hall x (by rw [htop]; trivial)
    rw [hx] at h0
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero h0
  have hFF : ¬ (F.D U).FF 1 ≤ q₀ := by
    rw [hF U]
    intro hle
    have _ := hq₀.1
    have htop' := (st.affine U).chiFiltration_map_eq_top χ q₀ hq₀ hχne 1
    have hle' : ((st.affine U).chiFiltration χ 1).map
        (algebraMap (st.affine U).algebra (Localization.AtPrime q₀)) ≤
        IsLocalRing.maximalIdeal (Localization.AtPrime q₀) := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime q₀) q₀ x).2 (hle hx)
    rw [htop'] at hle'
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle')
  obtain ⟨q', hq'⟩ := (F.D U).exists_next_point hM (hlink U) q₀ hq₀ hFF
  have hA := st.affine_next F M j hM U
  have hex : ∃ q'' : Ideal ((st.next F M j hM).affine U).algebra,
      ((st.next F M j hM).affine U).IsPoint q'' := by
    rw [hA]
    exact ⟨q', hq'⟩
  obtain ⟨q'', hq''⟩ := hex
  exact ⟨_, U, q'', hq'', rfl⟩

theorem phaseTwo_next_point (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (U : X.affineOpens) (q' : Ideal ((st.next F M j hM).affine U).algebra)
    (hq' : ((st.next F M j hM).affine U).IsPoint q') :
    ∃ q : Ideal (st.affine U).algebra, (st.affine U).IsPoint q ∧
      ((degreeGroup q').index < (degreeGroup q).index ∨
        (degreeGroup q' = (degreeGroup q).comap (initHom st.r) ∧
          ¬ ∀ x ∈ degreeGroup q, χ x = 0)) := by
  classical
  have hl := hlink U
  obtain ⟨hN, -⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  have h2 := (hst U).2.1
  have h3 := (hst U).2.2.1
  have h6 := (hst U).2.2.2.2.1
  have hA := st.affine_next F M j hM U
  generalize (st.next F M j hM).affine U = A at q' hq' hA
  subst hA
  generalize hD : F.D U = D' at q' hq' hl
  rw [hF U] at hD
  subst hD
  have hqp := hq'.1
  obtain ⟨Q, hQp, hQc, -, -, -⟩ :=
    @AffineStage.StageFiltration.exists_plus_prime _ _ _ _ _ M j hM q' hqp hq'.2.1
  have hQpt := (@AffineStage.StageFiltration.isPoint_next_iff _ _ _ _ _ M j hM hl q' hqp Q hQp
    hQc).1 hq'
  by_cases hT : ((st.affine U).chiStageFiltration χ (hst U).1).plusT ∈ Q
  · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_mem _ hM hl Q hQpt hT
    obtain ⟨-, -, hidx⟩ := @LargeCharacteristic.CharZero.regular_of_plusT_mem _ _ _ (st.affine U) _ χ k _ _ _
      hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
    exact ⟨_, hqpt, Or.inl (hidx ((st.affine U).degreeGroup_index_ne_zero h2 _ hqpt)).2⟩
  · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
    obtain ⟨-, -, hdeg⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
      (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
    obtain ⟨x, hx, hχx⟩ := (st.affine U).chi_ne_zero_of_plusT_notMem χ (hst U).1 M j hM hj q' hq' Q
      hQc hT
    refine ⟨_, hqpt, Or.inr ⟨?_, fun hall => hχx (hall x hx)⟩⟩
    ext v
    exact hdeg v

theorem phaseTwo_next_progress (hX : ResolutionHypotheses d f) (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (m : ℕ) (hm : IsGreatest st.indexSet m) (M₀ : AddSubgroup (Fin st.r → ℤ))
    (hM₀ : M₀ ∈ st.groupsOfIndex m) (hχ₀ : ∀ x ∈ M₀, χ x = 0) :
    PhaseTwoProgress (st.next F M j hM) st := by
  classical
  have hst' := LargeCharacteristic.CharZero.phaseTwo_next_isPhaseTwo f hX h st hst hn χ hχ F hF M j hM hj hlink
  obtain ⟨-, -, hfinG⟩ := LargeCharacteristic.CharZero.indexSet_finite f hX st hst
  obtain ⟨hfin', -, -⟩ := LargeCharacteristic.CharZero.indexSet_finite f hX _ hst'
  have hne' := LargeCharacteristic.CharZero.phaseTwo_next_indexSet_nonempty f hX h st hst hn χ hχ F hF M j hM hj hlink
    ⟨m, hm.1⟩
  have hm' : IsGreatest (st.next F M j hM).indexSet (sSup (st.next F M j hM).indexSet) :=
    ⟨hne'.csSup_mem hfin', fun x hx => le_csSup hfin'.bddAbove hx⟩
  refine ⟨m, _, hm, hm', ?_⟩
  set m' := sSup (st.next F M j hM).indexSet
  have hkey := LargeCharacteristic.CharZero.phaseTwo_next_point f hX h st hst hn χ hχ F hF M j hM hj hlink
  have hci : ∀ G : AddSubgroup (Fin st.r → ℤ), (G.comap (initHom st.r)).index = G.index :=
    fun G => G.index_comap_of_surjective (initHom_surjective st.r)
  obtain ⟨U, q', hq', hidx⟩ := hm'.1
  obtain ⟨q, hq, hcase⟩ := hkey U q' hq'
  have hqm : (degreeGroup q).index ≤ m := hm.2 ⟨U, q, hq, rfl⟩
  rcases hcase with hlt | ⟨hcomap, -⟩
  · exact Or.inl (by omega)
  · have hle : m' ≤ m := by
      rw [← hidx]
      exact ((congrArg AddSubgroup.index hcomap).trans (hci _)).trans_le hqm
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hsub : (st.next F M j hM).groupsOfIndex m' ⊆
          (fun G => G.comap (initHom st.r)) '' (st.groupsOfIndex m \ {M₀}) := by
        rintro G ⟨U', q'', hq'', rfl, hGi⟩
        obtain ⟨q₂, hq₂, hc₂⟩ := hkey U' q'' hq''
        have hq₂m : (degreeGroup q₂).index ≤ m := hm.2 ⟨U', q₂, hq₂, rfl⟩
        rcases hc₂ with hlt₂ | ⟨hcomap₂, hχ₂⟩
        · omega
        · refine ⟨degreeGroup q₂, ⟨⟨U', q₂, hq₂, rfl, ?_⟩, ?_⟩, hcomap₂.symm⟩
          · exact (hci _).symm.trans ((congrArg AddSubgroup.index hcomap₂).symm.trans (hGi.trans heq))
          · intro hmem
            apply hχ₂
            rw [Set.mem_singleton_iff] at hmem
            rw [hmem]
            exact hχ₀
      have hfinM : (st.groupsOfIndex m).Finite := hfinG m
      have hfinD : (st.groupsOfIndex m \ {M₀}).Finite := hfinM.subset Set.sdiff_subset
      calc ((st.next F M j hM).groupsOfIndex m').ncard
          ≤ ((fun G => G.comap (initHom st.r)) '' (st.groupsOfIndex m \ {M₀})).ncard :=
            Set.ncard_le_ncard hsub (hfinD.image _)
        _ ≤ (st.groupsOfIndex m \ {M₀}).ncard := Set.ncard_image_le hfinD
        _ < (st.groupsOfIndex m).ncard := Set.ncard_sdiff_singleton_lt_of_mem hM₀ hfinM

end LargeCharacteristic.CharZero

end
