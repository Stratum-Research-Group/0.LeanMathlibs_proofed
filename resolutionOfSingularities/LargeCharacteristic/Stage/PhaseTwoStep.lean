import LargeCharacteristic.Stage.PhaseTwo
import LargeCharacteristic.Stage.GeneralStepScheme
import LargeCharacteristic.Stage.Hypotheses
import LargeCharacteristic.Stage.FiltrationLocalisation
import LargeCharacteristic.Stage.Localisation
import LargeCharacteristic.Stage.FirstStep
import LargeCharacteristic.Stage.PointRings
import LargeCharacteristic.Stage.NextPoint

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData} {p : ℕ}

theorem phaseTwo_exists_filtration (_hX : ResolutionHypotheses d f) (st : Stage X)
    (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n] (χ : (Fin st.r → ℤ) →+ ZMod n) :
    ∃ F : st.Filtration, ∀ U : X.affineOpens,
      F.D U = (st.affine U).chiStageFiltration χ (hst U).1 := by
  classical
  refine ⟨{ D := fun U => (st.affine U).chiStageFiltration χ (hst U).1
            N := n
            nu := n
            eps := fun j => chiLevel χ (Pi.single j 1)
            one_le_nu := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
            N_eq := fun _ => rfl
            nu_eq := fun _ => rfl
            eps_eq := fun _ => rfl
            map_plusIdeal := ?_ }, fun _ => rfl⟩
  intro U g v
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U g
  refine (AffineStage.StageFiltration.plusIdeal_map_of_isLocalization _ _ _ g
    (U.2.isLocalization_basicOpen g) φ hφ (fun l => ((st.J l).map_ideal_basicOpen U g).symm)
    (fun i => (st.affine U).chiFiltration_map_of_isLocalization χ _ _ φ hφ g hloc i) v).symm

theorem phaseTwo_next_isPhaseTwo (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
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
    have : (1 : ZMod n) ≠ 0 := by
      have : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero
    exact this hx.symm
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
      obtain ⟨hreg, hind, -⟩ := @AffineStage.regular_of_plusT_mem _ _ _ (st.affine U) _ χ k _ p _ _ _ _
        hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
    · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
      obtain ⟨hreg, hind, -⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
        (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
      exact ⟨hreg, hind⟩
  · exact AffineStage.StageFiltration.next_S7 _ _ h7 hM hl
  · exact AffineStage.StageFiltration.next_S8 _ _ h8 hM hl

def initHom (r : ℕ) : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun := Fin.init
  map_zero' := rfl
  map_add' _ _ := rfl

theorem initHom_surjective (r : ℕ) : Function.Surjective (initHom r) :=
  fun v => ⟨Fin.snoc (α := fun _ => ℤ) v 0, Fin.init_snoc (α := fun _ => ℤ) _ _⟩

theorem phaseTwo_next_indexSet_nonempty (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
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

theorem phaseTwo_next_point (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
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
    obtain ⟨-, -, hidx⟩ := @AffineStage.regular_of_plusT_mem _ _ _ (st.affine U) _ χ k _ p _ _ _ _
      hN hn hχ (hst U).1 h2 h3 h6 M j hM hj q' hqp hq' Q hQp hQc hqpt hT
    refine ⟨_, hqpt, Or.inl (hidx ((st.affine U).degreeGroup_index_ne_zero h2 _ hqpt)).2⟩
  · obtain ⟨hqpt, -, -⟩ := AffineStage.StageFiltration.plus_point_of_T_notMem _ hM hl Q hQpt hT
    obtain ⟨-, -, hdeg⟩ := @AffineStage.regular_of_plusT_notMem _ _ _ (st.affine U) _ χ _ hN hn hχ
      (hst U).1 h2 h3 h6 M j hM q' hqp hq' Q hQp hQc hqpt hT
    obtain ⟨x, hx, hχx⟩ := (st.affine U).chi_ne_zero_of_plusT_notMem χ (hst U).1 M j hM hj q' hq' Q
      hQc hT
    refine ⟨_, hqpt, Or.inr ⟨?_, fun hall => hχx (hall x hx)⟩⟩
    ext v
    exact hdeg v

theorem phaseTwo_next_progress (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (χ : (Fin st.r → ℤ) →+ ZMod n) (hχ : Function.Surjective χ) (F : st.Filtration)
    (hF : ∀ U : X.affineOpens, F.D U = (st.affine U).chiStageFiltration χ (hst U).1)
    (M j : ℕ) (hM : 1 ≤ M) (hj : 1 ≤ j) (hlink : ∀ U : X.affineOpens, (F.D U).Link M j hM)
    (m : ℕ) (hm : IsGreatest st.indexSet m) (M₀ : AddSubgroup (Fin st.r → ℤ))
    (hM₀ : M₀ ∈ st.groupsOfIndex m) (hχ₀ : ∀ x ∈ M₀, χ x = 0) :
    PhaseTwoProgress (st.next F M j hM) st := by
  classical
  have hst' := phaseTwo_next_isPhaseTwo (p := p) f hX h st hst hn χ hχ F hF M j hM hj hlink
  obtain ⟨-, -, hfinG⟩ := indexSet_finite (p := p) f hX st hst
  obtain ⟨hfin', -, -⟩ := indexSet_finite (p := p) f hX _ hst'
  have hne' := phaseTwo_next_indexSet_nonempty (p := p) f hX h st hst hn χ hχ F hF M j hM hj hlink
    ⟨m, hm.1⟩
  have hm' : IsGreatest (st.next F M j hM).indexSet (sSup (st.next F M j hM).indexSet) :=
    ⟨hne'.csSup_mem hfin', fun x hx => le_csSup hfin'.bddAbove hx⟩
  refine ⟨m, _, hm, hm', ?_⟩
  set m' := sSup (st.next F M j hM).indexSet
  have hkey := phaseTwo_next_point (p := p) f hX h st hst hn χ hχ F hF M j hM hj hlink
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

end LargeCharacteristic

end
