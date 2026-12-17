import LargeCharacteristic.Equivariant.Steps
import LargeCharacteristic.Equivariant.FirstStage
import LargeCharacteristic.Excellent.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.EquivariantExcellent

section Transport

variable {k : Type u} [Field k] [Fact (Excellent.ExcellentFiniteTypeStable k)] {d : ℕ}
  (I : Excellent.ExcStageInvariant k d)
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] {r : ℕ}

theorem stableSteps_phaseOneFiltration_map {st : AffineStage R r} {st' : AffineStage R' r}
    (ρ : R →+* R') (hρ : Function.Bijective ρ)
    (hρk : ∀ c : k, ρ (algebraMap k R c) = algebraMap k R' c)
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (hlam : st'.lam = st.lam)
    (ψ : st.algebra →+* st'.algebra)
    (hψ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (ψ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (io₀ : Lex (ℕᵒᵈ × ENNReal)) (ep₀ : Fin r → ℝ) (h : Excellent.PhaseOneSetting I st io₀)
    (h' : Excellent.PhaseOneSetting I st' io₀) (N : ℕ) (i : ℤ) :
    Excellent.phaseOneFiltration I st' io₀ ep₀ N i =
      (Excellent.phaseOneFiltration I st io₀ ep₀ N i).map ψ := by
  show generatedFiltration _ _ = (generatedFiltration _ _).map ψ
  rw [generatedFiltration_map]
  exact generatedFiltration_congr (fun b hb hb' =>
    Excellent.centreIdealLocalisation_map_eq I ρ ψ hψ hρk 1
      (Equivariant.isLocalization_away_one_algebra st st' ρ hρ hJ ψ hψ) hlam io₀ ep₀ h h' b hb
      hb') _

end Transport

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

theorem stableSteps_firstStageOn (hX : ExcellentHypotheses d X) (II : X.IdealSheafData) :
    Equivariant.IsStableStage f II (Excellent.firstStageOn hX II) := by
  intro φ hφ _ hIφ c
  have := hφ
  rw [Equivariant.inverseImageIdeal_eq_iff]
  intro U V hUV
  have hII := (Equivariant.inverseImageIdeal_eq_iff _ _ φ).1 hIφ U V hUV
  show (firstIdeal (II.ideal U) c).map _ = firstIdeal (II.ideal V) c
  unfold firstIdeal
  rw [Ideal.map_pow, Ideal.map_mul, hII,
    Equivariant.map_annihilatorSum _ (Equivariant.appLE_bijective φ U V hUV)]

theorem exists_firstStage_stable (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II) :
    ∃ st : Stage X, 1 ≤ st.r ∧ st.IsPhaseOne U₀ II ∧ Equivariant.IsStableStage f II st := by
  refine ⟨Excellent.firstStageOn hX II, le_rfl, fun U => ?_, stableSteps_firstStageOn f hX II⟩
  obtain ⟨hN, -⟩ := Excellent.isNoetherianRing_isReduced_of_resolutionHypotheses hX U
  exact ⟨FirstStage.S1 (II.ideal U), FirstStage.S2 (II.ideal U), FirstStage.S3 (II.ideal U),
    Excellent.firstStageOn_S4 hX h U, FirstStage.S5 (II.ideal U), FirstStage.S7 (II.ideal U),
    FirstStage.S8 (II.ideal U)⟩

variable [Fact (Excellent.ExcellentFiniteTypeStable k)]

theorem phaseOne_step_stable (I : Excellent.ExcStageInvariant k d) (hX : ExcellentHypotheses d X)
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseOne U₀ II)
    (hs : Equivariant.IsStableStage f II st)
    (hmu : ∃ v ∈ Excellent.Stage.ioSet I f st, 1 < ioMu v) :
    ∃ st' : Stage X, st'.IsPhaseOne U₀ II ∧ Excellent.PhaseOneProgress I f st' st ∧
      Equivariant.IsStableStage f II st' := by
  classical
  obtain ⟨hfin, -⟩ := Excellent.ioSet_finite f I hX h st hst
  obtain ⟨v, hv, hv1⟩ := hmu
  have hne : hfin.toFinset.Nonempty := ⟨v, hfin.mem_toFinset.2 hv⟩
  set io₀ := hfin.toFinset.min' hne with hio₀def
  have hio₀ : IsLeast (Excellent.Stage.ioSet I f st) io₀ :=
    ⟨hfin.mem_toFinset.1 (Finset.min'_mem _ hne),
      fun x hx => Finset.min'_le _ _ (hfin.mem_toFinset.2 hx)⟩
  have hmu₀ : 1 < ioMu io₀ := by
    have hle : toLex (ofLex io₀) ≤ toLex (ofLex v) := hio₀.2 hv
    refine lt_of_lt_of_le hv1 ?_
    rcases (Prod.Lex.le_iff).1 hle with h1 | ⟨h1, -⟩
    · exact OrderDual.ofDual_le_ofDual.2 h1.le
    · have h2 := congrArg OrderDual.ofDual h1
      simp only [ofLex_toLex] at h2
      exact h2.symm.le
  obtain ⟨U, q, hq, hpt, hqio⟩ := hio₀.1
  have hep₀ : Excellent.Stage.pointEp I f st U q hq ∈ Excellent.Stage.epSet I f st io₀ :=
    ⟨U, q, hq, hpt, hqio, rfl⟩
  obtain ⟨N, e, hD⟩ := Excellent.phaseOne_exists_stepData f I hX h st hst io₀ hio₀ hmu₀ _ hep₀
  obtain ⟨F, hF1, hFN, hFe, hFF⟩ :=
    Excellent.phaseOne_exists_filtration f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD
  have _ : CompactSpace X := hX.1
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    Excellent.phaseOne_next_isPhaseOne f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    Excellent.phaseOne_next_progress f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    Equivariant.isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  rw [hFF V, hFF U]
  exact stableSteps_phaseOneFiltration_map I (φ.appLE U V hUV.le).hom
    (Equivariant.appLE_bijective φ U V hUV)
    (fun c => Equivariant.appLE_baseRingHom f φ hf U V hUV.le c)
    (fun l => ((Equivariant.inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm)
    rfl ψ hψ _ _ (hD U).1 (hD V).1 N i

theorem phaseTwo_step_stable (hX : ExcellentHypotheses d X) (h : StageHypotheses U₀ II)
    (st : Stage X) (hst : st.IsPhaseTwo U₀ II) (hs : Equivariant.IsStableStage f II st)
    (hfree : ¬ ∀ U : X.affineOpens, (st.affine U).IsFree) :
    ∃ st' : Stage X, st'.IsPhaseTwo U₀ II ∧ PhaseTwoProgress st' st ∧
      Equivariant.IsStableStage f II st' := by
  classical
  obtain ⟨hfinI, h0, -⟩ := Excellent.indexSet_finite hX st hst
  simp only [AffineStage.IsFree, not_forall] at hfree
  obtain ⟨U, q, hq, hne⟩ := hfree
  have hne' : st.indexSet.Nonempty := ⟨_, U, q, hq, rfl⟩
  have hm : IsGreatest st.indexSet (sSup st.indexSet) :=
    ⟨hne'.csSup_mem hfinI, fun x hx => le_csSup hfinI.bddAbove hx⟩
  set m := sSup st.indexSet with hmdef
  obtain ⟨U', q', hq', hindex⟩ := hm.1
  have hqi : (degreeGroup q).index ∈ st.indexSet := ⟨U, q, hq, rfl⟩
  have hqi0 : (degreeGroup q).index ≠ 0 := fun h => h0 (h ▸ hqi)
  have hqi1 : (degreeGroup q).index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.1 h)
  have hm2 : 2 ≤ m := le_trans (by omega) (hm.2 hqi)
  have hM₀ : degreeGroup q' ≠ ⊤ := by
    intro h
    rw [h, AddSubgroup.index_top] at hindex
    omega
  obtain ⟨n, hn, χ, hχ, hχ₀⟩ := exists_chi_of_ne_top (degreeGroup q') hM₀ (by omega)
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨F, hF⟩ := Excellent.phaseTwo_exists_filtration f hX st hst χ
  have _ : CompactSpace X := hX.1
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    Excellent.phaseTwo_next_isPhaseTwo f hX h st hst hn χ hχ F hF M j hM hj hlink,
    Excellent.phaseTwo_next_progress f hX h st hst hn χ hχ F hF M j hM hj hlink m hm
      (degreeGroup q') ⟨U', q', hq', rfl, hindex⟩ hχ₀,
    Equivariant.isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  rw [hF V, hF U]
  exact Equivariant.chiFiltration_map (st.affine U) (st.affine V) χ (φ.appLE U V hUV.le).hom
    (Equivariant.appLE_bijective φ U V hUV)
    (fun l => ((Equivariant.inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm)
    ψ hψ i

end LargeCharacteristic.EquivariantExcellent

end
