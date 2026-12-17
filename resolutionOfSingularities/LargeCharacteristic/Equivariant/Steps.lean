import LargeCharacteristic.Equivariant.Dictionary
import LargeCharacteristic.Equivariant.Transport
import LargeCharacteristic.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Equivariant

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData} {p : ℕ}

theorem isStableStage_next (st : Stage X) (hs : IsStableStage f II st) (F : st.Filtration)
    (hF : ∀ φ : X ⟶ X, IsIso φ → φ ≫ f = f → inverseImageIdeal II φ = II →
      ∀ (U V : X.affineOpens) (h : (V : X.Opens) = φ ⁻¹ᵁ (U : X.Opens))
        (ψ : (st.affine U).algebra →+* (st.affine V).algebra),
        (∀ (x : (st.affine U).algebra) (l : Fin st.r → ℤ),
          (ψ x : Laurent Γ(X, V) st.r).coeff l =
            (φ.appLE U V h.le).hom ((x : Laurent Γ(X, U) st.r).coeff l)) →
        ∀ i, (F.D V).FF i = ((F.D U).FF i).map ψ)
    (M j : ℕ) (hM : 1 ≤ M) : IsStableStage f II (st.next F M j hM) := by
  intro φ hφ hf hIφ v
  have := hφ
  rw [inverseImageIdeal_eq_iff]
  intro U V hUV
  have hJ : ∀ l, (st.affine V).J l = ((st.affine U).J l).map (φ.appLE U V hUV.le).hom :=
    fun l => ((inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm
  obtain ⟨ψ, hψ⟩ := exists_algebraHom (st.affine U) (st.affine V) _ hJ
  exact (nextIdeal_map (F.D U) (F.D V) _ (appLE_bijective φ U V hUV) hJ ψ hψ
    (hF φ hφ hf hIφ U V hUV ψ hψ) ((F.nu_eq V).trans (F.nu_eq U).symm)
    ((F.eps_eq V).trans (F.eps_eq U).symm) v).symm

theorem phaseOne_step_stable (I : StageInvariant k d) (hX : ResolutionHypotheses d f)
    [Fact p.Prime] [CharP k p] (h : StageHypotheses U₀ II) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II) (hs : IsStableStage f II st)
    (hmu : ∃ v ∈ st.ioSet I f, 1 < ioMu v) :
    ∃ st' : Stage X, st'.IsPhaseOne U₀ II ∧ PhaseOneProgress I f st' st ∧
      IsStableStage f II st' := by
  classical
  obtain ⟨hfin, -⟩ := ioSet_finite (p := p) f I hX h st hst
  obtain ⟨v, hv, hv1⟩ := hmu
  have hne : hfin.toFinset.Nonempty := ⟨v, hfin.mem_toFinset.2 hv⟩
  set io₀ := hfin.toFinset.min' hne with hio₀def
  have hio₀ : IsLeast (st.ioSet I f) io₀ :=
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
  have hep₀ : st.pointEp I f U q hq ∈ st.epSet I f io₀ := ⟨U, q, hq, hpt, hqio, rfl⟩
  obtain ⟨N, e, hD⟩ := phaseOne_exists_stepData (p := p) f I hX h st hst io₀ hio₀ hmu₀ _ hep₀
  obtain ⟨F, hF1, hFN, hFe, hFF⟩ :=
    phaseOne_exists_filtration (p := p) f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    phaseOne_next_isPhaseOne (p := p) f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    phaseOne_next_progress (p := p) f I hX h st hst io₀ hio₀ hmu₀ _ hep₀ N e hD F hF1 hFN hFe
      hFF M j hM hj hlink,
    isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  let _ : Algebra k Γ(X, V) := (baseRingHom f V).toAlgebra
  rw [hFF V, hFF U]
  exact phaseOneFiltration_map I (φ.appLE U V hUV.le).hom (appLE_bijective φ U V hUV)
    (fun c => appLE_baseRingHom f φ hf U V hUV.le c)
    (fun l => ((inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm)
    rfl ψ hψ _ _ (hD U).1 (hD V).1 N i

theorem phaseTwo_step_stable (hX : ResolutionHypotheses d f) [Fact p.Prime] [CharP k p]
    (h : StageHypotheses U₀ II) (st : Stage X) (hst : st.IsPhaseTwo U₀ II)
    (hs : IsStableStage f II st) (hfree : ¬ ∀ U : X.affineOpens, (st.affine U).IsFree) :
    ∃ st' : Stage X, st'.IsPhaseTwo U₀ II ∧ PhaseTwoProgress st' st ∧ IsStableStage f II st' := by
  classical
  obtain ⟨hfinI, h0, -⟩ := indexSet_finite (p := p) f hX st hst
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
  obtain ⟨F, hF⟩ := phaseTwo_exists_filtration f hX st hst χ
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨M, j, hM, hj, hlink⟩ := st.exists_link F fun U => ⟨(hst U).1, (hst U).2.1⟩
  refine ⟨st.next F M j hM,
    phaseTwo_next_isPhaseTwo (p := p) f hX h st hst hn χ hχ F hF M j hM hj hlink,
    phaseTwo_next_progress (p := p) f hX h st hst hn χ hχ F hF M j hM hj hlink m hm
      (degreeGroup q') ⟨U', q', hq', rfl, hindex⟩ hχ₀,
    isStableStage_next f st hs F (fun φ hφ hf hIφ U V hUV ψ hψ i => ?_) M j hM⟩
  have := hφ
  rw [hF V, hF U]
  exact chiFiltration_map (st.affine U) (st.affine V) χ (φ.appLE U V hUV.le).hom
    (appLE_bijective φ U V hUV)
    (fun l => ((inverseImageIdeal_eq_iff _ _ φ).1 (hs φ hφ hf hIφ l) U V hUV).symm) ψ hψ i

end LargeCharacteristic.Equivariant

end
