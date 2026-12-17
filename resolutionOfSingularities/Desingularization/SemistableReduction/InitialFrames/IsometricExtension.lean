import Desingularization.SemistableReduction.InitialFrames.ArtinSchreierFiberCount
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma fiberCoeff_map {n j : ℕ} (hj : j ≤ n) {A B : Type u} [NormedField A] [NormedField B] (i : A →+* B) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n A)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (map i f) I = map i (frameCoeff hj f I) := by
  ext J
  simp only [coeff_map]
  rfl

lemma evalAt_subst {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hW : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (W m) ∧ constantCoeff (W m) = 0) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) : Desingularization.NonarchimedeanAnalysis.evalTsum a (subst W f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (W m)) f := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hW m).2)]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp (fun m => ⟨(hW m).1, by rw [(hW m).2, norm_zero]; exact hρ0⟩) hρ0 hρ1 hρ hf

lemma discQuotientRel_flat_of_evalAt_tower_eq {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [Algebra k Q] (i : E.Q →+* Q) (hi : UniversalPolydiscs.IsIsometric i) {η'' : K →ₐ[k] Q} (S'' : PowerSeriesModel p η'' t j)
    (hΦ : ∀ (h : Y.S.M) (h' : S''.M), (h' : K) = h → S''.Φ h' = map i (Y.S.Φ h))
    (hq : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w m) ∧ constantCoeff (Y.w m) = 0) :
    ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map i (Y.w m))) →
      DiscQuotientRel S'' hj .flat a a' := by
  intro a a' ha ha' h
  have hW' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i (Y.w m)) ∧ constantCoeff (map i (Y.w m)) = 0 := fun m =>
    ⟨fun I => by rw [coeff_map, hi]; exact (hq m).1 I, by rw [constantCoeff_map, (hq m).2, map_zero]⟩
  refine ⟨ha, ha', fun m => ?_⟩
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i (Y.β' m)) := by
    obtain ⟨C, hC⟩ := (Y.fac m).1
    exact ⟨C, fun I => by rw [coeff_map, hi]; exact hC I⟩
  have hb : baseMap S'' hj m = subst (fun m => map i (Y.w m)) (map i (Y.β' m)) := by
    have h2 := (Y.fac m).2
    unfold baseMap at h2 ⊢
    rw [hΦ ⟨_, Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ ⟨_, S''.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ rfl, fiberCoeff_map, h2,
      map_subst (hasSubst_of_constantCoeff_zero fun m => (hq m).2)]
  rw [hb, evalAt_subst hW' hf ha, evalAt_subst hW' hf ha']
  congr 1
  funext m'
  exact h m'

lemma exists_isIsometric_algEquiv_extending (hU : UniversalPolydiscs.IsometryExtends.{u}) {k A B : Type u} [Field k] [NormedField A] [NormedField B]
    [IsUltrametricDist B] [Algebra k A] [Algebra k B] (hB : UniversalPolydiscs.IsMaximalValuedField B) (i : A →ₐ[k] B)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (g : A ≃ₐ[k] A) (hg : UniversalPolydiscs.IsIsometric g) :
    ∃ g' : B ≃ₐ[k] B, UniversalPolydiscs.IsIsometric g' ∧ ∀ x, g' (i x) = i (g x) := by
  set e := RingHom.rangeRestrictFieldEquiv (i : A →+* B) with he
  have he' : ∀ y, ((e y : (i : A →+* B).fieldRange) : B) = i y := fun y => rfl
  let σ : (i : A →+* B).fieldRange →+* B :=
    ((i : A →+* B).comp (g : A →+* A)).comp (e.symm : (i : A →+* B).fieldRange →+* A)
  have hσ : ∀ x, σ x = i (g (e.symm x)) := fun x => rfl
  have hx : ∀ x : (i : A →+* B).fieldRange, i (e.symm x) = x := fun x => by
    rw [← he', RingEquiv.apply_symm_apply]
  obtain ⟨g'', hg'', hg''σ⟩ := hU B hB (i : A →+* B).fieldRange σ
    (fun x => by rw [hσ, hi, hg, ← hi, hx]) (Or.inr (by
      ext y; constructor
      · rintro ⟨x, rfl⟩; rw [hσ]; exact ⟨_, rfl⟩
      · rintro ⟨a, rfl⟩
        refine ⟨e (g.symm a), ?_⟩
        rw [hσ, RingEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]; rfl))
  have hcomm : ∀ x, g'' (i x) = i (g x) := fun x => by
    have := hg''σ (e x)
    rw [he', hσ, RingEquiv.symm_apply_apply] at this
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := g'') (fun c => ?_), hg'', fun x => hcomm x⟩
  rw [← i.commutes, hcomm, AlgEquiv.commutes]

end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
