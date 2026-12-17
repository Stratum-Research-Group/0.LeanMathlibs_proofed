import Desingularization.LogResolution.OrthonormalFrames.EvalTsumFiberCount
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma inOpenUnitPolydisc_of_quotientRel {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : TangentModelData p ι t j} {hj : j ≤ n} {κ : QuotientKind}
    {a a' : Fin j → P} (h : QuotientRel S hj κ a a') : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := by
  cases κ
  · obtain ⟨h1, rfl⟩ := h
    exact h1
  · exact h.1.2.1
  · exact h.2.1

lemma encard_fiber_eq_pow_of_isArtinSchreierTower {p : ℕ} (hTL : FiberSystems.TowerProperties.{u} p) {j : ℕ} {P' Q : Type u} [NormedField P'] [IsUltrametricDist P']
    [CharP P' p] (hP' : FiberSystems.IsMaximalValuedField P') [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (hQac : IsAlgClosed Q) (i : P' →+* Q) (hi : FiberSystems.IsIsometric i) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P'}
    (hW : FiberSystems.IsArtinSchreierTower p r W) :
    (∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (W m)) = z m}.encard = ((p ^ r : ℕ) : ℕ∞)) ∧
    (∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map i (W m))) := by
  obtain ⟨hq, -, -, hQ'⟩ := hTL j P' hP' r W hW
  obtain ⟨-, -, heq⟩ := hQ' Q i hi
  refine ⟨heq hQac, fun a ha m => norm_evalTsum_lt_one (fun I => ?_) ?_ ha⟩
  · rw [coeff_map, hi]
    exact (hq.1 m).1 I
  · rw [constantCoeff_map, (hq.1 m).2, map_zero]

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem evalTsum_tower_eq_iff_quotientRel [Fact p.Prime] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hTL : FiberSystems.TowerProperties.{u} p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j) (κ : QuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : ValuedPBasisFrame k p v G t s e')
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hsm : CardLtResidueField (Set.range ι)) (hst : IsQuotientCoordinates S hj κ w β)
    (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : E.Q →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃ₐ[k] Q) (hg : FiberSystems.IsIsometric g)
    (hgη : ∀ h, g (i (E.i (ι h))) = i (L.η h)) (η'' : K →ₐ[k] Q) (hη : ∀ h, η'' h = i (L.η h))
    (S'' : TangentModelData p η'' t j) (hM : S''.M = Y.S.M)
    (hsub : κ ≠ .top → ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) →
        QuotientRel S'' hj κ a a')
    (a a' : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) ↔
      QuotientRel S'' hj κ a a' := by
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hQM : FiberSystems.IsMaximalValuedField Q := ⟨hQ.ac, hQ.sph, hQ.onto⟩
  have hPM : FiberSystems.IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hEM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  let E2 : BigIsometricExtension k P := { Q := Q, big := hQ, i := i.comp E.i, iso := fun x => by simp [hi, E.iso] }
  obtain ⟨S1, hS1, -⟩ := hBC K P v G ι hF.vff hF.thick hv hsm n t j S E2 hP
  obtain ⟨τ, σ, -, hσ, -, -, -, hRel⟩ := hConj K Q (E2.i.comp ι) η'' n t j hj S1 S'' g hQ
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) (hM.trans (Y.M_eq.trans hS1.1.symm)) hg
    (fun h => by simp [E2, hgη, hη])
    (Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry ι E2.i E2.iso hsm)
  obtain ⟨hσi, hσs⟩ := bijective_evalTsum_of_isAutFixingOrigin hTL hQM hσ
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hσD : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (σ m) := fun b hb m =>
    norm_evalTsum_lt_one (hσ.1.1 m).1 (hσ.2 m) hb
  obtain ⟨hfib0, hD0⟩ := encard_fiber_eq_pow_of_isArtinSchreierTower hTL hPM hQ.ac (E2.i : P →+* Q) (fun x => E2.iso x) hr
  have hcls1 : ∀ b, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → {b' | QuotientRel S1 hj κ b b'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro b hb
    have : {b' | QuotientRel S1 hj κ b b'} =
        {b' | InOpenUnitPolydisc b' ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b' (map (E2.i : P →+* Q) (w m)) =
          Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E2.i : P →+* Q) (w m))} := by
      ext b'
      constructor
      · intro h
        exact ⟨inOpenUnitPolydisc_of_quotientRel h, fun m => ((hst.sepE E2 S1 hS1 b b' hb (inOpenUnitPolydisc_of_quotientRel h)).2 h m).symm⟩
      · rintro ⟨hb', h⟩
        exact (hst.sepE E2 S1 hS1 b b' hb hb').1 fun m => (h m).symm
    rw [this]
    exact hfib0 _ (hD0 b hb)
  have hcls : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → {a' | QuotientRel S'' hj κ a a'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro a ha
    rw [encard_rel_class_eq_of_bijOn (QuotientRel S'' hj κ) (QuotientRel S1 hj κ) (fun a m => g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum a (σ m)))
      (fun a a' ha ha' h => hσi a a' ha ha' fun m => g.symm.injective (congrFun h m))
      (fun b hb => by
        obtain ⟨a, ha, h⟩ := hσs (fun m => g (b m)) (fun m => by rw [hg]; exact hb m)
        exact ⟨a, ha, funext fun m => by rw [h m, AlgEquiv.symm_apply_apply]⟩)
      (fun a a' ha ha' => hRel κ a a' ha ha') (fun _ _ h => inOpenUnitPolydisc_of_quotientRel h) (fun _ _ h => inOpenUnitPolydisc_of_quotientRel h) a ha]
    exact hcls1 _ (fun m => by rw [hgs]; exact hσD a ha m)
  obtain ⟨hfib, hWD⟩ := encard_fiber_eq_pow_of_isArtinSchreierTower hTL hEM hQ.ac (i : E.Q →+* Q) hi (Y.tow r hr)
  have hsub' : ∀ a a', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (i : E.Q →+* Q) (Y.w m)) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (map (i : E.Q →+* Q) (Y.w m))) →
        QuotientRel S'' hj κ a a' := by
    by_cases hκ : κ = .top
    · subst hκ
      have hone : ((p ^ r : ℕ) : ℕ∞) = 1 := by
        obtain ⟨z, hz⟩ : ∃ z : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := ⟨0, fun m => by simp⟩
        rw [← hcls z hz]
        have : {a' | QuotientRel S'' hj .top z a'} = {z} := by
          ext a'
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2.symm, fun h => ⟨hz, h.symm⟩⟩
        rw [this, Set.encard_singleton]
      exact rel_of_evalTsum_eq_of_encard_fiber_eq_one _ _ hWD (fun z hz => (hfib z hz).trans hone) (fun a ha => ⟨ha, rfl⟩)
    · exact hsub hκ
  exact evalTsum_eq_iff_of_encard_eq _ _ (p ^ r) hWD hfib hcls hsub' a a' ha ha'

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
