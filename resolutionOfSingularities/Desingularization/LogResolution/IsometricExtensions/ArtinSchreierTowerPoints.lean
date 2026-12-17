import Desingularization.LogResolution.IsometricExtensions.InfiniteResidueField
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslateCoordinate

open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {p : ℕ}
  [hp : Fact p.Prime] [CharP Q p]

lemma exists_evalPoint_eq_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hQ : IsMaximalValuedField Q) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : IsArtinSchreierTower p r w) {z : Fin j → Q} (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : ∃ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x ∧ evalPoint w x = z := by
  have h := (hT j Q hQ r w hw).2.2.2 Q (RingHom.id Q) (fun x => rfl)
  have h2 := h.2.2 hQ.ac z hz
  have hne : Set.Nonempty {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (RingHom.id Q) (w m)) = z m} := by
    rw [← Set.encard_pos, h2]
    exact_mod_cast pow_pos hp.out.pos r
  obtain ⟨x, hx, hx2⟩ := hne
  refine ⟨x, hx, funext fun m => ?_⟩
  simpa [map_id, evalPoint] using hx2 m

lemma inOpenUnitPolydisc_single_add (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => (Pi.single a π : Fin j → Q) m + b m := fun m => by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hb m))
  by_cases h : m = a
  · subst h; simpa using hπ
  · simp [h]

lemma evalPoint_artinSchreierSubst_single_add (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    evalPoint (artinSchreierSubst p a π) (fun m => (Pi.single a π : Fin j → Q) m + b m) = evalPoint (artinSchreierSubst p a π) b := by
  rw [evalPoint_artinSchreierSubst a π (inOpenUnitPolydisc_single_add a hπ hb), evalPoint_artinSchreierSubst a π hb]
  funext m
  by_cases h : m = a
  · subst h
    simp only [if_pos, Pi.single_eq_same]
    rw [add_pow_char]
    have := pow_sub_one_mul hp.out.ne_zero π
    linear_combination (-1 : Q) * this
  · simp [h]

theorem exists_eq_comp_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hQ : IsMaximalValuedField Q) {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : IsArtinSchreierTower p r w) : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      (∀ x y, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y → evalPoint w x = evalPoint w y → Desingularization.NonarchimedeanAnalysis.evalTsum x f = Desingularization.NonarchimedeanAnalysis.evalTsum y f) →
      ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := by
  haveI : Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q)) := by
    haveI := hQ.ac; exact infinite_residueField_ringOfIntegers
  induction hw with
  | base v hv =>
    intro f hf _
    obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu le_rfl zero_lt_one hf, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro f hf hfib
    have hwA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w := isAdmissibleSubst_of_isArtinSchreierTower hw
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hvA := isAdmissibleSubst_of_isAutFixingOrigin hv
    have hsA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.isAdmissibleSubst_comp hA hvA
    have hw' : (fun m => subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) =
        fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) := by
      funext m; rw [subst_eq_comp hA, subst_eq_comp hwA]
    rw [hw'] at hfib ⊢
    have hev : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m))) x =
        evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (evalPoint w x) := fun x hx => evalPoint_comp hwA hsA hx
    obtain ⟨f₁, hf₁, rfl⟩ := ih f hf fun x y hx hy hxy =>
      hfib x y hx hy (by rw [hev x hx, hev y hy, hxy])
    have hf1 : ∀ b b', Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' → evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) b =
        evalPoint (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) b' → Desingularization.NonarchimedeanAnalysis.evalTsum b f₁ = Desingularization.NonarchimedeanAnalysis.evalTsum b' f₁ := by
      intro b b' hb hb' hbb
      obtain ⟨x, hx, rfl⟩ := exists_evalPoint_eq_of_isArtinSchreierTower hT hQ hw hb
      obtain ⟨y, hy, rfl⟩ := exists_evalPoint_eq_of_isArtinSchreierTower hT hQ hw hb'
      rw [← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.evalTsum_comp hwA hx hf₁, ← Desingularization.LogResolution.FiberSystems.ArtinSchreierTower.evalTsum_comp hwA hy hf₁]
      exact hfib x y hx hy (by rw [hev x hx, hev y hy, hbb])
    have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Pi.single a π : Fin j → Q) := fun m => by
      by_cases h : m = a
      · subst h; simpa using hπ1
      · simp [h]
    have htr : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f₁ = f₁ := by
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f₁ - f₁) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hcD hf₁) hf₁
      refine sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_surjective_norm hQ.onto hb fun b hb' => ?_)
      show Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (Pi.single a π)) f₁ - f₁) = 0
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb' (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp_translateSubst hcD hf₁) hf₁, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst hcD hb' hf₁, sub_eq_zero]
      refine hf1 _ b (inOpenUnitPolydisc_single_add a hπ1 hb') hb' ?_
      rw [evalPoint_comp hA hvA (inOpenUnitPolydisc_single_add a hπ1 hb'), evalPoint_comp hA hvA hb', evalPoint_artinSchreierSubst_single_add a hπ1 hb']
    obtain ⟨f₂, hf₂, rfl⟩ := exists_eq_comp_artinSchreierSubst_of_comp_translateCoord a hπ0 hπ1 hf₁ htr
    obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hbu : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf₂
    refine ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂, hbu, ?_⟩
    have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m))) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) =
        Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂)) :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hwA hsA le_rfl zero_lt_one hbu).symm
    have e2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (v m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂)) :=
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA hvA le_rfl zero_lt_one hbu).symm
    have e3 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f₂) = f₂ := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hvA hu le_rfl zero_lt_one hf₂, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    rw [e1, e2, e3]

end
end Desingularization.LogResolution.FiberSystems.TranslateCoordinate
