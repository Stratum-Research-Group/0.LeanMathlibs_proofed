import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AutomorphismOrbits
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma mem_disk_of_rel {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S : ChartPredatum p ι t j} {hj : j ≤ n} {κ : ExtensionKind}
    {a a' : Fin j → P} (h : IsRelated S hj κ a a') : IsInDomain a' := by
  cases κ
  · obtain ⟨h1, rfl⟩ := h; exact h1
  · exact h.1.2.1
  · exact h.2.1

lemma card_fiber {p : ℕ} (hTL : HullDynamics.towerOfExtensions.{u} p) {j : ℕ} {P' Q : Type u} [NormedField P'] [IsUltrametricDist P']
    [CharP P' p] (hP' : HullDynamics.IsMaximallyComplete P') [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    (hQac : IsAlgClosed Q) (i : P' →+* Q) (hi : HullDynamics.iso i) {r : ℕ} {W : Fin j → series j P'}
    (hW : HullDynamics.IsTower p r W) :
    (∀ z, IsInDomain z → {a | IsInDomain a ∧ ∀ m, evalAt a (map i (W m)) = z m}.encard = ((p ^ r : ℕ) : ℕ∞)) ∧
    (∀ a, IsInDomain a → IsInDomain fun m => evalAt a (map i (W m))) := by
  obtain ⟨hq, -, -, hQ'⟩ := hTL j P' hP' r W hW
  obtain ⟨-, -, heq⟩ := hQ' Q i hi
  refine ⟨heq hQac, fun a ha m => eval_mem_disk (fun I => ?_) ?_ ha⟩
  · rw [coeff_map, hi]; exact (hq.1 m).1 I
  · rw [constantCoeff_map, (hq.1 m).2, map_zero]

section
variable {k : Type u} [Field k] {p : ℕ} [CharP k p]

theorem isSeparable (hConj : StandardFormConjecture k p) (hBC : StandardBaseChange k p) (hTL : HullDynamics.towerOfExtensions.{u} p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (S : ChartPredatum p ι t j)
    (κ : ExtensionKind) (w β : Fin j → series j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : Frame k p v t s)
    (hP : LargeAction k P) (hst : IsTowerLevel S hj κ w β)
    (E : FieldExtensionData k P) (L : FieldTower S hj w E) (Y : TowerLayer L)
    (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : LargeAction k Q)
    (i : E.Q →ₐ[k] Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (g : Q ≃ₐ[k] Q) (hg : HullDynamics.iso g)
    (hgη : ∀ h, g (i (E.i (ι h))) = i (L.η h)) (η'' : K →ₐ[k] Q) (hη : ∀ h, η'' h = i (L.η h))
    (S'' : ChartPredatum p η'' t j) (hM : S''.M = Y.S.M)
    (hsub : κ ≠ .top → ∀ a a', IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (i : E.Q →+* Q) (Y.w m)) = evalAt a' (map (i : E.Q →+* Q) (Y.w m))) →
        IsRelated S'' hj κ a a')
    (a a' : Fin j → Q) (ha : IsInDomain a) (ha' : IsInDomain a') :
    (∀ m, evalAt a (map (i : E.Q →+* Q) (Y.w m)) = evalAt a' (map (i : E.Q →+* Q) (Y.w m))) ↔
      IsRelated S'' hj κ a a' := by
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace Q := completeSpace_of_sphericallyComplete hQ.sph
  have hQM : HullDynamics.IsMaximallyComplete Q := ⟨hQ.ac, hQ.sph, hQ.onto⟩
  have hPM : HullDynamics.IsMaximallyComplete P := ⟨hP.ac, hP.sph, hP.onto⟩
  have hEM : HullDynamics.IsMaximallyComplete E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  obtain ⟨r, hr⟩ := hst.tow
  let E2 : FieldExtensionData k P := { Q := Q, big := hQ, i := i.comp E.i, iso := fun x => by simp [hi, E.iso] }
  obtain ⟨S1, hS1, -⟩ := hBC K P v ι hF.vff hF.thick hv n t j S E2 hP
  obtain ⟨τ, σ, -, hσ, -, -, -, hRel⟩ := hConj K Q (E2.i.comp ι) η'' n t j hj S1 S'' g hQ hF.vff.1 hF.sep
    (hM.trans (Y.M_eq.trans hS1.1.symm)) hg (fun h => by simp [E2, hgη, hη])
  obtain ⟨hσi, hσs⟩ := aut_permutes_points hTL hQM hσ
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
    have := hg (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hσD : ∀ b, IsInDomain b → IsInDomain fun m => evalAt b (σ m) := fun b hb m =>
    eval_mem_disk (hσ.1.1 m).1 (hσ.2 m) hb
  obtain ⟨hfib0, hD0⟩ := card_fiber hTL hPM hQ.ac (E2.i : P →+* Q) (fun x => E2.iso x) hr
  have hcls1 : ∀ b, IsInDomain b → {b' | IsRelated S1 hj κ b b'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro b hb
    have : {b' | IsRelated S1 hj κ b b'} =
        {b' | IsInDomain b' ∧ ∀ m, evalAt b' (map (E2.i : P →+* Q) (w m)) = evalAt b (map (E2.i : P →+* Q) (w m))} := by
      ext b'; constructor
      · intro h; exact ⟨mem_disk_of_rel h, fun m => ((hst.sepE E2 S1 hS1 b b' hb (mem_disk_of_rel h)).2 h m).symm⟩
      · rintro ⟨hb', h⟩; exact (hst.sepE E2 S1 hS1 b b' hb hb').1 fun m => (h m).symm
    rw [this]; exact hfib0 _ (hD0 b hb)
  have hcls : ∀ a, IsInDomain a → {a' | IsRelated S'' hj κ a a'}.encard = ((p ^ r : ℕ) : ℕ∞) := by
    intro a ha
    rw [encard_orbit (IsRelated S'' hj κ) (IsRelated S1 hj κ) (fun a m => g.symm (evalAt a (σ m)))
      (fun a a' ha ha' h => hσi a a' ha ha' fun m => g.symm.injective (congrFun h m))
      (fun b hb => by
        obtain ⟨a, ha, h⟩ := hσs (fun m => g (b m)) (fun m => by rw [hg]; exact hb m)
        exact ⟨a, ha, funext fun m => by rw [h m, AlgEquiv.symm_apply_apply]⟩)
      (fun a a' ha ha' => hRel κ a a' ha ha') (fun _ _ h => mem_disk_of_rel h) (fun _ _ h => mem_disk_of_rel h) a ha]
    exact hcls1 _ (fun m => by rw [hgs]; exact hσD a ha m)
  obtain ⟨hfib, hWD⟩ := card_fiber hTL hEM hQ.ac (i : E.Q →+* Q) hi (Y.tow r hr)
  have hsub' : ∀ a a', IsInDomain a → IsInDomain a' →
      (∀ m, evalAt a (map (i : E.Q →+* Q) (Y.w m)) = evalAt a' (map (i : E.Q →+* Q) (Y.w m))) →
        IsRelated S'' hj κ a a' := by
    by_cases hκ : κ = .top
    · subst hκ
      have hone : ((p ^ r : ℕ) : ℕ∞) = 1 := by
        obtain ⟨z, hz⟩ : ∃ z : Fin j → Q, IsInDomain z := ⟨0, fun m => by simp⟩
        rw [← hcls z hz]
        have : {a' | IsRelated S'' hj .top z a'} = {z} := by
          ext a'; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun h => h.2.symm, fun h => ⟨hz, h.symm⟩⟩
        rw [this, Set.encard_singleton]
      exact hasSubst_of_eq_one _ _ hWD (fun z hz => (hfib z hz).trans hone) (fun a ha => ⟨ha, rfl⟩)
    · exact hsub hκ
  exact mem_fiber_iff_of_card _ _ (p ^ r) hWD hfib hcls hsub' a a' ha ha'

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
