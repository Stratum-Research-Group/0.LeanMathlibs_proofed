import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.InfiniteResidueField
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {p : ℕ}
  [hp : Fact p.Prime] [CharP Q p]

lemma tower_surjective (hT : towerOfExtensions.{u} p) (hQ : IsMaximallyComplete Q) {r : ℕ} {w : Fin j → series j Q}
    (hw : IsTower p r w) {z : Fin j → Q} (hz : IsInDomain z) : ∃ x, IsInDomain x ∧ eval w x = z := by
  have h := (hT j Q hQ r w hw).2.2.2 Q (RingHom.id Q) (fun x => rfl)
  have h2 := h.2.2 hQ.ac z hz
  have hne : Set.Nonempty {a | IsInDomain a ∧ ∀ m, evalAt a (map (RingHom.id Q) (w m)) = z m} := by
    rw [← Set.encard_pos, h2]
    exact_mod_cast pow_pos hp.out.pos r
  obtain ⟨x, hx, hx2⟩ := hne
  refine ⟨x, hx, funext fun m => ?_⟩
  simpa [map_id, eval] using hx2 m

lemma initialTerm_single_add (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : IsInDomain b) :
    IsInDomain fun m => (Pi.single a π : Fin j → Q) m + b m := fun m => by
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (hb m))
  by_cases h : m = a
  · subst h; simpa using hπ
  · simp [h]

lemma eval_specialize_translate (a : Fin j) {π : Q} (hπ : ‖π‖ < 1) {b : Fin j → Q} (hb : IsInDomain b) :
    eval (artinSchreier p a π) (fun m => (Pi.single a π : Fin j → Q) m + b m) = eval (artinSchreier p a π) b := by
  rw [eval_rootSet a π (initialTerm_single_add a hπ hb), eval_rootSet a π hb]
  funext m
  by_cases h : m = a
  · subst h
    simp only [if_pos, Pi.single_eq_same]
    rw [add_pow_char]
    have := pow_sub_one_mul hp.out.ne_zero π
    linear_combination (-1 : Q) * this
  · simp [h]

theorem isUnit_of_tower (hT : towerOfExtensions.{u} p) (hQ : IsMaximallyComplete Q) {r : ℕ} {w : Fin j → series j Q}
    (hw : IsTower p r w) : ∀ f : series j Q, IsBounded f →
      (∀ x y, IsInDomain x → IsInDomain y → eval w x = eval w y → evalAt x f = evalAt y f) →
      ∃ g, IsBounded g ∧ f = comparison w g := by
  haveI : Infinite (IsLocalRing.ResidueField (stalk Q)) := by
    haveI := hQ.ac; exact infinite_residueField_of_isAlgClosed
  induction hw with
  | base v hv =>
    intro f hf _
    obtain ⟨u, hu, h1, _⟩ := automorphism_inv hv
    refine ⟨comparison u f, hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩
    rw [comp_comp (isAdmissible_automorphism hv) hu le_rfl zero_lt_one hf, funext h1, comp_X_eq_self]
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro f hf hfib
    have hwA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 w := isAdmissible_of_tower hw
    have hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ1.le
    have hvA := isAdmissible_automorphism hv
    have hsA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 (fun m => comparison (artinSchreier p a π) (v m)) := Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData.isAdmissible_comp hA hvA
    have hw' : (fun m => subst w (subst (artinSchreier p a π) (v m) : series j Q)) =
        fun m => comparison w (comparison (artinSchreier p a π) (v m)) := by
      funext m; rw [subst_eq_compose hA, subst_eq_compose hwA]
    rw [hw'] at hfib ⊢
    have hev : ∀ x, IsInDomain x → eval (fun m => comparison w (comparison (artinSchreier p a π) (v m))) x =
        eval (fun m => comparison (artinSchreier p a π) (v m)) (eval w x) := fun x hx => eval_comp hwA hsA hx
    obtain ⟨f₁, hf₁, rfl⟩ := ih f hf fun x y hx hy hxy =>
      hfib x y hx hy (by rw [hev x hx, hev y hy, hxy])
    have hf1 : ∀ b b', IsInDomain b → IsInDomain b' → eval (fun m => comparison (artinSchreier p a π) (v m)) b =
        eval (fun m => comparison (artinSchreier p a π) (v m)) b' → evalAt b f₁ = evalAt b' f₁ := by
      intro b b' hb hb' hbb
      obtain ⟨x, hx, rfl⟩ := tower_surjective hT hQ hw hb
      obtain ⟨y, hy, rfl⟩ := tower_surjective hT hQ hw hb'
      rw [← eval_compose_zero hwA hx hf₁, ← eval_compose_zero hwA hy hf₁]
      exact hfib x y hx hy (by rw [hev x hx, hev y hy, hbb])
    have hcD : IsInDomain (Pi.single a π : Fin j → Q) := fun m => by
      by_cases h : m = a
      · subst h; simpa using hπ1
      · simp [h]
    have htr : comparison (trace a π) f₁ = f₁ := by
      have hb : IsBounded (comparison (trace a π) f₁ - f₁) := hasBoundedCoeffs_sub (isBounded_recenter hcD hf₁) hf₁
      refine sub_eq_zero.1 (eq_zero_of_forall_evalAt_eq_zero hQ.onto hb fun b hb' => ?_)
      show evalAt b (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (Pi.single a π)) f₁ - f₁) = 0
      rw [eval_sub hb' (isBounded_recenter hcD hf₁) hf₁, evalAt_recenter hcD hb' hf₁, sub_eq_zero]
      refine hf1 _ b (initialTerm_single_add a hπ1 hb') hb' ?_
      rw [eval_comp hA hvA (initialTerm_single_add a hπ1 hb'), eval_comp hA hvA hb', eval_specialize_translate a hπ1 hb']
    obtain ⟨f₂, hf₂, rfl⟩ := specialize_div a hπ0 hπ1 hf₁ htr
    obtain ⟨u, hu, h1, _⟩ := automorphism_inv hv
    have hbu : IsBounded (comparison u f₂) := hasBoundedCoeffs_comp hu le_rfl zero_le_one hf₂
    refine ⟨comparison u f₂, hbu, ?_⟩
    have e1 : comparison (fun m => comparison w (comparison (artinSchreier p a π) (v m))) (comparison u f₂) =
        comparison w (comparison (fun m => comparison (artinSchreier p a π) (v m)) (comparison u f₂)) :=
      (comp_comp hwA hsA le_rfl zero_lt_one hbu).symm
    have e2 : comparison (fun m => comparison (artinSchreier p a π) (v m)) (comparison u f₂) = comparison (artinSchreier p a π) (comparison v (comparison u f₂)) :=
      (comp_comp hA hvA le_rfl zero_lt_one hbu).symm
    have e3 : comparison v (comparison u f₂) = f₂ := by
      rw [comp_comp hvA hu le_rfl zero_lt_one hf₂, funext h1, comp_X_eq_self]
    rw [e1, e2, e3]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance
