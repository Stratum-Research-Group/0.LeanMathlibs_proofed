import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DeckPointDepth
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

theorem subst_comp [Fact p.Prime] [CharP P p] (hroot : ∀ x : P, ∃ y, y ^ p = x) (Y : TowerLayer L) (E' : FieldExtensionData k E.Q)
    [CompleteSpace E'.Q] [CharP E'.Q p] {a : Fin j → E'.Q} (ha : IsInDomain a) {δ : Fin j → series j P} {ρ : ℝ}
    (hAdm : IsAdmissible ρ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hd : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ d) (hδb : ∀ m, IsBounded (δ m)) (haδ : IsInDomain (deckPoint Y E' a δ hδb))
    (g : series j P) (hg : IsBounded g) :
    Y.coordinate E' a (LiftedPoints L (comparison δ g) (hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg)) = Y.coordinate E' (deckPoint Y E' a δ hδb) (LiftedPoints L g hg) := by
  obtain ⟨ρa, ha0, ha1, hra⟩ := exists_radius ha
  obtain ⟨ρ2, h20, h21, hr2⟩ := exists_radius haδ
  set aδ := deckPoint Y E' a δ hδb with haδdef
  let UpH : bounded (Fin j) P →+* L.O := RingHom.codRestrict
    (((Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.liftHom hj : series j P →ₐ[P] series n P) : series j P →+* series n P).comp
      ((bounded (Fin j) P).val : bounded (Fin j) P →+* series j P)) L.O
    (fun g => (L.O_eq _).2 (by
      show IsBounded (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.liftHom hj (g : series j P))
      rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.liftHom_apply]; exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.hasBoundedCoeffs_lift hj g.2))
  have hUpH : ∀ g : bounded (Fin j) P, UpH g = LiftedPoints L g g.2 := fun g =>
    Subtype.ext (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.liftHom_apply hj _)
  let CmpH : bounded (Fin j) P →+* bounded (Fin j) P := RingHom.codRestrict
    ((comparisonHom hAdm hρ0 hρ1 : bounded (Fin j) P →ₐ[P] series j P) : bounded (Fin j) P →+* series j P) (bounded (Fin j) P)
    (fun g => hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)
  let φ1 := (coordinateHom Y E' a ha).comp (UpH.comp CmpH)
  let φ2 := (coordinateHom Y E' aδ haδ).comp UpH
  have hφ1 : ∀ g : bounded (Fin j) P,
      φ1 g = Y.coordinate E' a (LiftedPoints L (comparison δ g) (hasBoundedCoeffs_comp hAdm hρ0 hρ1.le g.2)) := fun g => by
    simp only [φ1, RingHom.comp_apply, substHom_apply, hUpH]; rfl
  have hφ2 : ∀ g : bounded (Fin j) P, φ2 g = Y.coordinate E' aδ (LiftedPoints L g g.2) := fun g => by
    simp only [φ2, RingHom.comp_apply, substHom_apply, hUpH]
  set c := max (max ρa d) ρ2
  have hc0 : 0 ≤ c := le_max_of_le_right h20
  have hc1 : c < 1 := max_lt (max_lt ha1 hd1) h21
  have heq : φ1 = φ2 := by
    refine Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints.hom_eq_of_norm_sub_lt hroot (bounded (Fin j) P) (fun f => Iff.rfl) φ1 φ2 ?_ ?_ hc0 hc1 ?_
    · intro g
      rw [hφ1]
      refine (supNorm_subst_le Y E' ha _).trans ?_
      rw [supNorm_lift]; exact supNorm_comp_le hAdm hρ0 hρ1.le g.2
    · intro m hm
      rw [hφ1, hφ2]
      have hXO : (X (Fin.castLE hj m) : series n P) ∈ L.O := (L.O_eq _).2 (hasBoundedCoeffs_X _)
      have hUX : (LiftedPoints L (X m) hm : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ :=
        Subtype.ext (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.lift_X hj m)
      have hUd : (LiftedPoints L (comparison δ (X m)) (hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hm) : L.O) = LiftedPoints L (δ m) (hδb m) :=
        Subtype.ext (by simp only [LiftedPoints]; rw [comp_X])
      rw [hUd, hUX, subst_X Y E' haδ _ hXO, extendByZero_castLE]
      simp only [haδdef, deckPoint]
      rw [show (LiftedPoints L (X m) (hasBoundedCoeffs_X m) : L.O) = ⟨X (Fin.castLE hj m), hXO⟩ from hUX]
      ring
    · intro g
      rw [hφ1, hφ2]
      have hg2 : IsBounded (g : series j P) := g.2
      have hcg := hasBoundedCoeffs_comp hAdm hρ0 hρ1.le hg2
      have e : Y.coordinate E' a (LiftedPoints L (comparison δ g) hcg) - Y.coordinate E' aδ (LiftedPoints L g hg2) =
          (Y.coordinate E' a (LiftedPoints L (comparison δ g) hcg) - E'.i (L.ξ (LiftedPoints L (comparison δ g) hcg))) +
            E'.i (L.ξ (LiftedPoints L (comparison δ g - g) (hasBoundedCoeffs_sub hcg hg2))) -
            (Y.coordinate E' aδ (LiftedPoints L g hg2) - E'.i (L.ξ (LiftedPoints L g hg2))) := by
        rw [lift_sub _ _ hcg hg2, map_sub, map_sub]; ring
      rw [e]
      have hs := supNorm_nonneg (g : series j P)
      refine norm_add_add_le ?_ ?_ ?_
      · refine (supNorm_subst_sub_le Y E' ha0 ha1 hra _).trans ?_
        rw [supNorm_lift]
        exact mul_le_mul (le_max_of_le_left (le_max_left _ _)) (supNorm_comp_le hAdm hρ0 hρ1.le hg2)
          (supNorm_nonneg _) hc0
      · rw [E'.iso, L.ξ_iso, supNorm_lift]
        refine (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.supNorm_comp_sub_le hρ0 hρ1 hd0 hAdm hd hg2).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hs
      · refine (supNorm_subst_sub_le Y E' h20 h21 hr2 _).trans ?_
        rw [supNorm_lift]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hs
  have key := RingHom.congr_fun heq ⟨g, hg⟩
  rw [hφ1, hφ2] at key
  exact key

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
