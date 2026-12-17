import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.UltrametricTaylorEstimates
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockNorm
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

def basePoint {Q : Type u} [Zero Q] {n j : ℕ} (a : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

lemma basepoint_norm_lt {Q : Type u} [NormedField Q] {n j : ℕ} {a : Fin j → Q} (ha : IsInDomain a) (m : Fin n) :
    ‖basePoint (n := n) a m‖ < 1 := by
  unfold basePoint
  split_ifs
  · exact ha _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : IsInDomain a)

lemma hasBoundedCoeffs_taylor (x : L.KKj) : IsBounded (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) :=
  ⟨‖(x : E.Q)‖, fun I => by rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I⟩

noncomputable def baseMap : L.KKj →+* E'.Q where
  toFun x := evalAt (basePoint (n := n) a) (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))
  map_one' := by simp [eval_one]
  map_mul' x y := by
    simp only [map_mul]; exact eval_mul (basepoint_norm_lt ha) (hasBoundedCoeffs_taylor Y E' x) (hasBoundedCoeffs_taylor Y E' y)
  map_zero' := by simp [eval_zero]
  map_add' x y := by
    simp only [map_add]; exact eval_add (basepoint_norm_lt ha) (hasBoundedCoeffs_taylor Y E' x) (hasBoundedCoeffs_taylor Y E' y)

lemma point_eq (f : L.O) : Y.coordinate E' a f = baseMap Y E' ha ⟨L.ξ f, L.O_le f⟩ := rfl

lemma norm_constantCoeff_le (x : L.KKj) : ‖baseMap Y E' ha x‖ = ‖(x : E.Q)‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius (basepoint_norm_lt (n := n) ha)
  have hf : ∀ I, ‖coeff I (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))‖ ≤ ‖(x : E.Q)‖ := fun I => by
    rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I
  have h := TaylorPoints.norm_evalAt_sub_const_le hρ0 hρ1 hρ hf
  have hc : constantCoeff (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = E'.i (x : E.Q) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
  rw [hc] at h
  have hxpos : 0 < ‖(x : E.Q)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  have hlt : ‖baseMap Y E' ha x - E'.i (x : E.Q)‖ < ‖E'.i (x : E.Q)‖ := by
    rw [E'.iso]; exact h.trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, E'.iso] at this
  exact this

noncomputable def chartLiftValuationSubring : bounded (Fin j) P →+* L.O where
  toFun g := ⟨chartLift hj g.1, (L.O_eq _).2 (hasBoundedCoeffs_lift hj g.2)⟩
  map_one' := Subtype.ext (lift_one hj)
  map_mul' f g := Subtype.ext (lift_mul hj f.1 g.1)
  map_zero' := Subtype.ext (lift_zero hj)
  map_add' f g := Subtype.ext (lift_add hj f.1 g.1)

noncomputable def psi : bounded (Fin j) P →+* E'.Q :=
  (baseMap Y E' ha).comp ((L.ξ.codRestrict L.KKj L.O_le).comp chartLiftValuationSubring)

lemma norm_subst_eq (g : bounded (Fin j) P) : ‖psi Y E' ha g‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g.1 := by
  unfold psi
  rw [RingHom.comp_apply, norm_constantCoeff_le]
  show ‖L.ξ (chartLiftValuationSubring g)‖ = _
  rw [L.ξ_iso]
  exact supNorm_lift hj g.2

lemma eval_subst_point (f : L.O) (g : series j P) (hg : IsBounded g) (hf : (f : series n P) = chartLift hj g) :
    Y.coordinate E' a f = psi Y E' ha ⟨g, hg⟩ := by
  have hfe : f = chartLiftValuationSubring (L := L) ⟨g, hg⟩ := Subtype.ext hf
  subst hfe
  rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockFibers
