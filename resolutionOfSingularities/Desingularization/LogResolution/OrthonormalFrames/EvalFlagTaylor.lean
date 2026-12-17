import Desingularization.LogResolution.OrthonormalFrames.SupNormTransfer
import Desingularization.LogResolution.AdditivePolynomials.BlockNormTensorNorm
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

def basePoint {Q : Type u} [Zero Q] {n j : ℕ} (a : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

lemma norm_basePoint_lt_one {Q : Type u} [NormedField Q] {n j : ℕ} {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin n) :
    ‖basePoint (n := n) a m‖ < 1 := by
  unfold basePoint
  split_ifs
  · exact ha _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

lemma hasBoundedCoeffs_map_flagTaylor (x : L.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) :=
  ⟨‖(x : E.Q)‖, fun I => by rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I⟩

noncomputable def evalFlagTaylorAt : L.KKj →+* E'.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (basePoint (n := n) a) (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_basePoint_lt_one ha) (hasBoundedCoeffs_map_flagTaylor Y E' x) (hasBoundedCoeffs_map_flagTaylor Y E' y)

lemma taylorPoint_eq_evalFlagTaylorAt (f : L.O) : Y.taylorPoint E' a f = evalFlagTaylorAt Y E' ha ⟨L.ξ f, L.O_le f⟩ := rfl

lemma norm_evalFlagTaylorAt (x : L.KKj) : ‖evalFlagTaylorAt Y E' ha x‖ = ‖(x : E.Q)‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_basePoint_lt_one (n := n) ha)
  have hf : ∀ I, ‖coeff I (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))‖ ≤ ‖(x : E.Q)‖ := fun I => by
    rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I
  have h := RestrictTaylor.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ hf
  have hc : constantCoeff (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = E'.i (x : E.Q) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
  rw [hc] at h
  have hxpos : 0 < ‖(x : E.Q)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  have hlt : ‖evalFlagTaylorAt Y E' ha x - E'.i (x : E.Q)‖ < ‖E'.i (x : E.Q)‖ := by
    rw [E'.iso]; exact h.trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, E'.iso] at this
  exact this

noncomputable def baseToAllBounded : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O where
  toFun g := ⟨baseToAll hj g.1, (L.O_eq _).2 (hasBoundedCoeffs_baseToAll hj g.2)⟩
  map_one' := Subtype.ext (baseToAll_one hj)
  map_mul' f g := Subtype.ext (baseToAll_mul hj f.1 g.1)
  map_zero' := Subtype.ext (baseToAll_zero hj)
  map_add' f g := Subtype.ext (baseToAll_add hj f.1 g.1)

noncomputable def evalFlagTaylorBaseToAll : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E'.Q :=
  (evalFlagTaylorAt Y E' ha).comp ((L.ξ.codRestrict L.KKj L.O_le).comp baseToAllBounded)

lemma norm_evalFlagTaylorBaseToAll (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖evalFlagTaylorBaseToAll Y E' ha g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  unfold evalFlagTaylorBaseToAll
  rw [RingHom.comp_apply, norm_evalFlagTaylorAt]
  show ‖L.ξ (baseToAllBounded g)‖ = _
  rw [L.ξ_iso]
  exact supNorm_baseToAll hj g.2

lemma taylorPoint_eq_evalFlagTaylorBaseToAll (f : L.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g) :
    Y.taylorPoint E' a f = evalFlagTaylorBaseToAll Y E' ha ⟨g, hg⟩ := by
  have hfe : f = baseToAllBounded (L := L) ⟨g, hg⟩ := Subtype.ext hf
  subst hfe
  rfl

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
