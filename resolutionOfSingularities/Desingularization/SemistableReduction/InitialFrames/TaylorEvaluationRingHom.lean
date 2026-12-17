import Desingularization.SemistableReduction.InitialFrames.NormEquivalenceTransfer
import Desingularization.SemistableReduction.LevelSubgroups.FiberNorms
import Desingularization.SemistableReduction.OrthonormalFrames.PowerSeriesEvaluation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

def extendByZero {Q : Type u} [Zero Q] {n j : ℕ} (a : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0

lemma norm_extendByZero_lt_one {Q : Type u} [NormedField Q] {n j : ℕ} {a : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (m : Fin n) :
    ‖extendByZero (n := n) a m‖ < 1 := by
  unfold extendByZero
  split_ifs
  · exact ha _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q]
  {a : Fin j → E'.Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)

lemma isBdd_map_coordTaylor (x : L.KKj) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) :=
  ⟨‖(x : E.Q)‖, fun I => by rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I⟩

noncomputable def evalTaylorAtRingHom : L.KKj →+* E'.Q where
  toFun x := Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero (n := n) a) (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))
  map_one' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' x y := by
    simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul (norm_extendByZero_lt_one ha) (isBdd_map_coordTaylor Y E' x) (isBdd_map_coordTaylor Y E' y)
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' x y := by
    simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one ha) (isBdd_map_coordTaylor Y E' x) (isBdd_map_coordTaylor Y E' y)

lemma taylorPoint_eq_evalTaylorAtRingHom (f : L.O) : Y.taylorPoint E' a f = evalTaylorAtRingHom Y E' ha ⟨L.ξ f, L.O_le f⟩ := rfl

lemma norm_evalTaylorAtRingHom (x : L.KKj) : ‖evalTaylorAtRingHom Y E' ha x‖ = ‖(x : E.Q)‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_extendByZero_lt_one (n := n) ha)
  have hf : ∀ I, ‖coeff I (map (E'.i : E.Q →+* E'.Q) (Y.tayj x))‖ ≤ ‖(x : E.Q)‖ := fun I => by
    rw [coeff_map]; erw [E'.iso]; exact Y.tayj_le x I
  have h := RestrictedSeries.norm_evalAt_sub_constantCoeff_le hρ0 hρ1 hρ hf
  have hc : constantCoeff (map (E'.i : E.Q →+* E'.Q) (Y.tayj x)) = E'.i (x : E.Q) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
  rw [hc] at h
  have hxpos : 0 < ‖(x : E.Q)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
  have hlt : ‖evalTaylorAtRingHom Y E' ha x - E'.i (x : E.Q)‖ < ‖E'.i (x : E.Q)‖ := by
    rw [E'.iso]; exact h.trans_lt (by nlinarith)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, E'.iso] at this
  exact this

noncomputable def extendVarsRingHom : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* L.O where
  toFun g := ⟨extendVars hj g.1, (L.O_eq _).2 (isBdd_extendVars hj g.2)⟩
  map_one' := Subtype.ext (extendVars_one hj)
  map_mul' f g := Subtype.ext (extendVars_mul hj f.1 g.1)
  map_zero' := Subtype.ext (extendVars_zero hj)
  map_add' f g := Subtype.ext (extendVars_add hj f.1 g.1)

noncomputable def evalExtendVarsRingHom : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* E'.Q :=
  (evalTaylorAtRingHom Y E' ha).comp ((L.ξ.codRestrict L.KKj L.O_le).comp extendVarsRingHom)

lemma norm_evalExtendVarsRingHom (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : ‖evalExtendVarsRingHom Y E' ha g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  unfold evalExtendVarsRingHom
  rw [RingHom.comp_apply, norm_evalTaylorAtRingHom]
  show ‖L.ξ (extendVarsRingHom g)‖ = _
  rw [L.ξ_iso]
  exact supN_extendVars hj g.2

lemma taylorPoint_eq_evalExtendVarsRingHom (f : L.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = extendVars hj g) :
    Y.taylorPoint E' a f = evalExtendVarsRingHom Y E' ha ⟨g, hg⟩ := by
  have hfe : f = extendVarsRingHom (L := L) ⟨g, hg⟩ := Subtype.ext hf
  subst hfe
  rfl

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
