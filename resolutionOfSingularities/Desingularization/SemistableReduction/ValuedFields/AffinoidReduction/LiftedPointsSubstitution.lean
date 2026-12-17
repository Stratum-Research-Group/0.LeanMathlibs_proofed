import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.DeckPoints
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HomRigidityBySupNorm
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SphericallyCompleteEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuationRingClosure
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

def baseExtension {n j : ℕ} {Q : Type u} [Zero Q] (b : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0

lemma extendByZero_castLE {n j : ℕ} (hj : j ≤ n) {Q : Type u} [Zero Q] (b : Fin j → Q) (m : Fin j) :
    baseExtension (n := n) b (Fin.castLE hj m) = b m := by
  simp [baseExtension, m.2]

lemma extendByZero_apply_of_le {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hb : ∀ m, ‖b m‖ ≤ ρ) (m : Fin n) : ‖baseExtension (n := n) b m‖ ≤ ρ := by
  unfold baseExtension
  split_ifs
  · exact hb _
  · simpa using hρ0

lemma extendByZero_apply_of_lt {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} (hb : IsInDomain b) (m : Fin n) :
    ‖baseExtension (n := n) b m‖ < 1 := by
  unfold baseExtension
  split_ifs
  · exact hb _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def LiftedPoints (L : FieldTower S₀ hj w₀ E) (g : series j P) (hg : IsBounded g) : L.O :=
  ⟨chartLift hj g, (L.O_eq _).2 (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition.hasBoundedCoeffs_lift hj hg)⟩

noncomputable def translateExtension (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) : L.O →+* series n E'.Q :=
  (MvPowerSeries.map (E'.i : E.Q →+* E'.Q)).comp (Y.tayj.comp (L.ξ.codRestrict L.KKj L.O_le))

lemma coeff_truncation_le (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (f : L.O) (I : Fin n →₀ ℕ) :
    ‖coeff I (translateExtension Y E' f)‖ ≤ ‖L.ξ f‖ := by
  simp only [translateExtension, RingHom.comp_apply, coeff_map]
  exact (E'.iso _).trans_le (Y.tayj_le _ I)

lemma truncation_const (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (f : L.O) :
    constantCoeff (translateExtension Y E' f) = E'.i (L.ξ f) := by
  simp only [translateExtension, RingHom.comp_apply, constantCoeff_map, Y.tayj_c]
  rfl

lemma hasBoundedCoeffs_truncation (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (f : L.O) : IsBounded (translateExtension Y E' f) :=
  ⟨_, coeff_truncation_le Y E' f⟩

lemma subst_eq (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (b : Fin j → E'.Q) (f : L.O) :
    Y.coordinate E' b f = evalAt (baseExtension b) (translateExtension Y E' f) := rfl

noncomputable def coordinateHom (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : IsInDomain b) :
    L.O →+* E'.Q :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.evalHom (translateExtension Y E') (hasBoundedCoeffs_truncation Y E') (baseExtension b) (extendByZero_apply_of_lt hb)

lemma substHom_apply (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : IsInDomain b)
    (f : L.O) : coordinateHom Y E' b hb f = Y.coordinate E' b f := rfl

lemma supNorm_subst_sub_le (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hb : ∀ m, ‖b m‖ ≤ ρ) (f : L.O) :
    ‖Y.coordinate E' b f - E'.i (L.ξ f)‖ ≤ ρ * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := by
  rw [subst_eq, ← truncation_const, ← L.ξ_iso]
  exact Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorPoints.norm_evalAt_sub_const_le hρ0 hρ1 (extendByZero_apply_of_le hρ0 hb) (coeff_truncation_le Y E' f)

lemma supNorm_subst_le (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : IsInDomain b) (f : L.O) :
    ‖Y.coordinate E' b f‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb
  have h1 := supNorm_subst_sub_le Y E' hρ0 hρ1 hρ f
  have h2 : ‖E'.i (L.ξ f)‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := by rw [E'.iso, L.ξ_iso]
  have hs := supNorm_nonneg (f : series n P)
  calc ‖Y.coordinate E' b f‖ = ‖(Y.coordinate E' b f - E'.i (L.ξ f)) + E'.i (L.ξ f)‖ := by rw [sub_add_cancel]
    _ ≤ max ‖Y.coordinate E' b f - E'.i (L.ξ f)‖ ‖E'.i (L.ξ f)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : series n P) := max_le (h1.trans (by nlinarith)) h2.le

lemma subst_X (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : IsInDomain b) (i : Fin n)
    (hX : (X i : series n P) ∈ L.O) :
    Y.coordinate E' b ⟨X i, hX⟩ = E'.i (L.ξ ⟨X i, hX⟩) + baseExtension b i := by
  have he : (⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ : L.KKj) = L.εj i :=
    Subtype.ext (L.εj_eq i ⟨X i, hX⟩ rfl).symm
  have hT : translateExtension Y E' ⟨X i, hX⟩ = C (E'.i (L.ξ ⟨X i, hX⟩)) + X i := by
    simp only [translateExtension, RingHom.comp_apply]
    rw [show L.ξ.codRestrict L.KKj L.O_le ⟨X i, hX⟩ = ⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ from rfl, he,
      Y.tayj_ε, map_add, map_C, map_X, ← L.εj_eq i ⟨X i, hX⟩ rfl]
    rfl
  rw [subst_eq, hT, eval_add (extendByZero_apply_of_lt hb) (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), eval_C, eval_X]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckPoints
