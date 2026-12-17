import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointTransfer
import Desingularization.LogResolution.OrthonormalFrames.RingHomRigidity
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointEvaluation
import Desingularization.LogResolution.AdditivePolynomials.ClosePair
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def extendByZero {n j : ℕ} {Q : Type u} [Zero Q] (b : Fin j → Q) : Fin n → Q :=
  fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0

lemma extendByZero_castLE {n j : ℕ} (hj : j ≤ n) {Q : Type u} [Zero Q] (b : Fin j → Q) (m : Fin j) :
    extendByZero (n := n) b (Fin.castLE hj m) = b m := by
  simp [extendByZero, m.2]

lemma norm_extendByZero_le {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hb : ∀ m, ‖b m‖ ≤ ρ) (m : Fin n) : ‖extendByZero (n := n) b m‖ ≤ ρ := by
  unfold extendByZero
  split_ifs
  · exact hb _
  · simpa using hρ0

lemma norm_extendByZero_lt_one {n j : ℕ} {Q : Type u} [NormedField Q] {b : Fin j → Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (m : Fin n) :
    ‖extendByZero (n := n) b m‖ < 1 := by
  unfold extendByZero
  split_ifs
  · exact hb _
  · simp

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def baseToAllBounded (L : FieldTower S₀ hj w₀ E) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : L.O :=
  ⟨baseToAll hj g, (L.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition.hasBoundedCoeffs_baseToAll hj hg)⟩

noncomputable def taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) : L.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E'.Q :=
  (MvPowerSeries.map (E'.i : E.Q →+* E'.Q)).comp (Y.tayj.comp (L.ξ.codRestrict L.KKj L.O_le))

lemma norm_coeff_taylorExtension_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) (I : Fin n →₀ ℕ) :
    ‖coeff I (taylorExtension Y E' f)‖ ≤ ‖L.ξ f‖ := by
  simp only [taylorExtension, RingHom.comp_apply, coeff_map]
  exact (E'.iso _).trans_le (Y.tayj_le _ I)

lemma constantCoeff_taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) :
    constantCoeff (taylorExtension Y E' f) = E'.i (L.ξ f) := by
  simp only [taylorExtension, RingHom.comp_apply, constantCoeff_map, Y.tayj_c]
  rfl

lemma hasBoundedCoeffs_taylorExtension (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (f : L.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (taylorExtension Y E' f) := ⟨_, norm_coeff_taylorExtension_le Y E' f⟩

lemma taylorPoint_eq_evalTsum (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) (b : Fin j → E'.Q) (f : L.O) :
    Y.taylorPoint E' b f = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero b) (taylorExtension Y E' f) := rfl

noncomputable def taylorPointHom (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    L.O →+* E'.Q :=
  Desingularization.LogResolution.DeckTransformations.RestrictTaylor.evalRingHom (taylorExtension Y E') (hasBoundedCoeffs_taylorExtension Y E') (extendByZero b) (norm_extendByZero_lt_one hb)

lemma taylorPointHom_apply (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] (b : Fin j → E'.Q) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b)
    (f : L.O) : taylorPointHom Y E' b hb f = Y.taylorPoint E' b f := rfl

lemma norm_taylorPoint_sub_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hb : ∀ m, ‖b m‖ ≤ ρ) (f : L.O) :
    ‖Y.taylorPoint E' b f - E'.i (L.ξ f)‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  rw [taylorPoint_eq_evalTsum, ← constantCoeff_taylorExtension, ← L.ξ_iso]
  exact Desingularization.LogResolution.DeckTransformations.RestrictTaylor.norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 (norm_extendByZero_le hρ0 hb) (norm_coeff_taylorExtension_le Y E' f)

lemma norm_taylorPoint_le (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (f : L.O) :
    ‖Y.taylorPoint E' b f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have h1 := norm_taylorPoint_sub_le Y E' hρ0 hρ1 hρ f
  have h2 : ‖E'.i (L.ξ f)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by rw [E'.iso, L.ξ_iso]
  have hs := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
  calc ‖Y.taylorPoint E' b f‖ = ‖(Y.taylorPoint E' b f - E'.i (L.ξ f)) + E'.i (L.ξ f)‖ := by rw [sub_add_cancel]
    _ ≤ max ‖Y.taylorPoint E' b f - E'.i (L.ξ f)‖ ‖E'.i (L.ξ f)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := max_le (h1.trans (by nlinarith)) h2.le

lemma taylorPoint_X (Y : TaylorData L) (E' : BigIsometricExtension k E.Q) [CompleteSpace E'.Q] {b : Fin j → E'.Q} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) (i : Fin n)
    (hX : (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ∈ L.O) :
    Y.taylorPoint E' b ⟨X i, hX⟩ = E'.i (L.ξ ⟨X i, hX⟩) + extendByZero b i := by
  have he : (⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ : L.KKj) = L.εj i :=
    Subtype.ext (L.εj_eq i ⟨X i, hX⟩ rfl).symm
  have hT : taylorExtension Y E' ⟨X i, hX⟩ = C (E'.i (L.ξ ⟨X i, hX⟩)) + X i := by
    simp only [taylorExtension, RingHom.comp_apply]
    rw [show L.ξ.codRestrict L.KKj L.O_le ⟨X i, hX⟩ = ⟨L.ξ ⟨X i, hX⟩, L.O_le _⟩ from rfl, he,
      Y.tayj_ε, map_add, map_C, map_X, ← L.εj_eq i ⟨X i, hX⟩ rfl]
    rfl
  rw [taylorPoint_eq_evalTsum, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add (norm_extendByZero_lt_one hb) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints
