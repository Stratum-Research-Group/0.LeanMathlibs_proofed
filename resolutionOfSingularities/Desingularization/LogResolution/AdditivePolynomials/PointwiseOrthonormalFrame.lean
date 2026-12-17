import Desingularization.LogResolution.AdditivePolynomials.BlockNormTensorNorm
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

structure IsPointwiseOrthonormalFrame (S : TangentModelData p ι t j) (hj : j ≤ n) {r : ℕ} (h : Fin r → S.M) {r' : ℕ}
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop where
  bA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)
  bB : ∀ l a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B l a)
  id : ∀ l, S.Φ (h l) = ∑ a, baseToAll hj (B l a) * ∑ l', baseToAll hj (A a l') * S.Φ (h l')
  on : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
    (blockNorm S hj a₀ (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)

lemma exists_isPointwiseOrthonormalFrame (hA : HasAnalyticFrames S hj) {r : ℕ} (h : Fin r → S.M) :
    ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      IsPointwiseOrthonormalFrame S hj h A B := by
  obtain ⟨r', A, B, hb, hid, hon⟩ := hA r h
  exact ⟨r', A, B, ⟨fun a l => (hb a l).1, fun l a => (hb a l).2, hid, hon⟩⟩

def HasPointwiseOrthonormalFrames (S : TangentModelData p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), IsPointwiseOrthonormalFrame S hj h A B

lemma hasPointwiseOrthonormalFrames_of_hasAnalyticFrames (hA : HasAnalyticFrames S hj) : HasPointwiseOrthonormalFrames S hj := fun _ h => exists_isPointwiseOrthonormalFrame hA h

noncomputable def tupleOfFrameCoords {r r' : ℕ} (g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => ∑ a, g a * A a l

lemma hasBoundedCoeffs_tupleOfFrameCoords {r r' : ℕ} {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (hA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)) (l : Fin r) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (tupleOfFrameCoords g A l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hA a l)

lemma liftCombination_sub {r : ℕ} (f g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S hj (fun l => f l - g l) h = liftCombination S hj f h - liftCombination S hj g h := by
  simp only [liftCombination, baseToAll_sub, sub_mul, Finset.sum_sub_distrib]

lemma liftCombination_sum_mul {q r : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (R : Fin q → Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S hj (fun l => ∑ a, u a * R a l) h = ∑ a, baseToAll hj (u a) * liftCombination S hj (R a) h := by
  simp only [liftCombination, baseToAll_sum, baseToAll_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma sum_mul_tupleOfFrameCoords {q r r' : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Fin q → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    (fun l => ∑ a, u a * tupleOfFrameCoords (T a) A l) = tupleOfFrameCoords (fun b => ∑ a, u a * T a b) A := by
  funext l
  simp only [tupleOfFrameCoords, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma liftCombination_eq_tupleOfFrameCoords {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    liftCombination S hj f h = liftCombination S hj (tupleOfFrameCoords (fun a => ∑ l, f l * B l a) A) h := by
  have e1 : liftCombination S hj (tupleOfFrameCoords (fun a => ∑ l, f l * B l a) A) h =
      ∑ a, baseToAll hj (∑ l, f l * B l a) * liftCombination S hj (A a) h := liftCombination_sum_mul _ _ h
  have e2 : liftCombination S hj f h = ∑ l, baseToAll hj (f l) * ∑ a, baseToAll hj (B l a) * liftCombination S hj (A a) h :=
    Finset.sum_congr rfl fun l _ => by rw [hF.id l]; rfl
  rw [e1, e2]
  simp only [baseToAll_sum, baseToAll_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma blockNorm_tupleOfFrameCoords_le_iff {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    blockNorm S hj x (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords g A l)) h ≤ ρ ↔ ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (g a)‖ ≤ ρ := by
  have e : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords g A l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.evalTsum x (g a) * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l) := by
    funext l
    rw [tupleOfFrameCoords, evalTsum_sum hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hF.bA a l)]
    exact Finset.sum_congr rfl fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hg a) (hF.bA a l)
  rw [e]; exact hF.on x hx _ ρ hρ

lemma tensorNorm_tupleOfFrameCoords_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hgρ : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ ρ) :
    tensorNorm S hj (tupleOfFrameCoords g A) h ≤ ρ :=
  tensorNorm_le_of_blockNorm_le honto (hasBoundedCoeffs_tupleOfFrameCoords hg hF.bA) h fun x hx =>
    (blockNorm_tupleOfFrameCoords_le_iff hF hg hx hρ).2 fun a => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hg a)).trans (hgρ a)

lemma supNorm_le_tensorNorm_tupleOfFrameCoords {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (a : Fin r') : Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ tensorNorm S hj (tupleOfFrameCoords g A) h := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨x, hx, hgt⟩ := exists_supNorm_sub_lt_norm_evalTsum honto (hg a) hε
  have h1 := (blockNorm_tupleOfFrameCoords_le_iff hF hg hx (blockNorm_nonneg x _ h)).1 le_rfl a
  have h2 := blockNorm_evalTsum_le_tensorNorm (S := S) (hj := hj) hx (hasBoundedCoeffs_tupleOfFrameCoords hg hF.bA) h
  linarith

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
