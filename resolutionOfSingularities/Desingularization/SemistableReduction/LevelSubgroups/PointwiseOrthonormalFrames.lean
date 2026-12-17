import Desingularization.SemistableReduction.LevelSubgroups.FiberNorms
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {hj : j ≤ n}

structure IsPointwiseOrthonormalFrame (S : PowerSeriesModel p ι t j) (hj : j ≤ n) {r : ℕ} (h : Fin r → S.M) {r' : ℕ}
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Prop where
  bA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)
  bB : ∀ l a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (B l a)
  id : ∀ l, S.Φ (h l) = ∑ a, extendVars hj (B l a) * ∑ l', extendVars hj (A a l') * S.Φ (h l')
  on : ∀ a₀, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
    (fiberCombinationSupNorm S hj a₀ (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)

lemma exists_isPointwiseOrthonormalFrame (hA : HasAnalyticFrames S hj) {r : ℕ} (h : Fin r → S.M) :
    ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      IsPointwiseOrthonormalFrame S hj h A B := by
  obtain ⟨r', A, B, hb, hid, hon⟩ := hA r h
  exact ⟨r', A, B, ⟨fun a l => (hb a l).1, fun l a => (hb a l).2, hid, hon⟩⟩

def HasPointwiseOrthonormalFrames (S : PowerSeriesModel p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), IsPointwiseOrthonormalFrame S hj h A B

lemma hasPointwiseOrthonormalFrames_of_hasAnalyticFrames (hA : HasAnalyticFrames S hj) : HasPointwiseOrthonormalFrames S hj := fun _ h => exists_isPointwiseOrthonormalFrame hA h

noncomputable def frameTuple {r r' : ℕ} (g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => ∑ a, g a * A a l

lemma isBounded_frameTuple {r r' : ℕ} {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (hA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)) (l : Fin r) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameTuple g A l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hA a l)

lemma extendedCombination_sub {r : ℕ} (f g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    extendedCombination S hj (fun l => f l - g l) h = extendedCombination S hj f h - extendedCombination S hj g h := by
  simp only [extendedCombination, extendVars_sub, sub_mul, Finset.sum_sub_distrib]

lemma extendedCombination_linearCombination {q r : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (R : Fin q → Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    extendedCombination S hj (fun l => ∑ a, u a * R a l) h = ∑ a, extendVars hj (u a) * extendedCombination S hj (R a) h := by
  simp only [extendedCombination, extendVars_sum, extendVars_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma sum_mul_frameTuple {q r r' : ℕ} (u : Fin q → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Fin q → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    (fun l => ∑ a, u a * frameTuple (T a) A l) = frameTuple (fun b => ∑ a, u a * T a b) A := by
  funext l
  simp only [frameTuple, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma extendedCombination_eq_frameTuple {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    extendedCombination S hj f h = extendedCombination S hj (frameTuple (fun a => ∑ l, f l * B l a) A) h := by
  have e1 : extendedCombination S hj (frameTuple (fun a => ∑ l, f l * B l a) A) h =
      ∑ a, extendVars hj (∑ l, f l * B l a) * extendedCombination S hj (A a) h := extendedCombination_linearCombination _ _ h
  have e2 : extendedCombination S hj f h = ∑ l, extendVars hj (f l) * ∑ a, extendVars hj (B l a) * extendedCombination S hj (A a) h :=
    Finset.sum_congr rfl fun l _ => by rw [hF.id l]; rfl
  rw [e1, e2]
  simp only [extendVars_sum, extendVars_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma fiberNorm_frameTuple_le_iff {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    fiberCombinationSupNorm S hj x (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (frameTuple g A l)) h ≤ ρ ↔ ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (g a)‖ ≤ ρ := by
  have e : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (frameTuple g A l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.evalTsum x (g a) * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l) := by
    funext l
    rw [frameTuple, eval_sum_of_isBounded hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hg a) (hF.bA a l)]
    exact Finset.sum_congr rfl fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hg a) (hF.bA a l)
  rw [e]; exact hF.on x hx _ ρ hρ

lemma tensorSupNorm_frameTuple_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hgρ : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ ρ) :
    tensorSupNorm S hj (frameTuple g A) h ≤ ρ :=
  tensorSupNorm_le_of_fiberNorm_le honto (isBounded_frameTuple hg hF.bA) h fun x hx =>
    (fiberNorm_frameTuple_le_iff hF hg hx hρ).2 fun a => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hg a)).trans (hgρ a)

lemma supNorm_le_tensorSupNorm_frameTuple {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {g : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hg : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g a)) (a : Fin r') : Desingularization.NonarchimedeanAnalysis.supNorm (g a) ≤ tensorSupNorm S hj (frameTuple g A) h := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨x, hx, hgt⟩ := exists_mem_polydisc_supNorm_sub_lt_norm_eval honto (hg a) hε
  have h1 := (fiberNorm_frameTuple_le_iff hF hg hx (fiberNorm_nonneg x _ h)).1 le_rfl a
  have h2 := fiberNorm_eval_le_tensorSupNorm (S := S) (hj := hj) hx (isBounded_frameTuple hg hF.bA) h
  linarith

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
