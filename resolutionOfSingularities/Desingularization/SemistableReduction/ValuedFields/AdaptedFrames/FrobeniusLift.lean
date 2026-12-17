import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockNorm
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

structure FrobeniusLift (S : ChartPredatum p ι t j) (hj : j ≤ n) {r : ℕ} (h : Fin r → S.M) {r' : ℕ}
    (A : Matrix (Fin r') (Fin r) (series j P)) (B : Matrix (Fin r) (Fin r') (series j P)) : Prop where
  bA : ∀ a l, IsBounded (A a l)
  bB : ∀ l a, IsBounded (B l a)
  id : ∀ l, S.Φ (h l) = ∑ a, chartLift hj (B l a) * ∑ l', chartLift hj (A a l') * S.Φ (h l')
  on : ∀ a₀, IsInDomain a₀ → ∀ (c : Fin r' → P) (ρ : ℝ), 0 ≤ ρ →
    (blockBound S hj a₀ (fun l => ∑ a, c a * evalAt a₀ (A a l)) h ≤ ρ ↔ ∀ a, ‖c a‖ ≤ ρ)

lemma isAdmissibleFrame_of (hA : analyticFrame S hj) {r : ℕ} (h : Fin r → S.M) :
    ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (series j P)) (B : Matrix (Fin r) (Fin r') (series j P)),
      FrobeniusLift S hj h A B := by
  obtain ⟨r', A, B, hb, hid, hon⟩ := hA r h
  exact ⟨r', A, B, ⟨fun a l => (hb a l).1, fun l a => (hb a l).2, hid, hon⟩⟩

def HasFrobeniusLift (S : ChartPredatum p ι t j) (hj : j ≤ n) : Prop :=
  ∀ (r : ℕ) (h : Fin r → S.M), ∃ (r' : ℕ) (A : Matrix (Fin r') (Fin r) (series j P))
    (B : Matrix (Fin r) (Fin r') (series j P)), FrobeniusLift S hj h A B

lemma hasFrame_of (hA : analyticFrame S hj) : HasFrobeniusLift S hj := fun _ h => isAdmissibleFrame_of hA h

noncomputable def groupAction {r r' : ℕ} (g : Fin r' → series j P) (A : Matrix (Fin r') (Fin r) (series j P)) : Fin r → series j P :=
  fun l => ∑ a, g a * A a l

lemma hasBoundedCoeffs_generator {r r' : ℕ} {g : Fin r' → series j P} {A : Matrix (Fin r') (Fin r) (series j P)}
    (hg : ∀ a, IsBounded (g a)) (hA : ∀ a l, IsBounded (A a l)) (l : Fin r) : IsBounded (groupAction g A l) :=
  SeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => SeriesComposition.hasBoundedCoeffs_mul (hg a) (hA a l)

lemma sub_mem_elements {r : ℕ} (f g : Fin r → series j P) (h : Fin r → S.M) :
    Element S hj (fun l => f l - g l) h = Element S hj f h - Element S hj g h := by
  simp only [Element, lift_sub, sub_mul, Finset.sum_sub_distrib]

lemma element_linearCombination {q r : ℕ} (u : Fin q → series j P) (R : Fin q → Fin r → series j P) (h : Fin r → S.M) :
    Element S hj (fun l => ∑ a, u a * R a l) h = ∑ a, chartLift hj (u a) * Element S hj (R a) h := by
  simp only [Element, lift_sum, lift_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma generator_linearCombination {q r r' : ℕ} (u : Fin q → series j P) (T : Fin q → Fin r' → series j P)
    (A : Matrix (Fin r') (Fin r) (series j P)) :
    (fun l => ∑ a, u a * groupAction (T a) A l) = groupAction (fun b => ∑ a, u a * T a b) A := by
  funext l
  simp only [groupAction, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma mem_frame {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) (f : Fin r → series j P) :
    Element S hj f h = Element S hj (groupAction (fun a => ∑ l, f l * B l a) A) h := by
  have e1 : Element S hj (groupAction (fun a => ∑ l, f l * B l a) A) h =
      ∑ a, chartLift hj (∑ l, f l * B l a) * Element S hj (A a) h := element_linearCombination _ _ h
  have e2 : Element S hj f h = ∑ l, chartLift hj (f l) * ∑ a, chartLift hj (B l a) * Element S hj (A a) h :=
    Finset.sum_congr rfl fun l _ => by rw [hF.id l]; rfl
  rw [e1, e2]
  simp only [lift_sum, lift_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

omit honto [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] in
lemma blockNorm_generator {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {g : Fin r' → series j P}
    (hg : ∀ a, IsBounded (g a)) {x : Fin j → P} (hx : IsInDomain x) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    blockBound S hj x (fun l => evalAt x (groupAction g A l)) h ≤ ρ ↔ ∀ a, ‖evalAt x (g a)‖ ≤ ρ := by
  have e : (fun l => evalAt x (groupAction g A l)) = fun l => ∑ a, evalAt x (g a) * evalAt x (A a l) := by
    funext l
    rw [groupAction, eval_sum hx _ _ fun a => SeriesComposition.hasBoundedCoeffs_mul (hg a) (hF.bA a l)]
    exact Finset.sum_congr rfl fun a _ => SeriesComposition.eval_mul hx (hg a) (hF.bA a l)
  rw [e]; exact hF.on x hx _ ρ hρ

lemma weight_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {g : Fin r' → series j P}
    (hg : ∀ a, IsBounded (g a)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hgρ : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g a) ≤ ρ) :
    chartWeight S hj (groupAction g A) h ≤ ρ :=
  weightNorm_le_of honto (hasBoundedCoeffs_generator hg hF.bA) h fun x hx =>
    (blockNorm_generator hF hg hx hρ).2 fun a => (SeriesComposition.norm_eval_le (fun m => (hx m).le) _ (hg a)).trans (hgρ a)

lemma le_weight {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (series j P)}
    {B : Matrix (Fin r) (Fin r') (series j P)} (hF : FrobeniusLift S hj h A B) {g : Fin r' → series j P}
    (hg : ∀ a, IsBounded (g a)) (a : Fin r') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g a) ≤ chartWeight S hj (groupAction g A) h := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨x, hx, hgt⟩ := exists_eval_gt honto (hg a) hε
  have h1 := (blockNorm_generator hF hg hx (blockNorm_nonneg x _ h)).1 le_rfl a
  have h2 := blockNorm_le_weightNorm (S := S) (hj := hj) hx (hasBoundedCoeffs_generator hg hF.bA) h
  linarith

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
