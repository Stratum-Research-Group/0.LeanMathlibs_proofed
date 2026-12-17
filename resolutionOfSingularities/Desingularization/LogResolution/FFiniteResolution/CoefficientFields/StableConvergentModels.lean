import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ValuedFieldDefs
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) (θ : K →+* PowerSeries K) (ρ : ℝ≥0)

def IsStableConvergentModel {κ : Type u} [Field κ] [Algebra κ K] (Λ Λ' : ℝ≥0) (A : Subalgebra κ K) : Prop :=
  GroundFieldChange.IsConvergentFamily v θ Λ ∧ Λ < Λ' ∧ A.FG ∧ (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧ (∀ g ∈ A, ∀ m, powerSeriesCoeff θ m g ∈ A) ∧
    (∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g)) * Λ' ^ (m + l) ≤ C) ∧
    ∃ c : ℝ≥0, c < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → v (powerSeriesCoeff θ m (algebraMap κ K a)) * Λ' ^ m ≤ c

structure IsAlmostIterativeAtRadius (A : Subring K) (c : ℝ≥0) : Prop where
  pos : 0 < ρ
  lt : c < 1
  const : ∀ g, powerSeriesCoeff θ 0 g = g
  irr : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j
  conv : ∀ g ∈ A, Filter.Tendsto (fun m => v (powerSeriesCoeff θ m g) * ρ ^ m) Filter.atTop (nhds 0)
  stab : ∀ g ∈ A, ∀ l, powerSeriesCoeff θ l g ∈ A
  unit : ∀ g ∈ A, IsConstantTermDominant v θ ρ g → g⁻¹ ∈ A
  characterDegree : ∀ g ∈ A, ∀ l m,
    v (powerSeriesCoeff θ m (powerSeriesCoeff θ l g) - ((m + l).choose l : K) * powerSeriesCoeff θ (m + l) g) * ρ ^ (m + l) ≤ c * gaussNorm v θ ρ g
  nontriv : ∃ g ∈ A, g ≠ 0 ∧ ¬ IsConstantTermDominant v θ ρ g

def HasBoundedDualDerivations {κ : Type u} [Field κ] [Algebra κ K] (A : Subalgebra κ K) : Prop :=
  Algebra.EssFiniteType κ A ∧ (∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) ∧
  ∃ (n : ℕ) (τ : Fin n → A) (d : Fin n → A → A) (C : ℝ≥0),
    (∀ g : A, KaehlerDifferential.D ℤ A g = ∑ j, d j g • KaehlerDifferential.D ℤ A (τ j)) ∧
    ∀ j (g : A), gaussNorm v θ ρ (d j g : K) ≤ C * gaussNorm v θ ρ (g : K)

def DividesUpToIndexZero (A : Subring K) (W : K) : Prop :=
  W ∈ A ∧ (∃ q, 0 < q ∧ ∀ m, m ≠ q → v (powerSeriesCoeff θ m W) * ρ ^ m < v (powerSeriesCoeff θ q W) * ρ ^ q) ∧
  ∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
    (gaussNorm v θ ρ (g - W * x) ≤ ε ∨ IsConstantTermDominant v θ ρ (g - W * x))

end

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsStableConvergentModel : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L) → ∀ (θ : L →+* PowerSeries L) (Λ : ℝ≥0), GroundFieldChange.IsConvergentFamily (Desingularization.restrict w L) θ Λ →
    (∀ g, Filter.Tendsto (fun m => Desingularization.restrict w L (PowerSeries.coeff m (θ g)) * Λ ^ m) Filter.atTop (nhds 0)) →
    ∀ (N : ℕ) (τ : Fin N → L), ThickLocalUniformization.IsPBasis p τ → (∀ i, ∃ M, ∀ m, M < m → PowerSeries.coeff m (θ (τ i)) = 0) →
    ∃ (Λ' : ℝ≥0) (A : Subalgebra κ L), IsStableConvergentModel (Desingularization.restrict w L) θ Λ Λ' A

def RankResidueTrdegOfApproximation : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → ∃ S : Finset L, 0 ∉ S ∧
    ∀ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω), ρ' < 1 →
      (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') → IsTriviallyValued w κ' → Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w l) →
      ThickLocalUniformization.InValuationClosure w (l : Set Ω) (L : Set Ω) →
      (∀ s ∈ S, ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) → SameRatRankResTrdeg w L l

def ExistsIndexDivisorCharP : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] (v : Valuation K ℝ≥0) (θ : K →+* PowerSeries K) (ρ c : ℝ≥0) (A : Subring K),
    IsAlmostIterativeAtRadius v θ ρ A c → ∃ W, DividesUpToIndexZero v θ ρ A W

def ExistsAlmostIterativeModelWithGroundMargin : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L) → ∀ (θ : L →+* PowerSeries L) (Λ Λ' : ℝ≥0) (A : Subalgebra κ L),
    IsStableConvergentModel (Desingularization.restrict w L) θ Λ Λ' A → ∀ S : Finset L, 0 ∉ S →
    ∃ (θ' : L →+* PowerSeries L) (ρ c : ℝ≥0) (A' : Subalgebra κ L),
      IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ' ρ A'.toSubring c ∧ HasBoundedDualDerivations (Desingularization.restrict w L) θ' ρ A' ∧
      (∀ s ∈ S, s ∈ A' ∧ IsConstantTermDominant (Desingularization.restrict w L) θ' ρ s) ∧
      ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m →
        Desingularization.restrict w L (powerSeriesCoeff θ' m (algebraMap κ L a)) * ρ ^ m ≤ c'

def ExistsCoefficientFieldOfGroundMargin : Prop :=
  ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w L) → ∀ (θ : L →+* PowerSeries L) (ρ c : ℝ≥0) (A : Subalgebra κ L) (W : L),
    IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ ρ A.toSubring c → HasBoundedDualDerivations (Desingularization.restrict w L) θ ρ A → DividesUpToIndexZero (Desingularization.restrict w L) θ ρ A.toSubring W →
    (∃ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s ∧ w (s : Ω) ≠ 1) →
    (∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → Desingularization.restrict w L (powerSeriesCoeff θ m (algebraMap κ L a)) * ρ ^ m ≤ c') →
    ∃ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω),
      ρ' < 1 ∧ (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') ∧ IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧
      Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w l) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w l) ∧ Algebra.trdeg κ' l < Algebra.trdeg κ L ∧
      ThickLocalUniformization.InValuationClosure w ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) (L : Set Ω) ∧
      ThickLocalUniformization.InValuationClosure w (L : Set Ω) ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) ∧
      (∃ (m : ℕ) (τ : Fin m → (l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω)),
        (∀ i, ((τ i : Ω)) ∈ L) ∧ ThickLocalUniformization.IsPBasis p τ) ∧
      ∀ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)

variable {p Ω w}

theorem sliceTheorem_of_existsAlmostIterativeModelWithGroundMargin (hO : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsStableConvergentModel p Ω w)
    (hS : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsAlmostIterativeModelWithGroundMargin p Ω w)
    (hD : ExistsIndexDivisorCharP.{u} p)
    (hC : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w)
    (hR : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → RankResidueTrdegOfApproximation Ω w) :
    GroundFieldChange.SliceTheorem.{u} p := by
  classical
  intro Ω _ _ _ w hc κ L hκ hL ht _ _ hPA
  refine hPA.elim fun θ hPA => hPA.elim fun Λ hPA => ?_
  have hfam := hPA.1
  have hconv := hPA.2.1
  refine hPA.2.2.elim fun N hN => hN.elim fun τ hτ => ?_
  refine hL.2.2.elim fun x hx => ?_
  have hRS := hR Ω w hc κ L hL
  refine hRS.elim fun S hS' => ?_
  have hOA := hO Ω w hc κ L hκ hL ht θ Λ hfam hconv N τ hτ.1 hτ.2
  refine hOA.elim fun Λ' hOA => hOA.elim fun A hA => ?_
  have hx0 : (0 : L) ∉ insert x S := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact hx.1 (by rw [← h]; exact map_zero _)
    · exact hS'.1 h
  have hSt := hS Ω w hc κ L hκ hL ht θ Λ Λ' A hA (insert x S) hx0
  refine hSt.elim fun θ' hSt => hSt.elim fun ρ hSt => hSt.elim fun c hSt => hSt.elim fun A' hA' => ?_
  have hW := hD L (Desingularization.restrict w L) θ' ρ c A'.toSubring hA'.1
  refine hW.elim fun W hW => ?_
  have hxA := hA'.2.2.1 x (Finset.mem_insert_self x S)
  have hCo := hC Ω w hc κ L hκ hL ht θ' ρ c A' W hA'.1 hA'.2.1 hW ⟨x, hxA.1, hxA.2, hx.2⟩ hA'.2.2.2
  refine hCo.elim fun κ' hCo => hCo.elim fun ι hCo => hCo.elim fun ρ' hCo => hCo.elim fun l hl => ?_
  have hlL : ThickLocalUniformization.InValuationClosure w (l : Set Ω) (L : Set Ω) := fun a ha =>
    hl.2.2.2.2.2.2.2.1 a ((le_sup_left : l ≤ l ⊔ κ'⟮(W : Ω)⟯) ha)
  have hsame := hS'.2 κ' ι ρ' l hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.2.1 hlL
    (fun s hs => hl.2.2.2.2.2.2.2.2.2.2 s (hA'.2.2.1 s (Finset.mem_insert_of_mem hs)).1
      (hA'.2.2.1 s (Finset.mem_insert_of_mem hs)).2)
  exact ⟨κ', l, W, ⟨ι, ρ', hl.1, hl.2.1⟩, hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hsame.1, hsame.2,
    hl.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2.1⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
