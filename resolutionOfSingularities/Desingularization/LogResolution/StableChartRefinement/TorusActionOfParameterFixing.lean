import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ParameterFixingHahnSeries
import Desingularization.LogResolution.StableChartRefinement.ImageGenerators
import Desingularization.LogResolution.StableChartRefinement.MonomialSumAdjoinTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_extension_embedding_adjoinTuple (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Qa' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → Qa' f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → Qa' f' = a i) := by
  have hu : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple K₀ T) a).val ![Y.u] ![Y.ru] := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ∘ Fin.castAdd (X.e + X.e) = ![Y.u] :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castAdd (X.e + X.e) = ![Y.ru] :=
      funext fun i => Fin.append_left _ _ i
    rw [e1, e2] at this
    exact this
  have hGK : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple K₀ T) ![Y.u]).val a 1 := HomogeneousSums.isGaussTuple_adjoinTuple_swap H.ga hu
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf).2
  have hg1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have hGQ : IsGaussTuple (normValuation _) Y.Q a 1 := by
    have h := isGaussTuple_of_forall_mem (φ := Y.Q) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
    have := isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hM2 : ∀ i, a i ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun i =>
    (le_sup_right : adjoin k (range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨ψ, hψL, hψb, -⟩ := exists_algHom_extension_of_isGaussTuple le_sup_left hM2 le_rfl (fun _ => zero_lt_one) hGK hGQ
  refine ⟨ψ, fun f f' hff' => ?_, fun i f' hf' => ?_⟩
  · have e : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext (by
      rw [IntermediateField.coe_inclusion]; exact hff'.symm)
    rw [e, hψL]
  · have e : f' = ⟨a i, hM2 i⟩ := Subtype.ext hf'
    rw [e, hψb]

theorem isTorusAction_of_fixesParameterAndMatchesPoints (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (t : Fin n) (i : Fin j)
    (htor : (FF t).IsTorusAction K₀ T i) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) (hC : FixesParameterAndMatchesPoints Y t Φ₁) :
    Φ₁.IsTorusAction (ImageGenerators.baseFieldImage Y) (ImageGenerators.imageGenerators Y) i ∧ Φ₁.g Y.u = Y.u := by
  obtain ⟨Qa', h1, h2⟩ := exists_extension_embedding_adjoinTuple Y H
  obtain ⟨l, hK0, hT⟩ := htor
  have hind := hC.2.2 Qa' h1 h2
  have hmemKu : ∀ z ∈ adjoinTuple K₀ T, z ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := fun z hz => (le_sup_left : adjoinTuple K₀ T ≤ _) hz
  have hmemKua : ∀ z ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u], z ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun z hz =>
    (le_sup_left : adjoinTuple (adjoinTuple K₀ T) ![Y.u] ≤ _) hz
  have hTK : ∀ i', T i' ∈ adjoinTuple K₀ T := fun i' => (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i', rfl⟩)
  refine ⟨⟨Fin.castAdd X.e l, fun f hf => ?_, fun i' => ?_⟩, hC.1⟩
  · obtain ⟨x, rfl⟩ := hf
    have hx : ((x : K₀) : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T := (le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2
    have e1 := hind ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ hx (by simp [hK0 x x.2])
    rw [h1 ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ rfl] at e1
    exact e1
  · have hT' := hT i'
    have hTu : T i' ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := hmemKu _ (hTK i')
    have ha : ∀ m, a m ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun m =>
      (le_sup_right : adjoin k (range a) ≤ _) (subset_adjoin k _ ⟨m, rfl⟩)
    split_ifs with hi
    · have hh : T i' * (1 + a l) ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a :=
        mul_mem (hmemKua _ hTu) (add_mem (one_mem _) (ha l))
      have e1 := hind ⟨T i', hTu⟩ ⟨_, hh⟩ (hTK i') (by rw [if_pos hi] at hT'; exact hT')
      have e2 : (⟨T i' * (1 + a l), hh⟩ : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a) =
          ⟨T i', hmemKua _ hTu⟩ * (1 + ⟨a l, ha l⟩) := Subtype.ext (by simp)
      rw [e2, map_mul, map_add, map_one, h1 ⟨T i', hTu⟩ _ rfl, h2 l _ rfl] at e1
      show Φ₁.g (Y.Q ⟨T i', _⟩) = Y.Q ⟨T i', _⟩ * (1 + Fin.append a Y.c (Fin.castAdd X.e l))
      rw [Fin.append_left]; exact e1
    · have e1 := hind ⟨T i', hTu⟩ ⟨T i', hmemKua _ hTu⟩ (hTK i') (by rw [if_neg hi] at hT'; exact hT')
      rw [h1 ⟨T i', hTu⟩ _ rfl] at e1
      exact e1

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
