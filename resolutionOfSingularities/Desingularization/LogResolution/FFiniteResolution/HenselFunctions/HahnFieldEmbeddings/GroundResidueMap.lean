import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointClassDefinitionField
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.LogResolution.HahnFieldEmbeddings.SemiInvariants
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.ThickLocalUniformization.FiniteNearbyPoints
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.AttachedSystemMoves
import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyOnHenselization
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.HahnEmbedding.FiberGroupAction
import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
open Set Cardinal
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} [Algebra k κg]

noncomputable def groundResidueMap (hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c)
    (hn : ∀ c ∈ κg, ‖c‖ ≤ 1) : κg →ₐ[k] κ where
  toFun c := (c : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0
  map_one' := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_one
  map_mul' x y := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (hn _ x.2) (hn _ y.2)
  map_zero' := Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero 0
  map_add' x y := Desingularization.AbsorbingWords.RealHahnSeries.coeff_add _ _ _
  commutes' c := by
    show ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = algebraMap k κ c
    rw [hkg, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem groundResidueMap_apply (hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c)
    (hn : ∀ c ∈ κg, ‖c‖ ≤ 1) (c : κg) : groundResidueMap hkg hn c = (c : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 := rfl

variable {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} [Algebra κg K]

theorem hasResidueMap_val (hkg : ∀ c : k, ((algebraMap k κg c : κg) : Desingularization.AbsorbingWords.RealHahnSeries κ) = algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c)
    (hn : ∀ c ∈ κg, ‖c‖ ≤ 1) (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c) :
    HasResidueMap (groundResidueMap hkg hn) (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) := fun c => by
  refine ⟨?_, ?_⟩
  · change ‖((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ 1
    rw [hgK]
    exact hn _ c.2
  · change ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ).coeff 0 = _
    rw [hgK]
    rfl

theorem essFiniteType_of_affine [IsScalarTower k κg K] (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c)
    {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hA : Desingularization.LogResolution.LocalMonomialization.IsAffineModel κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K A) : Algebra.EssFiniteType κg K := by
  classical
  obtain ⟨⟨-, -, S, hS⟩, -, hK⟩ := hA
  have hAK : ∀ x ∈ A, x ∈ K := fun x hx => (hK x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hSK : ∀ s ∈ S, s ∈ K := fun s hs => hAK s (by rw [hS]; exact Algebra.subset_adjoin (Or.inr hs))
  let σ : Finset K := S.attach.image fun s => ⟨s.1, hSK s.1 s.2⟩
  have key : ∀ x ∈ A, ∃ y ∈ Algebra.adjoin κg (σ : Set K), (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = x := by
    intro x hx
    rw [hS] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact ⟨algebraMap κg K ⟨x, hx⟩, Subalgebra.algebraMap_mem _ _, hgK _⟩
      · refine ⟨⟨x, hSK x hx⟩, Algebra.subset_adjoin ?_, rfl⟩
        exact Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    | algebraMap r =>
      refine ⟨algebraMap κg K (algebraMap k κg r), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' * y', mul_mem hx' hy', rfl⟩
  refine (Algebra.essFiniteType_iff κg K).2 ⟨σ, fun f => ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := (hK f).1 f.2
  obtain ⟨a', ha', ea⟩ := key a ha
  obtain ⟨b', hb', eb⟩ := key b hb
  by_cases h0 : b = 0
  · refine ⟨1, one_mem _, isUnit_one, ?_⟩
    have : f = 0 := Subtype.ext (by rw [e, h0, div_zero]; rfl)
    rw [this, zero_mul]
    exact zero_mem _
  · have hb0 : b' ≠ 0 := fun h => h0 (by rw [← eb, h]; rfl)
    refine ⟨b', hb', isUnit_iff_ne_zero.2 hb0, ?_⟩
    have : f * b' = a' := Subtype.ext (by
      change (f : Desingularization.AbsorbingWords.RealHahnSeries κ) * b' = a'
      rw [ea, eb, e, div_mul_cancel₀ _ h0])
    rw [this]
    exact ha'

theorem frobenius_finite_of_affine (p : ℕ) [Fact p.Prime] [CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p] [CharP κg p] {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    (hA : Desingularization.LogResolution.LocalMonomialization.IsAffineModel κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K A) : (frobenius κg p).Finite := by
  obtain ⟨⟨-, ⟨_, hf⟩, -⟩, -⟩ := hA
  have e : ringExpChar (Desingularization.AbsorbingWords.RealHahnSeries κ) = p := ringExpChar.eq (Desingularization.AbsorbingWords.RealHahnSeries κ) p
  revert hf
  generalize ringExpChar (Desingularization.AbsorbingWords.RealHahnSeries κ) = q at *
  subst e
  exact id

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]

theorem max_card_lt_card_of_isSmall {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hs : IsSmall K) : max (#K) ℵ₀ < #κ := by
  have := hs
  unfold IsSmall at this
  rwa [LargeResidueField.mk_residueField_valuationSubring_eq] at this

theorem exists_isometricAut_eq_of_mem_pointsOver (hB : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hs : IsSmall K) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : ∃ j : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ f : K, (j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) f = Q f := by
  obtain ⟨j, hj1, hj2⟩ := hB.ext K hs Q fun z => hQ z
  exact ⟨⟨j, hj1⟩, hj2⟩

theorem exists_isometric_algEquiv_extend_of_dense (hB : IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) {L E : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (hL : IsSmall L) (hLE : L ≤ E)
    (hd : ∀ x ∈ E, ∀ ε : ℝ, 0 < ε → ∃ c ∈ L, ‖x - c‖ < ε) (σ : E →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hσ : ∀ z, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖) :
    ∃ j : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : E, j z = σ z := by
  obtain ⟨j, hj1, hj2⟩ := hB.ext L hL (σ.comp (IntermediateField.inclusion hLE)) fun z => hσ _
  refine ⟨j, hj1, fun z => ?_⟩
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
  obtain ⟨c, hc, hzc⟩ := hd z z.2 ε hε
  have e1 : j c = σ ⟨c, hLE hc⟩ := hj2 ⟨c, hc⟩
  have e2 : j (z : Desingularization.AbsorbingWords.RealHahnSeries κ) - σ z = j ((z : Desingularization.AbsorbingWords.RealHahnSeries κ) - c) + (σ ⟨c, hLE hc⟩ - σ z) := by
    rw [map_sub, e1]; ring
  have e3 : σ ⟨c, hLE hc⟩ - σ z = σ (⟨c, hLE hc⟩ - z) := (map_sub _ _ _).symm
  rw [zero_add, e2, e3]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [hj1]
    exact hzc
  · rw [hσ]
    change ‖c - (z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ < ε
    rw [norm_sub_rev]
    exact hzc

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)} {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem coe_henselianField_eq : ((RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a) : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) =
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) (adjoinTuple K a) := Set.ext fun _ => Iff.rfl

theorem exists_mem_adjoin_norm_sub_lt : ∀ x ∈ RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a), ∀ ε : ℝ, 0 < ε → ∃ c ∈ adjoinTuple K a, ‖x - c‖ < ε := by
  intro x hx ε hε
  have := RelativeHenselization.mem_closure_of_mem_henselizationOver (RelativeHenselization.mem_sharpClosureIntermediateField_iff.1 hx)
  obtain ⟨c, hc, hxc⟩ := Metric.mem_closure_iff.1 this ε hε
  exact ⟨c, hc, by rwa [dist_eq_norm] at hxc⟩

variable [Algebra κg K] (hgK : ∀ c : κg, ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ) = c)
include hgK

theorem exists_lt_one_norm_aut_sub_le (hG : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K.val a 1) (Φ : AutomorphismFamily κg K a) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ c : κg,
      ‖(familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).Φ
          ((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)) -
        (familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)‖ ≤ θ := by
  obtain ⟨ρ, hρ, hl⟩ := Φ.linked
  refine ⟨ρ, hρ, fun c => ?_⟩
  have e := familyOnHenselization_aut_embedding_apply (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ true (algebraMap κg K c)
  simp only [if_true] at e
  change ‖((((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).Φ
      ((familyOnHenselization (RelativeHenselization.sharpClosureIntermediateField κg (adjoinTuple K a)) coe_henselianField_eq RelativeHenselization.le_sharpClosureIntermediateField exists_mem_adjoin_norm_sub_lt hG Φ).ι (algebraMap κg K c)) : _) : Desingularization.AbsorbingWords.RealHahnSeries κ) -
      ((algebraMap κg K c : K) : Desingularization.AbsorbingWords.RealHahnSeries κ))‖ ≤ ρ
  rw [e, hgK]
  exact hl c c.2

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
