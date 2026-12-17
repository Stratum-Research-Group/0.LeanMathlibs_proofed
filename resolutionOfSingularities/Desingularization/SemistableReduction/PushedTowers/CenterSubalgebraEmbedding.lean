import Desingularization.SemistableReduction.PushedTowers.NormNearOne
import Desingularization.SemistableReduction.PushedTowers.BallMoveTransfer
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace UnitBallNormLemmas
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_of_mem_localSubalgebra {L : IntermediateField k Ω} (A : FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have hx' : x ∈ (A.Sg : Set Ω) := hx
  rw [hS] at hx'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hx'
  have hgL : g ∈ L := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhL : h ∈ L := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  exact div_mem hgL hhL

theorem mem_centerSubalgebra_of_mem (B : Subalgebra k Ω) {x : Ω} (hx : x ∈ B) : x ∈ localizationAtCenterSubalgebra (normValuation Ω) B := by
  show x ∈ localizationSetAtCenter (normValuation Ω) B
  exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem adjoin_image_localSubalgebra {L : IntermediateField k Ω} (A : FormalFlow L) :
    Algebra.adjoin k ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = A.Sg := by
  have h : ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = (A.Sg : Set Ω) := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hx
      exact ⟨⟨x, mem_of_mem_localSubalgebra A hx⟩, hx, rfl⟩
  rw [h, Algebra.adjoin_eq]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def liftBaseToAdjoin (Z : LaterGaussExtension Y) (f : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨f, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) f.2)⟩

theorem extendedEmbedding_liftBaseToAdjoin (Z : LaterGaussExtension Y) (f : K) : Z.Qb (liftBaseToAdjoin Z f) = Y.Q (inclusion le_sup_left f) :=
  Z.Qb_Q _ _ rfl

theorem parameter_mem_fieldRange_extendedEmbedding (Z : LaterGaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let u' : adjoinTuple K ![Y.u] :=
    ⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let u'' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) u'.2⟩
  exact AlgHom.mem_fieldRange.2 ⟨u'', by rw [Z.Qb_Q u' u'' rfl, Y.Q_u u' rfl]⟩

theorem gaussVariables_mem_fieldRange_extendedEmbedding (Z : LaterGaussExtension Y) (j : Fin Z.m) : Z.b j ∈ Z.Qb.fieldRange := by
  let b' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Z.b j, (le_sup_right : adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      (subset_adjoin k _ ⟨j, rfl⟩)⟩
  exact AlgHom.mem_fieldRange.2 ⟨b', Z.Qb_b j b' rfl⟩

theorem embedding_mem_chart_localRing_and_norm_lt_one [CompleteSpace Ω] (Z : LaterGaussExtension Y) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    Y.Q (inclusion le_sup_left f) ∈ Z.R₁.R ∧ (‖(f : Ω)‖ < 1 → ‖Y.Q (inclusion le_sup_left f)‖ < 1) := by
  have h3 : (f : Ω) ∈ X.C₃.R := (X.h₃ true).le.1.1 hf
  refine ⟨?_, fun hlt => ?_⟩
  · rw [← extendedEmbedding_liftBaseToAdjoin Z f]
    exact (Z.above (liftBaseToAdjoin Z f) h3).1
  · have h := NearlyInvariantElements.norm_embedding_sub_lt_one_of_mem_thirdChart Y ⟨f, h3⟩ (inclusion le_sup_left f) rfl
    have h1 := IsUltrametricDist.norm_add_le_max (Y.Q (inclusion le_sup_left f) - (f : Ω)) (f : Ω)
    rw [sub_add_cancel] at h1
    exact h1.trans_lt (max_lt h hlt)

theorem embedding_isMonomial_chart_and_norm_eq [CompleteSpace Ω] (Z : LaterGaussExtension Y) (f : K) (hf : X.C₂.IsMonomial (f : Ω)) :
    Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left f)) ∧ ‖Y.Q (inclusion le_sup_left f)‖ = ‖(f : Ω)‖ := by
  refine ⟨?_, NearlyInvariantElements.norm_embedding_eq_of_isMonomial Y _ hf⟩
  obtain ⟨e, he, he1, c, hfe⟩ := hf
  have heK : e ∈ K := MonomialElements.mem_of_mem_localRing X.C₂ he
  have hxK : ∀ i, X.C₂.x i ∈ K := fun i => MonomialElements.mem_of_mem_localRing X.C₂ (X.C₂.x_mem i).1
  let E : K := ⟨e, heK⟩
  let Xi : Fin X.C₂.r → K := fun i => ⟨X.C₂.x i, hxK i⟩
  have hcoe : ((E * ∏ i, Xi i ^ c i : K) : Ω) = e * ∏ i, X.C₂.x i ^ c i := by
    have h := map_mul K.val E (∏ i, Xi i ^ c i)
    rw [map_prod] at h
    simp only [map_zpow₀] at h
    exact h
  have hF : f = E * ∏ i, Xi i ^ c i := Subtype.ext (hfe.trans hcoe.symm)
  rw [hF]
  simp only [map_mul, map_prod, map_zpow₀]
  refine MonomialElements.isMonomial_mul _ ?_ (MonomialElements.isMonomial_prod _ _ _ fun i _ => MonomialElements.isMonomial_zpow _ ?_ _)
  · have h := (Z.above (liftBaseToAdjoin Z E) ((X.h₃ true).le.1.1 he)).2.2
      (MonomialElements.isMonomial_of_nnnorm_eq_one X.C₃ ((X.h₃ true).le.1.1 he) he1)
    rwa [extendedEmbedding_liftBaseToAdjoin] at h
  · have h := (Z.above (liftBaseToAdjoin Z (Xi i)) ((X.h₃ true).le.1.1 (X.C₂.x_mem i).1)).2.2
      (MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoordinates X.C₂ i))
    rwa [extendedEmbedding_liftBaseToAdjoin] at h

end UnitBallNormLemmas
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
