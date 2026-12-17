import Desingularization.LogResolution.PushedValuations.BaseFieldImage
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedRefinement
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem ground_eq_movedGround_embedding_comp_inclusion (Y : PushedValuationWithFamilies X) (hκK : ∀ c ∈ κg, c ∈ K) :
    Y.pushedGround = Desingularization.LogResolution.PushedBall.movedGround κg (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))) :=
  movedGround_congr hκK (fun c hc => (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (hκK c hc))
    (fun f f' _ hff' => by
      show Y.Q f' = Y.Q (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) f)
      congr 1
      exact Subtype.ext hff'.symm)

theorem norm_embedding_ground_le_one (Y : PushedValuationWithFamilies X) (hGK : IsSmallFiniteTypeOverGround κg K) (c : K) (hc : (c : Ω) ∈ κg) :
    ‖Y.Q (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) c)‖ ≤ 1 := by
  obtain ⟨ρ, hρ, hl⟩ := Y.lnk
  have h1 := hl (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) c) hc
  have h2 := hGK.norm_le_one _ hc
  have h3 : ‖Y.Q (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) c)‖ ≤
      max ‖Y.Q (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) c) - (c : Ω)‖ ‖(c : Ω)‖ := by
    simpa using IsUltrametricDist.norm_add_le_max
      (Y.Q (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]) c) - (c : Ω)) (c : Ω)
  exact h3.trans (max_le (h1.trans hρ.le) h2)

theorem isSmallFiniteTypeOverGround_baseFieldImage (hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) (hGK : IsSmallFiniteTypeOverGround κg K) : IsSmallFiniteTypeOverGround Y.pushedGround (TorusFamily.baseFieldImage Y) := by
  rw [ground_eq_movedGround_embedding_comp_inclusion Y hGK.mem_of_mem_ground]
  exact hGK.fieldRange hB.triv _ (fun c hc => norm_embedding_ground_le_one Y hGK c hc)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
