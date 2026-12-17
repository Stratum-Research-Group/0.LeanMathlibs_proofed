import Desingularization.SemistableReduction.WeightedGaussCompletion.ResidueOrbitFiniteness
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK)

abbrev baseFieldEmbedding : Z.K' →+* KK := Z.K'.subtype
abbrev mapPerfectSubfield : Subfield KK := Z.F.P.map (baseFieldEmbedding Z)
abbrev extensionBasisAmbient (i : Fin Z.e) : KK := (Z.s i : KK)

theorem isClosed_baseField : IsClosed (Z.K' : Set KK) := Z.cpl.isClosed

theorem isClosedEmbedding_baseFieldEmbedding : Topology.IsClosedEmbedding (baseFieldEmbedding Z) :=
  (isClosed_baseField Z).isClosedEmbedding_subtypeVal

noncomputable def perfectAdjoinExtensionBasis : Subfield KK := (Z.F.P ⊔ Subfield.closure (Set.range Z.s)).map (baseFieldEmbedding Z)

theorem perfectAdjoinExtensionBasis_eq_closure : perfectAdjoinExtensionBasis Z = Subfield.closure ((mapPerfectSubfield Z : Set KK) ∪ Set.range (extensionBasisAmbient Z)) := by
  rw [perfectAdjoinExtensionBasis, ← Subfield.closure_eq Z.F.P, ← Subfield.closure_union, RingHom.map_field_closure,
    Set.image_union]
  congr 2
  rw [← Set.range_comp]; rfl

theorem perfectAdjoinExtensionBasis_le_compositum : perfectAdjoinExtensionBasis Z ≤ Z.compositum := by
  rw [perfectAdjoinExtensionBasis_eq_closure]
  refine Subfield.closure_le.2 fun x hx => ?_
  rcases hx with hx | ⟨i, rfl⟩
  · exact le_sup_left (a := mapPerfectSubfield Z) hx
  · exact Z.s_mem i

theorem topologicalClosure_perfectAdjoinExtensionBasis : topologicalClosure (perfectAdjoinExtensionBasis Z) = Z.Kc.map (baseFieldEmbedding Z) := by
  apply SetLike.coe_injective
  change closure ((perfectAdjoinExtensionBasis Z : Subfield KK) : Set KK) = _
  rw [perfectAdjoinExtensionBasis, Subfield.coe_map, (isClosedEmbedding_baseFieldEmbedding Z).closure_image_eq, ← Z.Kc_eq, Subfield.coe_map]

end ResidueFieldFrameSetup

namespace ResidueFieldFrameSetup
variable (Z : ReductionSetup p KK)

noncomputable def mapPolynomial (g : Polynomial Z.Kc) : KK[X] := (g.map Z.Kc.subtype).map (baseFieldEmbedding Z)

theorem coeff_mapPolynomial (g : Polynomial Z.Kc) (i : ℕ) : (mapPolynomial Z g).coeff i = ((g.coeff i : Z.K') : KK) := by
  simp [mapPolynomial, coeff_map]

theorem eval_mapPolynomial (g : Polynomial Z.Kc) (θ : Z.K') :
    (mapPolynomial Z g).eval (θ : KK) = ((aeval θ g : Z.K') : KK) := by
  rw [mapPolynomial, eval_map, show ((θ : KK)) = baseFieldEmbedding Z θ from rfl, eval₂_at_apply, eval_map]; rfl

theorem derivative_mapPolynomial (g : Polynomial Z.Kc) : derivative (mapPolynomial Z g) = mapPolynomial Z (derivative g) := by
  simp only [mapPolynomial, derivative_map]

noncomputable def simpleRootSetup (θ : Z.K') (g : Polynomial Z.Kc) (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hg0 : aeval θ g = 0) (hgd : ‖aeval θ (derivative g)‖ = 1) : SimpleRootSetup KK where
  P := mapPerfectSubfield Z
  L := Z.L
  Kc0 := perfectAdjoinExtensionBasis Z
  le0 := perfectAdjoinExtensionBasis_le_compositum Z
  θ := (θ : KK)
  g := mapPolynomial Z g
  chartGerm := (hm.map _).map _
  gH := fun i => by
    rw [coeff_mapPolynomial, topologicalClosure_perfectAdjoinExtensionBasis]; exact Subfield.mem_map.2 ⟨_, (g.coeff i).2, rfl⟩
  g1 := fun i => by rw [coeff_mapPolynomial]; exact hg1 i
  g0 := by rw [eval_mapPolynomial, hg0]; rfl
  gd := by rw [derivative_mapPolynomial, eval_mapPolynomial]; exact hgd

end ResidueFieldFrameSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
