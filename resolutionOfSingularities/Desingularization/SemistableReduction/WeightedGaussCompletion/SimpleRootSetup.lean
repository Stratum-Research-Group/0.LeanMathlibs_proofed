import Desingularization.SemistableReduction.WeightedGaussCompletion.NearlyInvariantElements
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

structure SimpleRootSetup (K : Type u) [NormedField K] where
  P : Subfield K
  L : Subfield K
  Kc0 : Subfield K
  le0 : Kc0 ≤ P ⊔ L
  θ : K
  g : K[X]
  chartGerm : g.Monic
  gH : CoeffsMem (topologicalClosure Kc0) g
  g1 : CoeffNormLe g 1
  g0 : g.eval θ = 0
  gd : ‖(derivative g).eval θ‖ = 1

def IsUnramifiedFactorization (H : Subfield K) (θ : K) (g μ ν : K[X]) : Prop :=
  μ.Monic ∧ μ.natDegree = (minpoly (residueSubfield H) (residue θ)).natDegree ∧ CoeffsMem H μ ∧ CoeffNormLe μ 1 ∧ μ.eval θ = 0 ∧
    residuePolynomial μ = (minpoly (residueSubfield H) (residue θ)).map (residueSubfield H).subtype ∧ CoeffsMem H ν ∧ CoeffNormLe ν 1 ∧ g = μ * ν

namespace SimpleRootSetup
variable (S : SimpleRootSetup K)

abbrev compositum : Subfield K := S.P ⊔ S.L
abbrev compositumClosure : Subfield K := topologicalClosure S.compositum
abbrev baseClosure : Subfield K := topologicalClosure S.Kc0
abbrev baseClosureAdjoinRoot : Subfield K := S.baseClosure ⊔ Subfield.closure {S.θ}
abbrev compositumClosureAdjoinRoot : Subfield K := S.compositumClosure ⊔ Subfield.closure {S.θ}

theorem baseClosure_le_compositumClosure : S.baseClosure ≤ S.compositumClosure := fun _ hx => closure_mono (fun _ hy => S.le0 hy) hx
theorem compositum_le_compositumClosure : S.compositum ≤ S.compositumClosure := le_topologicalClosure _
theorem baseClosureAdjoinRoot_le_compositumClosureAdjoinRoot : S.baseClosureAdjoinRoot ≤ S.compositumClosureAdjoinRoot := sup_le_sup_right S.baseClosure_le_compositumClosure _
theorem compositumClosure_le_compositumClosureAdjoinRoot : S.compositumClosure ≤ S.compositumClosureAdjoinRoot := le_sup_left
theorem root_mem_baseClosureAdjoinRoot : S.θ ∈ S.baseClosureAdjoinRoot := le_sup_right (a := S.baseClosure) (Subfield.subset_closure rfl)
theorem baseClosure_le_baseClosureAdjoinRoot : S.baseClosure ≤ S.baseClosureAdjoinRoot := le_sup_left
theorem norm_root_le_one : ‖S.θ‖ ≤ 1 := Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements.norm_root_le_one S.chartGerm S.g1 S.g0
theorem coeffsMem_compositumClosure_definingPoly : CoeffsMem S.compositumClosure S.g := fun i => S.baseClosure_le_compositumClosure (S.gH i)

theorem isIntegral_residue_root_baseClosure : IsIntegral (residueSubfield S.baseClosure) (residue S.θ) ∧ ∃ μ ν : K[X], IsUnramifiedFactorization S.baseClosure S.θ S.g μ ν :=
  isIntegral_residue_and_exists_factor_of_simple_root S.baseClosure (isClosed_topologicalClosure _) S.chartGerm S.gH S.g1 S.g0 S.gd

theorem isIntegral_residue_root_compositumClosure : IsIntegral (residueSubfield S.compositumClosure) (residue S.θ) ∧ ∃ μ ν : K[X], IsUnramifiedFactorization S.compositumClosure S.θ S.g μ ν :=
  isIntegral_residue_and_exists_factor_of_simple_root S.compositumClosure (isClosed_topologicalClosure _) S.chartGerm S.coeffsMem_compositumClosure_definingPoly S.g1 S.g0 S.gd

noncomputable def closureRootFactor : K[X] := Classical.choose S.isIntegral_residue_root_baseClosure.2
noncomputable def closureCofactor : K[X] := Classical.choose (Classical.choose_spec S.isIntegral_residue_root_baseClosure.2)
noncomputable def rootFactor : K[X] := Classical.choose S.isIntegral_residue_root_compositumClosure.2
noncomputable def cofactor : K[X] := Classical.choose (Classical.choose_spec S.isIntegral_residue_root_compositumClosure.2)
theorem isUnramifiedFactorization_baseClosure : IsUnramifiedFactorization S.baseClosure S.θ S.g S.closureRootFactor S.closureCofactor :=
  Classical.choose_spec (Classical.choose_spec S.isIntegral_residue_root_baseClosure.2)
theorem isUnramifiedFactorization_compositumClosure : IsUnramifiedFactorization S.compositumClosure S.θ S.g S.rootFactor S.cofactor :=
  Classical.choose_spec (Classical.choose_spec S.isIntegral_residue_root_compositumClosure.2)

end SimpleRootSetup

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
