import Desingularization.SemistableReduction.SeriesFamilies.TorificIdealOnWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TorificIdeal
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TorificIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_dominates_mu_mem_of_mem_wall (hB : SubalgebraSpectrumProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {R' : Subalgebra k B.K}
    (hR' : R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ) :
    ∃ R0 ∈ B.space, Desingularization.LogRegularModels.Dominates R' R0 ∧ BirationalAlgebra.IsLocalSubalgebra R' ∧ μ ∈ R' ∧ μ ≠ 0 := by
  obtain ⟨R0, hR0, hd, hl⟩ := exists_dominates_of_mem_normalizedBlowup hB hR'.1
  obtain ⟨-, -, -, -, -, hv, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have hm := (hv ()).2 R0 hR0
  exact ⟨R0, hR0, hd, hl, hd.1 hm.1, hm.2.1⟩

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isEquivariant_normalizedBlowup (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hΞ : B.IsStable Ξ) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant B.c (Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) :=
  (hChF.eqv_of_inv_blowup B.c B.F.var B.F.inv ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩).2

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isAdmissible_of_isMember (hS : CoeffSpanProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) {R' R0 : Subalgebra k B.K} (hR0 : R0 ∈ B.space) (hd : Desingularization.LogRegularModels.Dominates R' R0)
    (hl : BirationalAlgebra.IsLocalSubalgebra R') {p : LocalPresentation k B.K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R' p) : IsAdmissible i μ p.τ := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isAdmissible_torus_of_isOneVariableCube hS hc
  · rw [hChF.at_dom m B.F.var hR0 hl hd] at hpm
    obtain ⟨mA, -, hP⟩ := exists_mem_left_of_forall₂ hc.lifts hm
    obtain ⟨pA, -, hind⟩ := (hP R0 hR0).1 p hpm
    exact isAdmissible_of_inducesFixing i (fun _ : Unit => μ) () hind

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.preservesCoeffs_torificIdeal_of_mem_wall (hK : CoeffPreservationProperties k) (hS : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R' p) : PreservesCoeffs p.τ (torificIdeal i μ M R') := by
  obtain ⟨R0, hR0, hd, hl, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_dominates_mu_mem_of_mem_wall hB hCF hc hR'
  exact preservesCoeffs_torificIdeal hK (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isAdmissible_of_isMember hS hChF hc hR0 hd hl hp) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) M

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_generator_mapsToUnitMultiple (hK : CoeffPreservationProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hNormalizedBlowupChartDescription : NormalizedBlowupChartDescription k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k)
    (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hTor : HasTorusPresentations k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) {B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} (hΞ : B.IsStable Ξ)
    {R' : Subalgebra k B.K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) {p : LocalPresentation k B.K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R' p) :
    ∃ g, Desingularization.LogRegularModels.pullback B.space Ξ R' = Desingularization.LogRegularModels.spanIn R' {g} ∧ MapsToUnitMultiple (R' : Set B.K) p.τ g := by
  have hvar := hNormalizedBlowupChartDescription.var B.F.var hΞ.1.1
  obtain ⟨g, hg⟩ := hvar.2.2.1 R' hR'
  have hInvN : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStable B.c (Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) (Desingularization.LogRegularModels.pullback B.space Ξ) :=
    (hStab.pullI B.c B.F.var B.F.inv hvar.1 (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) (liesOver_normalizedBlowup hB _ _)
      (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isEquivariant_normalizedBlowup hChF hΞ)).1 ⟨hΞ.1.1, hΞ.1.2.1, hΞ.2⟩
  obtain ⟨E, hE, hRE, -⟩ := hV.pt hvar.1 hR'
  have hpt := hB.pt ⟨E, hE, hRE⟩
  obtain ⟨hsub, -, T, -, ⟨t, htT, ht0⟩, hT⟩ := hCoherentIdealProperties.at_pt (isOpenIn_self hV hvar.1) hInvN.1 hR'
  have hgmem : g ∈ Desingularization.LogRegularModels.pullback B.space Ξ R' := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  have hgR : g ∈ R' := hsub hgmem
  have hg0 : g ≠ 0 := by
    rintro rfl
    have htm : t ∈ Desingularization.LogRegularModels.pullback B.space Ξ R' := by rw [hT]; exact Submodule.subset_span htT
    rw [hg] at htm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp htm
    exact ht0 (by rw [← hr, smul_zero])
  refine ⟨g, hg, hK.princ p.τ p.id0 hpt.2.1 hgR hg0 ?_⟩
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · have hk := (hTor.invIdl_iff B.c.isTor (hvar.2.2.2 B.F.G B.F.inv hΞ.1.2.1) hInvN.1).mp hInvN.2.1 R' hR'
    intro d
    have h1 := hk g hgmem d
    rw [hg] at h1
    exact (hIcl.span (R := R') (I := Desingularization.LogRegularModels.spanIn R' {g})).2.2.1 (Submodule.subset_span h1)
  · have h1 := hInvN.2.2 m hm R' hR' p hpm g hgmem
    rwa [hg] at h1

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.preservesCoeffs_mulIdeal_pull_torificIdeal (hK : CoeffPreservationProperties k) (hS : CoeffSpanProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hNormalizedBlowupChartDescription : NormalizedBlowupChartDescription k) (hCoherentIdealProperties : CoherentIdealProperties k)
    (hIcl : IntegralClosureProperties k) (hStab : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hTor : HasTorusPresentations k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k)
    {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N) (hΞ : B.IsStable Ξ) {R' : Subalgebra k B.K} (hR' : R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ)
    {p : LocalPresentation k B.K} (hp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R' p) : PreservesCoeffs p.τ (mulIdeal (Desingularization.LogRegularModels.pullback B.space Ξ) (torificIdeal i μ M) R') := by
  obtain ⟨g, hg, hsc⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.exists_generator_mapsToUnitMultiple hK hB hV hNormalizedBlowupChartDescription hCoherentIdealProperties hIcl hStab hTor hChF hΞ hR'.1 hp
  exact preservesCoeffs_spanIn_mul_of_principal hK hS (T := {f | ∃ a : Fin M → B.K, (∀ l : Fin M, a l ∈ Desingularization.SemistableReduction.Cubes.weightIdeal i μ l.1 R') ∧ f = ∏ l, a l})
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.isEquivariant_normalizedBlowup hChF hΞ R' hR'.1 p hp) hg hsc (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificIdeal.preservesCoeffs_torificIdeal_of_mem_wall hK hS hB hCF hChF hc hΞ hR' hp)
end
end Desingularization.SemistableReduction.BallFamilies.TorificIdeal
