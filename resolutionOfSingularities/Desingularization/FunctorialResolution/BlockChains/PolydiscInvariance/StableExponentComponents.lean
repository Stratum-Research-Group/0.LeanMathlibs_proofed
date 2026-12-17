import Desingularization.SemistableReduction.PolydiscInvariance.StableExponentComponents
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.ExponentComponents
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_coeff_expand_mul_monomial_eq {p : LocalPresentation k A.K} {p' : LocalPresentation k B.K} (hp : InducesFixing i v p p') (f : A.K) (d : ι → ℕ) (α) :
    ∃ β, coeff β (p'.τ (i f * ∏ t, v t ^ d t)) = i (coeff α (p.τ f)) * ∏ t, v t ^ d t := by
  obtain ⟨⟨h, -, -, hco⟩, hv⟩ := hp
  refine ⟨Finsupp.equivMapDomain (finCongr h).symm α, ?_⟩
  have hvd : p'.τ (∏ t, v t ^ d t) = C (∏ t, v t ^ d t) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl (fun t _ => by rw [map_pow, map_pow, hv t])
  rw [map_mul, hvd, coeff_mul_C]
  obtain ⟨hf', e⟩ := hco ⟨f, Algebra.mem_top⟩ (Finsupp.equivMapDomain (finCongr h).symm α)
  rw [← Finsupp.equivMapDomain_trans, Equiv.symm_trans_self, Finsupp.equivMapDomain_refl] at e
  rw [show i f = (i.comp (Subalgebra.val ⊤)) ⟨f, Algebra.mem_top⟩ from rfl, e]
  rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isStable_exponentComponent (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hCubeChartsOverPrincipalChart : BallFamilies.CubeChartsOverPrincipalChart k) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) {Φ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hΦi : Desingularization.LogRegularModels.IsCoherentIdeal B.space Φ) (hΦv : B.F.G.IsInvariantIdeal B.space Φ)
    (hΦs : ∀ R'' ∈ B.space, ∀ p', _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember B.c R'' p' → BallFamilies.PreservesCoeffs p'.τ (Φ R'')) (d : ι → ℕ)
    (hcos : ∃ K : ℕ, ∀ R ∈ A.space, ∀ p ∈ A.F.π R, ∀ R'' ∈ B.space, R.map i ≤ R'' → i (p ^ K) * ∏ t, v t ^ d t ∈ Φ R'') :
    A.IsStable (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v Φ d) := by
  have hgen : ∀ R ∈ A.space, ∃ chart S, ∃ g, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A chart g ∧ R ∈ Desingularization.LogRegularModels.spec chart ∧ BirationalAlgebra.IsGeneratedOn chart (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exponentComponent A B i v Φ d) S ∧
      (∀ f ∈ S, BirationalAlgebra.IsHomogeneous A.F.G f) ∧ ∃ f ∈ S, f ≠ 0 := by
    intro R hR
    obtain ⟨chart, g, hA, hRA⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isInvariantPrincipalChart_mem_spec L A hR
    obtain ⟨S, hS, hSh, hSn⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isGeneratedOn_exponentComponent_isHomogeneous L hCubeChartsOverPrincipalChart hc hΦi hΦv d hcos hA
    exact ⟨chart, S, g, hA, hRA, hS, hSh, hSn⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · apply L.idls.loc
    intro R hR
    obtain ⟨chart, S, g, hA, hRA, hS, -, hSn⟩ := hgen R hR
    exact ⟨chart, S, hA.chart, hRA, hS, hSn⟩
  · apply L.idls.inv_loc
    intro R hR
    obtain ⟨chart, S, g, hA, hRA, hS, hSh, -⟩ := hgen R hR
    exact ⟨chart, S, hA.chart, hA.inv, hRA, hS, hSh⟩
  · intro R hR
    obtain ⟨K0, hK0⟩ := hcos
    rw [L.idls.pull_self A.F.var A.F.idl hR]
    intro p hp
    have hpR : p ∈ R := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.apply_subset_of_isCoherentIdeal L A.F.var A.F.idl hR hp
    exact ⟨hpR, K0, mem_spanIn_of_mem ⟨R.pow_mem hpR _, fun R'' hR'' hle => hK0 R hR p hp R'' hR'' hle⟩⟩
  · intro m hm R hR p hp f hf α
    apply L.icl.span.2.2.1
    apply mem_spanIn_of_mem
    have hkeep := (FC.chainProperties.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
    refine ⟨hkeep f hf.1 α, fun R'' hR'' hle => ?_⟩
    obtain ⟨m', hm', hrel⟩ := forall₂_exists_of_mem_left hc.lifts hm
    have hl := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.isLocalSubalgebra_of_mem L B.F.var hR''
    have hS := isLocalSubalgebra_comap i hl
    have hRS : R ≤ R''.comap i := fun x hx => hle ⟨x, hx, rfl⟩
    have hpS : p ∈ m.presentationsAt (R''.comap i) := by
      obtain ⟨idx, rfl, R₀, hR₀, hdom⟩ := hp
      obtain ⟨R3, ⟨hCentreMem, hd3⟩, -⟩ := L.base.centre hS ((_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hR₀).trans (hdom.1.trans hRS))
      exact ⟨idx, rfl, R3, hCentreMem, hd3⟩
    obtain ⟨p', hp', hind⟩ := (hrel R'' hR'').2 p hpS
    obtain ⟨β, hβ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_coeff_expand_mul_monomial_eq hind f d α
    have := hΦs R'' hR'' p' (Or.inr ⟨m', hm', hp'⟩) _ (hf.2 R'' hR'' hle) β
    rwa [hβ] at this
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
