import Desingularization.SemistableReduction.PolydiscInvariance.InvariantPrincipalCharts
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeChartMonomialDivision
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Submodule
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R :=
  ((L.base.spec_iff.1 h).2).1

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

structure _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (A0 : Subalgebra k A.K) (g : A.K) : Prop where
  chart : Desingularization.LogRegularModels.IsAffineChart A0
  sub : Desingularization.LogRegularModels.spec A0 ⊆ A.space
  inv : A.F.G.IsInvariant A0
  gmem : g ∈ A0
  g0 : g ≠ 0
  hom : BirationalAlgebra.IsHomogeneous A.F.G g
  pi : ∀ R ∈ Desingularization.LogRegularModels.spec A0, A.F.π R = Desingularization.LogRegularModels.spanIn R {g}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.exists_isInvariantPrincipalChart_mem_spec (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {R : Subalgebra k A.K} (hR : R ∈ A.space) :
    ∃ A0 g, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.IsInvariantPrincipalChart A A0 g ∧ R ∈ Desingularization.LogRegularModels.spec A0 := by
  classical
  obtain ⟨A1, hA1c, hA1i, hRA1, hA1X⟩ := A.F.inv R hR
  obtain ⟨S, hSf, ⟨hSA, hSgen⟩, hShom, hSnz, ⟨s0, hs0⟩⟩ :=
    L.idls.inv_fin A.F.idl A.F.πinv hA1c hA1i hA1X
  have hRl : BirationalAlgebra.IsLocalSubalgebra R := (L.base.spec_iff.1 hRA1).1
  obtain ⟨g0, hg0⟩ := A.pp R hR
  have eR : A.F.π R = Desingularization.LogRegularModels.spanIn R S := hSgen R hRA1
  have hg00 : g0 ≠ 0 := by
    rintro rfl
    have : s0 ∈ Desingularization.LogRegularModels.spanIn R ({0} : Set A.K) := by rw [← hg0, eR]; exact mem_spanIn_of_mem hs0
    obtain ⟨r, -, e⟩ := mem_spanIn_singleton_iff.1 this
    exact hSnz s0 hs0 (by rw [e, mul_zero])
  obtain ⟨t, htS, ht0, et⟩ := L.base.gen_of_princ hRl hg00 (eR.symm.trans hg0)
  have hden : ∀ s ∈ S, ∃ h ∈ A1, BirationalAlgebra.IsHomogeneous A.F.G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ h * s ∈ Desingularization.LogRegularModels.spanIn A1 {t} := by
    intro s hs
    have hsR : s ∈ Desingularization.LogRegularModels.spanIn R {t} := by rw [← et]; exact mem_spanIn_of_mem hs
    exact L.grad.denom hA1i hRA1 (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hShom t htS)
      (hShom s hs) hsR
  choose! hf hfA hfH hfU hfs using hden
  set T := hSf.toFinset
  set H := ∏ s ∈ T, hf s
  have hHA : H ∈ A1 :=
    Subalgebra.prod_mem _ (fun s hs => hfA s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHH : BirationalAlgebra.IsHomogeneous A.F.G H := Finset.prod_induction _ _ (fun _ _ => isHomogeneous_mul) (isHomogeneous_one _)
    (fun s hs => hfH s ((Set.Finite.mem_toFinset hSf).1 hs))
  have hHU : Desingularization.LogRegularModels.IsUnitIn R H := Finset.prod_induction _ _ (fun _ _ => isUnitIn_mul) (isUnitIn_one R)
    (fun s hs => hfU s ((Set.Finite.mem_toFinset hSf).1 hs))
  obtain ⟨hA0c, hA0s⟩ := L.base.away_chart hA1c hHA hHU.2.1
  refine ⟨BirationalAlgebra.away A1 H, t, ⟨hA0c, ?_, ?_, ?_, ht0, hShom t htS, ?_⟩, ?_⟩
  · rw [hA0s]; exact fun R' hR' => hA1X hR'.1
  · exact L.grad.adjoin hA1i (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact isHomogeneous_inv hHH)
  · exact Algebra.subset_adjoin (Or.inl (hSA htS))
  · intro R' hR'
    rw [hA0s] at hR'
    obtain ⟨hR'1, hR'H⟩ := hR'
    have hle := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents.le_of_mem_spec L hR'1
    rw [hSgen R' hR'1]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset
      intro s hs
      have hsT : s ∈ T := (Set.Finite.mem_toFinset hSf).2 hs
      have hH : H = hf s * ∏ x ∈ T.erase s, hf x := (Finset.mul_prod_erase T hf hsT).symm
      have hs0 : hf s ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, zero_mul])
      have hp0 : (∏ x ∈ T.erase s, hf x) ≠ 0 := fun h0 => hR'H.2.1 (by rw [hH, h0, mul_zero])
      have hU : Desingularization.LogRegularModels.IsUnitIn R' (hf s) := by
        refine ⟨hle (hfA s hs), hs0, ?_⟩
        have e : (hf s)⁻¹ = (∏ x ∈ T.erase s, hf x) * H⁻¹ := by
          rw [hH, mul_inv, mul_comm (hf s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        rw [e]
        exact R'.mul_mem (hle (Subalgebra.prod_mem _ (fun x hx => hfA x
          ((Set.Finite.mem_toFinset hSf).1 (Finset.mem_of_mem_erase hx))))) hR'H.2.2
      obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (spanIn_subset_spanIn_of_le hle (hfs s hs))
      refine mem_spanIn_singleton_iff.2 ⟨(hf s)⁻¹ * r, R'.mul_mem hU.2.2 hr, ?_⟩
      rw [mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hU.2.1, one_mul]
    · exact spanIn_mono (Set.singleton_subset_iff.2 htS)
  · rw [hA0s]; exact ⟨hRA1, hHU⟩
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
