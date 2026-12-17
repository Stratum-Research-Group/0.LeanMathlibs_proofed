import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.Support
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltNormBalls.SmoothIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.NowhereDenseFamilies
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_blowupCenters_family {ι : Type u} [Fintype ι] (Xk : ι → Scheme.{u}) [∀ k, IsNoetherian (Xk k)]
    (hred : ∀ k, IsReduced (Xk k)) (Tw : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups (Xk k)) (Bu : ∀ k, Set (Xk k)) (hBc : ∀ k, IsClosed (Bu k))
    (hBn : ∀ k, IsNowhereDense (Bu k)) (hcs : ∀ k i, IsNowhereDense (((Tw k).c i).support : Set ((Tw k).Y i)))
    (hcB : ∀ k i, (((Tw k).c i).support : Set ((Tw k).Y i)) ⊆ (Tw k).p i ⁻¹' Bu k)
    (hqc : ∀ k i, QuasiCompact ((Tw k).p i)) :
    ∀ j : ℕ, ∃ A : ℕ → ℕ, ∀ k, ∃ K : (Xk k).IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong ((Tw k).p j) K ∧ (K.support : Set (Xk k)) ⊆ Bu k ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
        (ρs : ∀ i, Spec (CommRingCat.of O) ⟶ (Tw k).Y i), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IsCompatibleChain (Tw k) ρs →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρs 0 ≫ (Tw k).p 0) K = ∏ i ∈ Finset.range j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρs i) ((Tw k).c i) ^ A i := by
  intro j
  induction j with
  | zero =>
    refine ⟨fun _ => 0, fun k => ⟨⊤, ?_, ?_, fun O _ _ _ Vp ρs _ => ?_⟩⟩
    · have := (Tw k).p_zero
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isBlowupAlong_top_of_isIso _
    · intro x hx
      exact absurd hx (by simp [Scheme.IdealSheafData.support_top])
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_top, Finset.prod_range_zero]
  | succ j ih =>
    obtain ⟨A, hA⟩ := ih
    choose K hK hKs hKn using hA
    have hst := fun k => @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_blowupCenter_step _ (Tw k) p _ _ (hred k) (Bu k) (hBc k) (hBn k) j (K k) (hK k) (hKs k) (hcs k j)
      (hcB k j) (hqc k j)
    choose d0 hd0 using hst
    refine ⟨fun i => if i < j then A i * Finset.univ.sup d0 else 1, fun k => ?_⟩
    obtain ⟨K', h1, h2, h3⟩ := hd0 k (Finset.univ.sup d0) (Finset.le_sup (Finset.mem_univ k))
    refine ⟨K', h1, h2, fun O _ _ _ Vp ρs hch => ?_⟩
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.compatibleChain_comp_projection (Tw k) ρs hch j
    rw [← e, h3 O Vp (ρs j), e, hKn k O Vp ρs hch, Finset.prod_range_succ]
    simp only [lt_irrefl, if_false, pow_one]
    rw [← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_pos (Finset.mem_range.mp hi), pow_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isNowhereDense_iUnion_fin {X : Type*} [TopologicalSpace X] {s : ℕ} (B : Fin s → Set X)
    (h : ∀ n, IsClosed (B n) ∧ IsNowhereDense (B n)) : IsClosed (⋃ n, B n) ∧ IsNowhereDense (⋃ n, B n) := by
  rw [isClosed_isNowhereDense_iff_compl, Set.compl_iUnion]
  have ho : ∀ n, IsOpen (B n)ᶜ ∧ Dense (B n)ᶜ := fun n => isClosed_isNowhereDense_iff_compl.mp (h n)
  refine ⟨isOpen_iInter_of_finite fun n => (ho n).1, ?_⟩
  rw [← Set.sInter_range]
  exact (Set.finite_range _).dense_sInter (by rintro _ ⟨n, rfl⟩; exact (ho n).1)
    (by rintro _ ⟨n, rfl⟩; exact (ho n).2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isNowhereDense_of_subset_compl {X : Type*} [TopologicalSpace X] {s D : Set X} (hs : IsClosed s) (hD : Dense D)
    (h : s ⊆ Dᶜ) : IsNowhereDense s := by
  rw [hs.isNowhereDense_iff]
  refine Set.eq_empty_of_subset_empty ?_
  have := interior_mono h
  rwa [interior_compl, hD.closure_eq, Set.compl_univ] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.NowhereDenseFamilies
