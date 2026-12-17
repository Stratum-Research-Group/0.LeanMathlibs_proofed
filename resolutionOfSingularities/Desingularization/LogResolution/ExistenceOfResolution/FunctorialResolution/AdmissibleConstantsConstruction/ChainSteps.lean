import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.BoundaryNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.LocallyPrincipalComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPowers.UniformExponent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCompositionPullback.PrincipalChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
open AlgebraicGeometry CategoryTheory

universe u

section

variable {X : Scheme.{u}} (Tw : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IsCompatibleChain {R : Type u} [CommRing R] (ρs : ∀ i, Spec (CommRingCat.of R) ⟶ Tw.Y i) : Prop :=
  ∀ i, ρs (i + 1) ≫ Tw.π i = ρs i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.compatibleChain_comp_projection {R : Type u} [CommRing R] (ρs : ∀ i, Spec (CommRingCat.of R) ⟶ Tw.Y i) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IsCompatibleChain Tw ρs) :
    ∀ j, ρs j ≫ Tw.p j = ρs 0 ≫ Tw.p 0
  | 0 => rfl
  | j + 1 => by rw [← Tw.π_p j, ← Category.assoc, h j, compatibleChain_comp_projection ρs h j]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocallyPrincipalNonZeroDivisor_top (Y : Scheme.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (⊤ : Y.IdealSheafData) := by
  intro x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, 1, hxU, Submonoid.one_mem _, by simp [Ideal.span_singleton_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isBlowupAlong_top_of_isIso {X' : Scheme.{u}} (f : X' ⟶ X) [IsIso f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong f ⊤ := by
  refine ⟨by rw [Scheme.IdealSheafData.comap_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.isLocallyPrincipalNonZeroDivisor_top _, fun W g _ => ?_⟩
  refine ⟨g ≫ inv f, by simp, fun h hh => ?_⟩
  rw [← hh]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.support_pow_subset {Y : Scheme.{u}} (I : Y.IdealSheafData) : ∀ n : ℕ, ((I ^ n).support : Set Y) ⊆ I.support
  | 0 => by rw [pow_zero]; intro y hy; exact absurd hy (by simp [show (1 : Y.IdealSheafData) = ⊤ from rfl])
  | n + 1 => by
    rw [pow_succ, Scheme.IdealSheafData.support_mul]
    rintro y (hy | hy)
    · exact support_pow_subset I n hy
    · exact hy

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.exists_blowupCenter_step [IsNoetherian X] (hred : IsReduced X) (Bu : Set X) (hBc : IsClosed Bu) (hBn : IsNowhereDense Bu)
    (j : ℕ) (K : X.IdealSheafData) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (Tw.p j) K) (hKs : (K.support : Set X) ⊆ Bu)
    (hcs : IsNowhereDense ((Tw.c j).support : Set (Tw.Y j))) (hcB : ((Tw.c j).support : Set (Tw.Y j)) ⊆ Tw.p j ⁻¹' Bu)
    [QuasiCompact (Tw.p j)] :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ K' : X.IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (Tw.p (j + 1)) K' ∧ (K'.support : Set X) ⊆ Bu ∧
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
        (ρ : Spec (CommRingCat.of O) ⟶ Tw.Y j),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρ ≫ Tw.p j) K' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp (ρ ≫ Tw.p j) K ^ d * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.idealNormAt Vp ρ (Tw.c j) := by
  obtain ⟨d1, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupComposition.blowup_comp_of_comap_of_stable _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.kernel_of_pow_mul_stable X (Tw.Y j) (Tw.Y (j + 1)) (Tw.p j) (Tw.π j) K (Tw.c j)
    hred (hBn.mono hKs) hcs hK (Tw.blowup j)
  obtain ⟨d2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.comap_kernel_of_pow_mul_eq X (Tw.Y j) (Tw.p j) K (Tw.c j) hred (hBn.mono hKs) hK
  refine ⟨max d1 d2, fun d hd => ⟨Scheme.Hom.ker (((K.comap (Tw.p j)) ^ d * Tw.c j).subschemeι ≫ Tw.p j), ?_, ?_, ?_⟩⟩
  · rw [← Tw.π_p j]; exact h1 d (le_of_max_le_left hd)
  · rw [Scheme.Hom.support_ker]
    refine closure_minimal ?_ hBc
    rintro _ ⟨y, rfl⟩
    have hy : (((K.comap (Tw.p j)) ^ d * Tw.c j).subschemeι).base y ∈
        (((K.comap (Tw.p j)) ^ d * Tw.c j).support : Set (Tw.Y j)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y, rfl⟩
    rw [Scheme.IdealSheafData.support_mul] at hy
    rw [Scheme.Hom.comp_apply]
    rcases hy with hy | hy
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.support_pow_subset _ d hy
      rw [Scheme.IdealSheafData.support_comap] at this
      exact hKs this
    · exact hcB hy
  · intro O _ _ _ Vp ρ
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_comp, h2 d (le_of_max_le_right hd), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.idealNormAt_comp]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
