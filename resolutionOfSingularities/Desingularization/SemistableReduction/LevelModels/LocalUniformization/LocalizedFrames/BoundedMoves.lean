import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupStableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentationPowerSeriesExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]

theorem gaussNorm_eq_gaussNorm_toFun (u : SeminormPoint vk K) (F : MvPowerSeries σ K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F = BallFamilies.gaussNorm u.v F := rfl

theorem hasCoeffsIn_mul {z : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ (fun x _ => z.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_add {z : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : HasCoeffsIn (z : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact z.add_mem (hF _) (hG _)

variable {z : Subalgebra vk.integer K} {u : SeminormPoint vk K} (τ : K →ₐ[k] MvPowerSeries σ K)

def IsBoundedMove (z : Subalgebra vk.integer K) (u : SeminormPoint vk K) (τ : K →ₐ[k] MvPowerSeries σ K) (t : ℝ) (x : K) : Prop :=
  HasCoeffsIn (z : Set K) (τ x) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (τ x) ≤ t

theorem gaussNorm_nonneg (FC : FamilyLemmas vk) (hu : u.HasCenter z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : 0 ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F :=
  (FC.gauss.le_gaussNorm (FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu) hF).2.2

theorem gaussNorm_le_one (FC : FamilyLemmas vk) (hu : u.HasCenter z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F ≤ 1 :=
  (FC.gauss.le_gaussNorm (FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu) hF).2.1

theorem le_gaussNorm (FC : FamilyLemmas vk) (hu : u.HasCenter z) {F : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F) (d) :
    u.v (coeff d F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F :=
  (FC.gauss.le_gaussNorm (FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu) hF).1 d

theorem isBoundedMove_one_of_hasCoeffsIn (FC : FamilyLemmas vk) (hu : u.HasCenter z) {x : K} (hx : HasCoeffsIn (z : Set K) (τ x)) : IsBoundedMove z u τ 1 x :=
  ⟨hx, gaussNorm_le_one FC hu hx⟩

theorem isBoundedMove_mono {t t' : ℝ} (h : t ≤ t') {x : K} (hx : IsBoundedMove z u τ t x) : IsBoundedMove z u τ t' x :=
  ⟨hx.1, hx.2.trans h⟩

theorem finset_sum_le_of_isBoundedMulSeminorm {ν : K → ℝ} (h : BallFamilies.IsBoundedMulSeminorm z ν) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ a ∈ s, f a ∈ z) {t : ℝ}
    (ht : 0 ≤ t) (hle : ∀ a ∈ s, ν (f a) ≤ t) : ν (∑ a ∈ s, f a) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, h.zero]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.add _ (hf a (Finset.mem_insert_self a s)) _
      (Subalgebra.sum_mem _ fun b hb => hf b (Finset.mem_insert_of_mem hb))).trans
      (max_le (hle a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) fun b hb => hle b (Finset.mem_insert_of_mem hb)))

theorem gaussNorm_mul_le (FC : FamilyLemmas vk) (hu : u.HasCenter z) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (F * G) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u G := by
  classical
  refine ciSup_le fun d => ?_
  rw [coeff_mul]
  refine finset_sum_le_of_isBoundedMulSeminorm (FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu) _ _ (fun x _ => z.mul_mem (hF _) (hG _))
    (mul_nonneg (gaussNorm_nonneg FC hu hF) (gaussNorm_nonneg FC hu hG)) fun x _ => ?_
  rw [(FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu).mul _ (hF _) _ (hG _)]
  exact mul_le_mul (le_gaussNorm FC hu hF _) (le_gaussNorm FC hu hG _) (u.nonneg _) (gaussNorm_nonneg FC hu hF)

theorem gaussNorm_add_le (FC : FamilyLemmas vk) (hu : u.HasCenter z) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (z : Set K) F)
    (hG : HasCoeffsIn (z : Set K) G) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u (F + G) ≤ max (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u F) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm u G) := by
  refine ciSup_le fun d => ?_
  rw [map_add]
  exact ((FC.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hu).add _ (hF _) _ (hG _)).trans (max_le_max (le_gaussNorm FC hu hF _) (le_gaussNorm FC hu hG _))

theorem isBoundedMove_mul (FC : FamilyLemmas vk) (hu : u.HasCenter z) {t t' : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t' y) : IsBoundedMove z u τ (t * t') (x * y) := by
  refine ⟨by rw [map_mul]; exact hasCoeffsIn_mul hx.1 hy.1, ?_⟩
  rw [map_mul]
  exact (gaussNorm_mul_le FC hu hx.1 hy.1).trans
    (mul_le_mul hx.2 hy.2 (gaussNorm_nonneg FC hu hy.1) ((gaussNorm_nonneg FC hu hx.1).trans hx.2))

theorem isBoundedMove_add (FC : FamilyLemmas vk) (hu : u.HasCenter z) {t : ℝ} {x y : K} (hx : IsBoundedMove z u τ t x)
    (hy : IsBoundedMove z u τ t y) : IsBoundedMove z u τ t (x + y) := by
  refine ⟨by rw [map_add]; exact hasCoeffsIn_add hx.1 hy.1, ?_⟩
  rw [map_add]
  exact (gaussNorm_add_le FC hu hx.1 hy.1).trans (max_le hx.2 hy.2)

theorem isBoundedMove_zero (FC : FamilyLemmas vk) (hu : u.HasCenter z) {t : ℝ} (ht : 0 ≤ t) : IsBoundedMove z u τ t 0 := by
  have h0 : HasCoeffsIn (z : Set K) (τ 0) := by rw [map_zero]; intro d; simp
  refine ⟨h0, ?_⟩
  have : u.v 0 = 0 := (u.supp 0 u.R.zero_mem).2 (fun h => h.2.1 rfl)
  rw [map_zero]
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm
  simp only [map_zero, this, ciSup_const]
  exact ht

theorem isBoundedMove_of_mem_span (FC : FamilyLemmas vk) (hu : u.HasCenter z) {R₀ : Subalgebra vk.integer K}
    (hR₀ : ∀ r ∈ R₀, HasCoeffsIn (z : Set K) (τ r)) {t : ℝ} (ht : 0 ≤ t) {S : Set K} (hS : ∀ x ∈ S, IsBoundedMove z u τ t x) :
    ∀ f ∈ span R₀ S, IsBoundedMove z u τ t f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact isBoundedMove_zero τ FC hu ht
  | add x y _ _ hx hy => exact isBoundedMove_add τ FC hu hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul]
    have := isBoundedMove_mul τ FC hu (isBoundedMove_one_of_hasCoeffsIn τ FC hu (hR₀ r r.2)) hx
    rwa [one_mul] at this
end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ballPresentationProperties (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : BallFamilies.BallPresentationProperties vk :=
  BallFamilies.ballPresentationProperties_of_powerSeriesExtension vk L.taylorPt L.sepBasis L.monoForm L.chartTaylor L.chartGood L.base FC.keep FC.hSeriesExtension FC.extLev
    FC.transLev FC.move_of_level_maps_to_finite_level

theorem exists_isLogTranslation_of_isBallPresentation (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) (i : K →ₐ[k] K') (π : IdealSheaf vk K) {y : Subalgebra vk.integer K}
    (hy : CommutativeAlgebra.IsPoint y) {T : K'} {p : LocalPresentation vk K'} (hp : IsBallPresentation i π y ![T] T p) :
    ∃ (c : LogCoordinates y (π y)) (τ₀ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
      (e : Fin p.N ≃ (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)),
      (∀ f, constantCoeff (τ₀ f) = f) ∧ IsLogTranslation c 1 τ₀ ∧ (∀ f ∈ y, HasCoeffsIn (y : Set K) (τ₀ f)) ∧
      ∀ f d, coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have BF := ballPresentationProperties L FC
  obtain ⟨c, e, hball⟩ := (BF.pres_iff i T π y p).1 hp
  obtain ⟨τ₀, hτ0, hτT, hkeep⟩ := (L.taylorPt K π y hy c).1 1
  have htr : BallFamilies.IsTranslationBy τ₀ (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordIsMonomial c.r c.c c.d) X 1 := by
    intro a
    rcases a with a | a | a
    · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτT.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτT.2.1 a]
    · simp [BallFamilies.logCoords, BallFamilies.logCoordIsMonomial, hτT.2.2 a]
  have hsep : BallFamilies.IsSeparablyGenerated vk (BallFamilies.logCoords c.e c.y c.W) := by
    unfold BallFamilies.IsSeparablyGenerated BallFamilies.logCoords
    intro f
    have := (L.sepBasis K π y hy c).2
    exact @Algebra.IsSeparable.isSeparable _ _ _ _ _ this f
  refine ⟨c, τ₀, e, hτ0, hτT, hkeep (Subalgebra.one_mem _), fun f d => ?_⟩
  exact BF.coef i T (BallFamilies.logCoords c.e c.y c.W) (BallFamilies.logCoordIsMonomial c.r c.c c.d) τ₀ p e hτ0 htr hsep hball f d
end
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
