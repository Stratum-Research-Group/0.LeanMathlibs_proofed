import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IntegralClosureIdealNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') (S : Subalgebra vk.integer K') (x : K) : IsUnitIn (S.comap (i.restrictScalars vk.integer)) x ↔ IsUnitIn S (i x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero i).2 h2, by have : i x⁻¹ ∈ S := h3; rwa [map_inv₀] at this⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i x⁻¹ ∈ S
    rwa [map_inv₀]

def restrictPoint (i : K →ₐ[k] K') (z : SeminormPoint vk K') : SeminormPoint vk K where
  R := z.R.comap (i.restrictScalars vk.integer)
  v := fun x => z.v (i x)
  junk := fun x hx => z.junk (i x) hx
  nonneg := fun x => z.nonneg (i x)
  one := by simp only [map_one]; exact z.one
  mul := fun x hx y hy => by simp only [map_mul]; exact z.mul _ hx _ hy
  add := fun x hx y hy => by simp only [map_add]; exact z.add _ hx _ hy
  triv := by simp only [AlgHom.commutes]; exact z.triv
  supp := fun x hx => by rw [isUnitIn_comap_iff]; exact z.supp (i x) hx

theorem isRestriction_restrictPoint (i : K →ₐ[k] K') (z : SeminormPoint vk K') : IsRestriction i z (restrictPoint i z) := ⟨rfl, fun _ => rfl⟩

theorem coeff_mapDomain_rename_map {σ σ' : Type} (i : K →ₐ[k] K') (e : σ → σ') (he : Function.Injective e)
    (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F)) = i (coeff d F) := by
  have hex : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = Finsupp.mapDomain e d := ⟨d, rfl⟩
  unfold Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename
  rw [show ∀ g : (σ' →₀ ℕ) → K', coeff (Finsupp.mapDomain e d) (g : MvPowerSeries σ' K') =
    g (Finsupp.mapDomain e d) from fun g => rfl, dif_pos hex, MvPowerSeries.coeff_map]
  rw [Finsupp.mapDomain_injective he hex.choose_spec]
  rfl

theorem gaussNorm_rename_map_of_isRestriction {σ σ' : Type} {i : K →ₐ[k] K'} {z : SeminormPoint vk K'} {w : SeminormPoint vk K} (h : IsRestriction i z w)
    (e : σ → σ') (he : Function.Injective e) {F : MvPowerSeries σ K} (hb : ∀ d, w.v (coeff d F) ≤ 1) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm z (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := by
  have hbdd : BddAbove (Set.range fun d => w.v (coeff d F)) := ⟨1, by rintro _ ⟨d, rfl⟩; exact hb d⟩
  have hnn : 0 ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := (w.nonneg _).trans (le_ciSup hbdd 0)
  have hle : ∀ d', z.v (coeff d' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F))) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := by
    intro d'
    rcases coeff_rename_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom F) d' with h0 | ⟨d₀, h0⟩
    · rw [h0, toFun_zero]; exact hnn
    · rw [h0, MvPowerSeries.coeff_map]
      show z.v (i _) ≤ _
      rw [← h.2]; exact le_ciSup hbdd d₀
  apply le_antisymm (ciSup_le hle)
  refine ciSup_le fun d => ?_
  have : z.v (coeff (Finsupp.mapDomain e d) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F))) ≤
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm z (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F)) :=
    le_ciSup (f := fun d' => z.v (coeff d' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e (MvPowerSeries.map i.toRingHom F))))
      ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F, by rintro _ ⟨d', rfl⟩; exact hle d'⟩ _
  rwa [coeff_mapDomain_rename_map i e he, ← h.2] at this

theorem gaussNorm_C_mul_one_add_X {σ : Type} [DecidableEq σ] (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) (j : σ) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C x * (1 + X j) : MvPowerSeries σ K) = w.v x := by
  have hne : (0 : σ →₀ ℕ) ≠ Finsupp.single j 1 := fun h => by
    have := congrArg (fun f => f j) h; simp at this
  have hc : ∀ d, coeff d (C x * (1 + X j) : MvPowerSeries σ K) = 0 ∨
      coeff d (C x * (1 + X j) : MvPowerSeries σ K) = x := by
    intro d
    rw [MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
    by_cases h0 : d = 0
    · subst h0
      right; simp [hne]
    · by_cases h1 : d = Finsupp.single j 1
      · right; simp [h0, h1]
      · left; simp [h0, h1]
  have hle : ∀ d, w.v (coeff d (C x * (1 + X j) : MvPowerSeries σ K)) ≤ w.v x := fun d => by
    rcases hc d with h | h
    · rw [h, toFun_zero]; exact w.nonneg x
    · rw [h]
  apply le_antisymm (ciSup_le hle)
  have := le_ciSup (f := fun d => w.v (coeff d (C x * (1 + X j) : MvPowerSeries σ K)))
    ⟨w.v x, by rintro _ ⟨d, rfl⟩; exact hle d⟩ 0
  have h0 : coeff 0 (C x * (1 + X j) : MvPowerSeries σ K) = x := by
    rw [MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
    simp [hne]
  rw [h0] at this; exact this
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
