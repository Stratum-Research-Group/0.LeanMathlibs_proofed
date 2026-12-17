import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RadiusFraction
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleFlatLift
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LevelPresentations
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_formField_subalgebra_equiv {σ : Type} (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField) (Bc : Subalgebra g.vE.integer (MvPowerSeries σ K))
    (W : Subring Bc) (hlev : ∀ (w : W) (d : σ →₀ ℕ), ∃ r ∈ B₁, L.incl r = coeff d ((w : Bc) : MvPowerSeries σ K))
    (hk : ∀ c : kk, ∃ w : W, ((w : Bc) : MvPowerSeries σ K) = C (L.incl (algebraMap kk L.formField c))) :
    ∃ (Bf : Subalgebra kk (MvPowerSeries σ L.formField)) (e : W ≃+* Bf),
      (∀ w, MvPowerSeries.map L.incl ((e w : Bf) : MvPowerSeries σ L.formField) = ((w : Bc) : MvPowerSeries σ K)) ∧
      ∀ b ∈ Bf, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (B₁ : Set L.formField) b := by
  let φ : W →+* MvPowerSeries σ K := Bc.val.toRingHom.comp W.subtype
  have hinj := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.map_injective (σ := σ) L.incl L.incl.injective
  obtain ⟨ρ, hρ⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_lift_of_coeff_mem_range L.incl L.incl.injective φ (fun w d => by
    obtain ⟨r, _, hr⟩ := hlev w d
    exact ⟨r, hr⟩)
  let Bf : Subalgebra kk (MvPowerSeries σ L.formField) :=
    { carrier := Set.range ρ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul ρ a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, ρ.map_add a b⟩
      algebraMap_mem' := fun c => by
        obtain ⟨w, hw⟩ := hk c
        refine ⟨w, hinj ?_⟩
        rw [hρ, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
        exact hw }
  let e : W ≃+* Bf := RingEquiv.ofBijective (ρ.codRestrict Bf fun w => ⟨w, rfl⟩)
    ⟨fun a b hab => by
      have h1 : ρ a = ρ b := congrArg Subtype.val hab
      have h2 : φ a = φ b := by rw [← hρ, ← hρ, h1]
      exact Subtype.ext (Subtype.ext h2), fun b => by
      obtain ⟨w, hw⟩ := b.2
      exact ⟨w, Subtype.ext hw⟩⟩
  refine ⟨Bf, e, fun w => hρ w, ?_⟩
  rintro _ ⟨w, rfl⟩ d
  obtain ⟨r, hr, hrd⟩ := hlev w d
  have : coeff d (ρ w) = r := by
    apply L.incl.injective
    rw [hrd, ← coeff_map, hρ]; rfl
  rw [this]; exact hr

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
