import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.TaylorHasseDerivative
import Desingularization.SemistableReduction.LevelSubgroups.LevelTaylorProperties
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

lemma isBdd_hasseDeriv {σ : Type} [Fintype σ] {R : Type u} [NormedField R] [IsUltrametricDist R]
    (I : σ →₀ ℕ) {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I f) := by
  classical
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun J => ?_⟩
  rw [coeff_hasseDeriv, norm_mul]
  have h1 : ‖∏ s, (((J s + I s).choose (I s) : ℕ) : R)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => IsUltrametricDist.norm_natCast_le_one R _)
  calc _ ≤ 1 * C := mul_le_mul h1 (hC _) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

end Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.AnalyticFrameExtension

theorem levelTaylorProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : DiscQuotientKind) : LevelTaylorProperties k p κ := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  have hΦ : ∀ h : Y.S.M, ∃ (h₀ : Y.S₀.M) (f : Y.O), ((h₀ : K) = h) ∧ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = Y.S₀.Φ h₀ ∧
      Y.ξ f = η h := by
    intro h
    have hm : (h : K) ∈ Y.S₀.M := by rw [← Y.M_eq]; exact h.2
    refine ⟨⟨h, hm⟩, ⟨Y.S₀.Φ ⟨h, hm⟩, (Y.O_eq _).2 ⟨_, Y.S₀.vc.contr ⟨h, hm⟩⟩⟩, rfl, rfl, ?_⟩
    exact Y.ξ_L ⟨h, hm⟩ _ rfl
  have hKK : ∀ h : Y.S.M, η h ∈ Y.KKj := by
    intro h
    obtain ⟨_, f, _, _, hf⟩ := hΦ h
    rw [← hf]; exact Y.O_le f
  refine ⟨?_, hKK, ?_⟩
  · intro h x hx
    obtain ⟨h₀, f, hh₀, hf₀, hf⟩ := hΦ h
    let ξ' : Y.O →+* Y.KKj := Y.ξ.codRestrict Y.KKj Y.O_le
    have hxf : x = ξ' f := Subtype.ext (by rw [hx, ← hf]; rfl)
    ext I
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀)) := isBdd_hasseDeriv I ((Y.O_eq _).1 f.2)
    have hT := coeff_taylor_eq_hasseDeriv (p := p) Y.O Y.O_eq Y.ξ (Y.tayj.comp ξ')
      (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
      (fun m hm => by
        have : ξ' ⟨X m, hm⟩ = Y.εj m := Subtype.ext ((Y.εj_eq m ⟨X m, hm⟩ rfl).symm)
        rw [RingHom.comp_apply, this, Y.tayj_ε, ← (Y.εj_eq m ⟨X m, hm⟩ rfl)])
      (fun x => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos) f I ((Y.O_eq _).2 hb)
    rw [hxf, ← RingHom.comp_apply, hT]
    exact (Y.Φ_eq h₀ h I ⟨_, (Y.O_eq _).2 hb⟩ hh₀.symm (by show Desingularization.SemistableReduction.AffinoidFrames.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = _; rw [hf₀])).symm
  · intro x hx
    let incl : Y.Kj →+* Y.KKj := Subfield.inclusion Y.Kj_le
    have hu : ∀ i, Y.tayj (incl (Y.uj i)) = C ((Y.εj (Fin.castLE hj i) : Y.KKj) : P) + X (Fin.castLE hj i) := by
      intro i
      have : incl (Y.uj i) = Y.εj (Fin.castLE hj i) := Subtype.ext (by
        show (Y.uj i : P) = _
        rw [Y.uj_eq i ⟨X (Fin.castLE hj i), (Y.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)⟩ rfl,
          Y.εj_eq _ ⟨X (Fin.castLE hj i), (Y.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)⟩ rfl])
      rw [this, Y.tayj_ε]
    refine forall_supported_of_supported_pBasis (p := p) {m : Fin n | (m : ℕ) < j} Y.tayj (fun i => incl (Y.uj i))
      (fun i => by
        rw [hu]
        exact supported_add _ (supported_C _ _) (supported_X _ (by simp)))
      {x : Y.KKj | (x : P) ∈ Y.Kj} ?_ x hx
    intro y hy
    obtain ⟨a, ha⟩ := Y.opbj.1 ⟨y, hy⟩
    refine ⟨fun I => incl (a I), fun I => (a I).2, ?_⟩
    have : y = incl ⟨y, hy⟩ := rfl
    rw [this, ha, map_sum]
    simp_rw [map_mul, map_prod, map_pow]

end Desingularization.SemistableReduction.AnalyticFrames
