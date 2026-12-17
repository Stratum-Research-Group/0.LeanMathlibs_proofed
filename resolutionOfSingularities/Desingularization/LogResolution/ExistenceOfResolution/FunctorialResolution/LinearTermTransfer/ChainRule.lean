import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.LinearPartIdentities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.LinearTerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.ChainRule
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.isDomain_of_perfectValuation (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain O := by
  have h1 : (1 : O) ≠ 0 := fun h => by
    have := congrArg Vp.v h; rw [map_one, map_zero] at this; exact one_ne_zero this
  have : Nontrivial O := ⟨⟨1, 0, h1⟩⟩
  have : NoZeroDivisors O := ⟨fun {a b} hab => by
    have := congrArg Vp.v hab
    rw [map_mul, map_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact Or.inl (Vp.eq_zero a h)
    · exact Or.inr (Vp.eq_zero b h)⟩
  exact NoZeroDivisors.to_isDomain O

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.isDomain_wittVector (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : IsDomain (WittVector p O) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.isDomain_of_perfectValuation Vp
  infer_instance

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix {n₂ n'' : ℕ} {S₂ S'' : Type u} [CommRing S₂] [CommRing S''] {C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂}
    {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n'' S''} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₂ C'') (j'' : S'' →+* WittVector p O)
    (J'' : S'' →+* MvPowerSeries (Fin n'') (WittVector p O)) :
    Matrix (Fin n₂) (Fin n'') (WittVector p O) :=
  Matrix.of fun l i => if l ∈ C₂.xs then (Φ.a l i : WittVector p O) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.u l) i * Ring.inverse (j'' (Φ.u l))
    else _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ (C₂.coord l)) i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_chain_rule_mod {n₂ n'' : ℕ} {S₂ S'' : Type u} [CommRing S₂] [CommRing S''] {C₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₂ S₂}
    {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n'' S''} (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C₂ C'') (j₂ : S₂ →+* WittVector p O) (j'' : S'' →+* WittVector p O)
    (Jg₂ : S₂ →+* MvPowerSeries (Fin n₂) (WittVector p O)) (hJ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C₂ j₂ Jg₂)
    (J'' : S'' →+* MvPowerSeries (Fin n'') (WittVector p O)) (hJ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C'' j'' J'')
    (𝔞 : Ideal (WittVector p O))
    (hcong : ∀ s, j₂ s - j'' (Φ.Φ s) ∈ 𝔞) (h : S₂) (i : Fin n'') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ h) i - ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ h l * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix Φ j'' J'' l i ∈ 𝔞 := by
  classical
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix Φ j'' J''
  set q := Ideal.Quotient.mk 𝔞
  have hq : ∀ s, q (j'' (Φ.Φ s)) = q (j₂ s) := fun s => (Ideal.Quotient.eq.mpr (hcong s)).symm
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.derivation_ext_of_coordinates C₂ (q.comp j₂) (fun s => q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ s) i))
    (fun s => q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ s l * M l i))
    (fun x y => by simp only [map_add]; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, map_add])
    (fun x y => by
      simp only [map_mul, RingHom.comp_apply]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1, map_add, map_mul, map_mul, hq, hq]; ring)
    (fun x y => by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_add, add_mul, Finset.sum_add_distrib, map_add])
    (fun x y => by
      simp only [RingHom.comp_apply]
      have : ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (x * y) l * M l i =
          j₂ x * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ y l * M l i + j₂ y * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ x l * M l i := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ₂.1, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, map_add, map_mul, map_mul])
    (fun k => by
      have hsum : ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (C₂.coord k) l * M l i = j₂ (C₂.logCoordOrOne k) * M k i := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_coordinate hJ₂]
        rw [Finset.sum_eq_single k (fun b _ hb => by rw [if_neg (Ne.symm hb), zero_mul]) (by simp), if_pos rfl]
      change q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ (C₂.coord k)) i) = q (∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (C₂.coord k) l * M l i)
      rw [hsum]
      by_cases hk : k ∈ C₂.xs
      · have hMk : M k i = (Φ.a k i : WittVector p O) + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.u k) i * Ring.inverse (j'' (Φ.u k)) := by
          simp only [M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix, Matrix.of_apply, if_pos hk]
        have hu : IsUnit (j'' (Φ.u k)) := (Φ.u_unit k).map j''
        have hlin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ (C₂.coord k)) i = j'' (Φ.Φ (C₂.coord k)) * M k i := by
          rw [Φ.hx k hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullbackBounds.linearPart_mul hJ''.1,
            _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.linearTerm_monomial hJ'' (Φ.a k) (fun m hm => Φ.a_zero k m hm) i, hMk, map_mul]
          have hinv : j'' (Φ.u k) * Ring.inverse (j'' (Φ.u k)) = 1 := Ring.mul_inverse_cancel _ hu
          linear_combination (-(j'' (∏ l, C''.coord l ^ Φ.a k l) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.u k) i)) * hinv
        have hν : C₂.logCoordOrOne k = C₂.coord k := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_pos hk]
        rw [hlin, map_mul, map_mul, hq, hν]
      · have hMk : M k i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J'' (Φ.Φ (C₂.coord k)) i := by
          simp only [M, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.chainMatrix, Matrix.of_apply, if_neg hk]
        have hν : C₂.logCoordOrOne k = 1 := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne; rw [if_neg hk]
        rw [hν, map_one, one_mul, hMk]) h
  exact Ideal.Quotient.eq.mp key

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.ChainRule
