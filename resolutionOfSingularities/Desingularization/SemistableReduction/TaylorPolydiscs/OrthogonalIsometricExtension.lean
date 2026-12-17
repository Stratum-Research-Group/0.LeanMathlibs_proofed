import Desingularization.SemistableReduction.TaylorPolydiscs.MvPowerSeriesCardinality
import Desingularization.SemistableReduction.TaylorPolydiscs.AlgEquivOfCloseElements
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

theorem exists_isIsometric_ringHom_extend_orthogonal {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
    [IsUltrametricDist Q] (hP : IsMaximalValuedField P) (hQ : IsMaximalValuedField Q) (hTM : TensorNormMultiplicative.{u}) (hUE : SmallExtensionEmbeds.{u})
    (E : Type u) [NormedField E] [IsUltrametricDist E] (iE : P →+* E) (hiE : IsIsometric iE)
    (i : P →+* Q) (hi : IsIsometric i) {d : ℕ} (x : Fin d → E)
    (hx : ∀ (c : Fin d → P) s, ‖c s‖ ≤ ‖∑ s', iE (c s') * x s'‖)
    (c' : Fin d → Q) (κ : Cardinal.{u}) (hEκ : #E ≤ κ) (hPκ : #P ≤ κ) (hωκ : ℵ₀ ≤ κ)
    (hκ : κ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) :
    ∃ ξ : E →+* Q, IsIsometric ξ ∧ (∀ c, ξ (iE c) = i c) ∧
      ∀ s, ‖c' s‖ ≤ ‖∑ s', c' s' * ξ (x s')‖ := by
  classical
  set N : Subfield Q := Subfield.closure (Set.range i ∪ Set.range c') with hN
  let j : P →+* N := i.codRestrict N fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hj : IsIsometric j := fun c => hi c
  obtain ⟨H, _, _, a, b, ha, hb, hab, hcard, horth⟩ := hTM P E N iE j hP hiE hj
  have hNκ : #N ≤ κ := by
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ hωκ)
    refine (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hωκ ?_ ?_)
    · exact Cardinal.mk_range_le.trans hPκ
    · exact (Set.finite_range c').lt_aleph0.le.trans hωκ
  have hHκ : #H ≤ κ := hcard.trans (max_le hωκ (max_le hEκ hNκ))
  obtain ⟨ι, hι, hιb⟩ := hUE Q hQ N H N.subtype b (fun x => rfl) hb (hωκ.trans_lt hκ)
    (hHκ.trans_lt hκ)
  refine ⟨ι.comp a, fun y => by simp [hι (a y), ha y], fun c => ?_, fun s => ?_⟩
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hab, hιb]; rfl
  · let cN : Fin d → N := fun s => ⟨c' s, Subfield.subset_closure (Or.inr ⟨s, rfl⟩)⟩
    have h1 := horth d x hx cN s
    have h2 : ‖∑ s', b (cN s') * a (x s')‖ = ‖∑ s', c' s' * (ι.comp a) (x s')‖ := by
      rw [← hι, map_sum]
      simp only [map_mul, hιb, RingHom.coe_comp, Function.comp_apply]
      rfl
    rw [h2] at h1
    exact h1

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
