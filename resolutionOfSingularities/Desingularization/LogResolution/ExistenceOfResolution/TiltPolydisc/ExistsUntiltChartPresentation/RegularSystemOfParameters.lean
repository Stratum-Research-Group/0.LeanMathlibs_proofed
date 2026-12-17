import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularSystemOfParameters
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.cotangentImage_le_span {B : Type u} [CommRing B] [IsLocalRing B] {c : ℕ} (y : Fin c → B)
    (hy : ∀ l, y l ∈ maximalIdeal B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage (Ideal.span (Set.range y)) ≤ Submodule.span (ResidueField B)
      (Set.range fun l => (maximalIdeal B).toCotangent ⟨y l, hy l⟩) := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage, Submodule.span_le]
  rintro _ ⟨⟨a, ha⟩, haL, rfl⟩
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
    (show a ∈ Submodule.span B (Set.range y) from haL)
  have e : (⟨a, ha⟩ : maximalIdeal B) = ∑ l, r l • (⟨y l, hy l⟩ : maximalIdeal B) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
    rw [← hr]; rfl
  show (maximalIdeal B).toCotangent ⟨a, ha⟩ ∈ _
  rw [e, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.isPartOfRegularSystemOfParameters_of_regular_quotient {B : Type u} [CommRing B] [IsRegularLocalRing B] {c : ℕ} (y : Fin c → B)
    (hy : ∀ l, y l ∈ maximalIdeal B) [IsRegularLocalRing (B ⧸ Ideal.span (Set.range y))]
    (hdim : ringKrullDim (B ⧸ Ideal.span (Set.range y)) + (c : WithBot ℕ∞) = ringKrullDim B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters y := by
  classical
  refine ⟨hy, ?_⟩
  set L := Ideal.span (Set.range y) with hLdef
  set V := Submodule.span (ResidueField B)
    (Set.range fun l => (maximalIdeal B).toCotangent ⟨y l, hy l⟩)
  have hL : L ≤ maximalIdeal B := Ideal.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hy l)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.finrank_quot_cotangentImage_le_spanFinrank L hL
  have h2 : ((maximalIdeal (B ⧸ L)).spanFinrank : WithBot ℕ∞) = ringKrullDim (B ⧸ L) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h3 : (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) = ringKrullDim B :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace B).1 inferInstance
  have h4 := Submodule.finrank_quotient_add_finrank (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage L)
  have h5 : Module.finrank _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.cotangentImage L) ≤ Module.finrank _ V :=
    Submodule.finrank_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.cotangentImage_le_span y hy)
  have h6 : Module.finrank (ResidueField B) V ≤ c := by
    have := finrank_range_le_card (R := ResidueField B)
      (fun l => (maximalIdeal B).toCotangent ⟨y l, hy l⟩)
    rw [Fintype.card_fin] at this; exact this
  have h7 : (maximalIdeal (B ⧸ L)).spanFinrank + c =
      Module.finrank (ResidueField B) (CotangentSpace B) := by
    have : (((maximalIdeal (B ⧸ L)).spanFinrank + c : ℕ) : WithBot ℕ∞) =
        (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) := by
      rw [h3, ← hdim, ← h2]; push_cast; rfl
    exact_mod_cast this
  have hV : Module.finrank (ResidueField B) V = c := by omega
  rw [linearIndependent_iff_card_eq_finrank_span]
  simpa [Set.finrank] using hV.symm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.RegularSystemOfParameters
