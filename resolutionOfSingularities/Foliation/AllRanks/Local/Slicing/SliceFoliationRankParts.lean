import Foliation.AllRanks.Local.Slicing.SliceLemmaParts

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceFoliationFinrankEq : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
    Module.finrank (P.sliceField jH) (P.sliceFoliation jH) = ρ - 1

def SliceLogDerivationsLift : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
    ∀ zbs : Fin P.chart.r ⊕ Fin D.numBoundary → P.sliceScaledNormalization jH, (∀ b, (zbs b : EH) = P.sliceScaledBoundary jH b) →
        (∀ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∃ θ ∈ P.sliceTangentDerivations, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z))

def LogDerivationsRestrictToSlice : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
      ∃ zbs : Fin P.chart.r ⊕ Fin D.numBoundary → P.sliceScaledNormalization jH, (∀ b, (zbs b : EH) = P.sliceScaledBoundary jH b) ∧
        ∀ θ ∈ P.sliceTangentDerivations, ∃ δ ∈ logFoliationOn (P.sliceField jH) (P.sliceFoliation jH) (P.sliceScaledNormalization jH) zbs, ∀ z, ∀ hz : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, ∀ h : z ∈ P.chart.R,
          ((δ ⟨jH ⟨z, h⟩, ⟨⟨z, h⟩, hz, rfl⟩⟩ : P.sliceScaledNormalization jH) : EH) = P.sliceMapExtendByZero jH (θ z)

theorem sliceFoliationRankAndSaturation_of_parts (ha : SliceFoliationFinrankEq k Ω) (hb1 : SliceLogDerivationsLift k Ω) (hb2 : LogDerivationsRestrictToSlice k Ω) : SliceFoliationRankAndSaturation k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hj
  obtain ⟨zbs, hzbs, h2⟩ := hb2 n ρ E D P hP hGG EH jH hj
  exact ⟨ha n ρ E D P hP hGG EH jH hj, zbs, hzbs, hb1 n ρ E D P hP hGG EH jH hj zbs hzbs, h2⟩

end Foliation.AllRanks.Local.Slicing
