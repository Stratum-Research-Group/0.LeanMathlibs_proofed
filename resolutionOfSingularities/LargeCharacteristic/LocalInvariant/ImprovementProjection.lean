import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem improvementProjection_isProjection (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (hrad : maximalIdeal D ≤ (projectionIdeal D φ).radical) {x : D}
    (hx : x ∈ maximalIdeal D) (c : Fin n → ResidueField D) {d : ℕ}
    (hxd : x ^ d ∈ Ideal.span (Set.range fun j : Fin n =>
      φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x))
    (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D)
    (hΦC : Φ.comp MvPowerSeries.C = φ.comp MvPowerSeries.C)
    (hΦX : ∀ j, Φ (MvPowerSeries.X j) = φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x) :
    IsProjection D Φ := by
  have : IsNoetherianRing D := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  let t : Fin n → D := fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x
  have htm : ∀ j, t j ∈ maximalIdeal D := fun j => by
    have : IsLocalHom φ := hφ.isLocalHom
    have hX : (MvPowerSeries.X j : MvPowerSeries (Fin n) (ResidueField D)) ∈
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) :=
      seriesMaximalIdeal_eq (σ := Fin n) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal j
    exact Ideal.sub_mem _ (map_nonunit φ _ hX) (Ideal.mul_mem_left _ _ hx)
  have hdim : ringKrullDim D = n := by
    obtain ⟨n₀, ψ, hψ, htfψ⟩ := hD.exists_projection
    exact unmixed_ringKrullDim hφ (unmixed_isTorsionFreeVia hψ htfψ hφ)
  have hJm : Ideal.span (Set.range t) ≤ maximalIdeal D :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact htm j)
  have hprim : (Ideal.span (Set.range t)).radical = maximalIdeal D := by
    apply le_antisymm
    · exact (Ideal.radical_mono hJm).trans_eq (maximalIdeal.isMaximal D).isPrime.radical
    · refine hrad.trans ?_
      have hxr : x ∈ (Ideal.span (Set.range t)).radical := ⟨d, hxd⟩
      have hle : projectionIdeal D φ ≤ (Ideal.span (Set.range t)).radical := by
        rw [projectionIdeal, Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        have hsplit : φ (MvPowerSeries.X j) = t j + φ (MvPowerSeries.C (c j)) * x := by
          simp only [t]; ring
        show φ (MvPowerSeries.X j) ∈ _
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩))
          (Ideal.mul_mem_left _ _ hxr)
      exact (Ideal.radical_mono hle).trans_eq (Ideal.radical_idem _)
  have hι : ∀ c', residue D ((φ.comp MvPowerSeries.C) c') = c' := fun c' =>
    hφ.residue_apply_C c'
  obtain ⟨hfin, hinj⟩ :=
    cohen_finite_injective (φ.comp MvPowerSeries.C) hι hdim t htm hprim Φ hΦC hΦX
  refine ⟨hinj, ⟨fun a ha => ?_⟩, fun c' => ?_, hfin⟩
  · by_contra hna
    have ham : a ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := hna
    have hmap : (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map Φ ≤
        maximalIdeal D := by
      rw [mvPowerSeries_maximalIdeal_eq, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hΦX]
      exact htm j
    exact (maximalIdeal.isMaximal D).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hmap (Ideal.mem_map_of_mem Φ ham)) ha)
  · have h1 := RingHom.congr_fun hΦC c'
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    exact hφ.residue_apply_C c'

end LocalInvariant

end LargeCharacteristic

end
