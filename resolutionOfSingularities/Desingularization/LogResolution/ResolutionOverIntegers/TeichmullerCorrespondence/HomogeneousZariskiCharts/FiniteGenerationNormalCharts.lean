import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpecAdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseOfSpecSubset
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneityOfSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_spec_of_le_of_le {A B R : Subalgebra Λ K} (hBA : B ≤ A) (hAR : A ≤ R) (hR : R ∈ spec B) : R ∈ spec A := by
  obtain ⟨hL, -, hfr⟩ := mem_spec_iff_isLocalSubalgebra.1 hR
  refine mem_spec_iff_isLocalSubalgebra.2 ⟨hL, hAR, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, e⟩ := hfr x hx
  exact ⟨a, hBA ha, b, hBA hb, hu, e⟩

theorem isIntegral_of_le {C C' : Subalgebra Λ K} (h : C ≤ C') {x : K} (hx : IsIntegral C x) : IsIntegral C' x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

variable [FaithfulSMul Λ K] in
theorem mem_of_isIntegral_of_isNormalVariety {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) :
    ∀ x : K, IsIntegral R x → x ∈ R := by
  obtain ⟨⟨S, -, -, hch, hWS⟩, -⟩ := hW
  rw [hWS] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_of_isIntegral hp (hch A hA).2.2

theorem exists_eq_div_of_mem_spec {W : PointSpace Λ K} (hW : IsNormalVariety W) {B R : Subalgebra Λ K} (hR : R ∈ spec B) (hRW : R ∈ W) :
    ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := by
  intro x
  obtain ⟨⟨S, -, -, hch, hWS⟩, -⟩ := hW
  rw [hWS] at hRW
  simp only [Set.mem_iUnion] at hRW
  obtain ⟨D, hD, hRD⟩ := hRW
  obtain ⟨d₁, hd₁, d₂, hd₂, hd0, rfl⟩ := (hch D hD).2.1 x
  obtain ⟨-, hDR, -⟩ := mem_spec_iff_isLocalSubalgebra.1 hRD
  obtain ⟨-, -, hfr⟩ := mem_spec_iff_isLocalSubalgebra.1 hR
  obtain ⟨a₁, ha₁, s₁, hs₁, hu₁, e₁⟩ := hfr d₁ (hDR hd₁)
  obtain ⟨a₂, ha₂, s₂, hs₂, hu₂, e₂⟩ := hfr d₂ (hDR hd₂)
  have ha₂0 : a₂ ≠ 0 := by rintro rfl; apply hd0; rw [e₂, zero_div]
  refine ⟨a₁ * s₂, B.mul_mem ha₁ hs₂, s₁ * a₂, B.mul_mem hs₁ ha₂, mul_ne_zero hu₁.2.1 ha₂0, ?_⟩
  rw [e₁, e₂, div_div_div_eq, mul_comm s₁ a₂]

variable [FaithfulSMul Λ K] in
theorem isNormalAffineChart_of_fg_of_spec_subset {W : PointSpace Λ K} (hW : IsNormalVariety W) {B : Subalgebra Λ K} (hFG : B.FG)
    (hfr : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) (hsub : spec B ⊆ W) : IsNormalAffineChart B := by
  refine ⟨hFG, hfr, fun x hx => ?_⟩
  have hle : Algebra.adjoin Λ ((B : Set K) ∪ {x}) ≤ B := by
    apply Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductStructureOfCharts.le_of_spec_subset
    intro R hR
    have hBR := (mem_spec_iff_isLocalSubalgebra.1 hR).2.1
    have hxR : x ∈ R := mem_of_isIntegral_of_isNormalVariety hW (hsub hR) x (isIntegral_of_le hBR hx)
    exact mem_spec_of_le_of_le (fun y hy => Algebra.subset_adjoin (Or.inl hy))
      (Algebra.adjoin_le (Set.union_subset hBR (Set.singleton_subset_iff.2 hxR))) hR
  exact hle (Algebra.subset_adjoin (Or.inr rfl))
end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem fg_adjoin_union {S : Subalgebra Λ K} (hS : S.FG) {T : Set K} (hT : T.Finite) :
    (Algebra.adjoin Λ ((S : Set K) ∪ T)).FG := by
  obtain ⟨s, rfl⟩ := hS
  have e : Algebra.adjoin Λ ((Algebra.adjoin Λ (s : Set K) : Set K) ∪ T) = Algebra.adjoin Λ ((s : Set K) ∪ T) := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_mono Set.subset_union_left)
        (fun y hy => Algebra.subset_adjoin (Or.inr hy)))
    · exact Algebra.adjoin_mono (Set.union_subset_union Algebra.subset_adjoin le_rfl)
  rw [e]
  exact Subalgebra.fg_def.2 ⟨_, (s.finite_toSet).union hT, rfl⟩
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem fg_adjoinInverse {C : Subalgebra Λ K} (hC : C.FG) (h : K) : (adjoinInverse C h).FG :=
  fg_adjoin_union hC (Set.finite_singleton _)

theorem fg_awayMixedLaurentExtension {C : Subalgebra Λ K} (hC : C.FG) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') :
    (awayMixedLaurentExtension C h z).FG := by
  have hU : (mapToExtensionField (K' := K') (adjoinInverse C h)).FG := (fg_adjoinInverse hC h).map _
  have hfin : (Set.range z ∪ {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹}).Finite := by
    refine (Set.finite_range z).union ?_
    have e : {x | ∃ i : Fin e₁, x = (z (Fin.castAdd e₂ i))⁻¹} = Set.range (fun i : Fin e₁ => (z (Fin.castAdd e₂ i))⁻¹) := by
      ext x; simp [eq_comm]
    rw [e]; exact Set.finite_range _
  have := fg_adjoin_union hU hfin
  unfold awayMixedLaurentExtension
  rwa [Set.union_assoc]
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
