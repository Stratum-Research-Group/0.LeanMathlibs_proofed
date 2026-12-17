import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LiftToChartRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {A : Subalgebra Λ K} {S : Type u} [CommRing S] {σ : S →+* A} {h : K} {hs : S}
  {e₁ e₂ : ℕ} {z : Fin (e₁ + e₂) → K'}

theorem liftToExtensionField_localizingElement (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) :
    liftToExtensionField hsh h0 hz (algebraMap _ _ (localizingElement e₁ e₂ hs)) = algebraMap K K' h * ∏ i : Fin e₁, z (Fin.castAdd e₂ i) := by
  rw [algebraMap_localizingElement, map_mul, map_prod, liftToExtensionField_toAdjoinedLocalization, hsh]
  simp only [liftToExtensionField_adjoinedVar]

theorem liftToExtensionField_inv_localizingElement (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) :
    liftToExtensionField hsh h0 hz (((isUnit_algebraMap_localizingElement e₁ e₂ hs).unit⁻¹ : (AdjoinedLocalization e₁ e₂ hs)ˣ) : AdjoinedLocalization e₁ e₂ hs) =
      (algebraMap K K' h * ∏ i : Fin e₁, z (Fin.castAdd e₂ i))⁻¹ := by
  rw [← liftToExtensionField_localizingElement hsh h0 hz]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, IsUnit.val_inv_mul, map_one])

theorem exists_liftToExtensionField_eq_of_mem_laurentChart (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) (hA : Function.Surjective σ) :
    ∀ b ∈ laurentChart (adjoinInverse A h) z, ∃ x, liftToExtensionField hsh h0 hz x = b := by
  let T : Subalgebra Λ K' :=
    { (liftToExtensionField hsh h0 hz).range with
      algebraMap_mem' := fun r => by
        obtain ⟨s, hs'⟩ := hA (algebraMap Λ A r)
        refine ⟨toAdjoinedLocalization e₁ e₂ hs s, ?_⟩
        rw [liftToExtensionField_toAdjoinedLocalization, hs', IsScalarTower.algebraMap_apply Λ K K']
        rfl }
  set u := (((isUnit_algebraMap_localizingElement e₁ e₂ hs).unit⁻¹ : (AdjoinedLocalization e₁ e₂ hs)ˣ) : AdjoinedLocalization e₁ e₂ hs)
  have hu := liftToExtensionField_inv_localizingElement hsh h0 hz
  have hP0 : (∏ i : Fin e₁, z (Fin.castAdd e₂ i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hz.ne_zero _
  have hH0 : algebraMap K K' h ≠ 0 := (map_ne_zero _).2 h0
  have hle : laurentChart (adjoinInverse A h) z ≤ T := by
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      have hl : adjoinInverse A h ≤ T.comap (IsScalarTower.toAlgHom Λ K K') := by
        apply Algebra.adjoin_le
        rintro y (hy | hy)
        · obtain ⟨s, hs'⟩ := hA ⟨y, hy⟩
          exact ⟨toAdjoinedLocalization e₁ e₂ hs s, by rw [liftToExtensionField_toAdjoinedLocalization, hs']; rfl⟩
        · rw [Set.mem_singleton_iff] at hy
          subst hy
          refine ⟨u * ∏ i : Fin e₁, adjoinedVar e₁ e₂ hs (Fin.castAdd e₂ i), ?_⟩
          rw [map_mul, map_prod, hu]
          simp only [liftToExtensionField_adjoinedVar]
          show _ = algebraMap K K' h⁻¹
          rw [map_inv₀]
          field_simp
      exact hl ha
    · exact ⟨adjoinedVar e₁ e₂ hs i, liftToExtensionField_adjoinedVar hsh h0 hz i⟩
    · refine ⟨u * toAdjoinedLocalization e₁ e₂ hs hs * ∏ j ∈ Finset.univ.erase i, adjoinedVar e₁ e₂ hs (Fin.castAdd e₂ j), ?_⟩
      rw [map_mul, map_mul, map_prod, hu, liftToExtensionField_toAdjoinedLocalization, hsh]
      simp only [liftToExtensionField_adjoinedVar]
      have hQ : (∏ j ∈ Finset.univ.erase i, z (Fin.castAdd e₂ j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => hz.ne_zero _
      have hzi : z (Fin.castAdd e₂ i) ≠ 0 := hz.ne_zero _
      rw [← Finset.mul_prod_erase Finset.univ (fun j => z (Fin.castAdd e₂ j)) (Finset.mem_univ i)]
      field_simp
  exact fun b hb => hle hb

theorem liftToChartRing_surjective (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) (hA : Function.Surjective σ) :
    Function.Surjective (liftToChartRing hsh h0 hz) := by
  intro b
  obtain ⟨x, hx⟩ := exists_liftToExtensionField_eq_of_mem_laurentChart hsh h0 hz hA b b.2
  exact ⟨x, Subtype.ext hx⟩

theorem ker_liftToChartRing (hsh : (σ hs : K) = h) (h0 : h ≠ 0) (hz : AlgebraicIndependent K z) {FF : S}
    (hker : RingHom.ker σ = Ideal.span {FF}) :
    RingHom.ker (liftToChartRing hsh h0 hz) = Ideal.span {toAdjoinedLocalization e₁ e₂ hs FF} := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.mk'_surjective (S := AdjoinedLocalization e₁ e₂ hs) (Submonoid.powers (localizingElement e₁ e₂ hs)) x
    change IsLocalization.mk' (AdjoinedLocalization e₁ e₂ hs) a t = x at e
    rw [← e] at hx ⊢
    have ha : polynomialToChartRing A σ h e₁ e₂ z a = 0 := by
      rw [← liftToChartRing_algebraMap hsh h0 hz, ← IsLocalization.mk'_spec (AdjoinedLocalization e₁ e₂ hs) a t, map_mul, hx, zero_mul]
    have ha' : MvPolynomial.map (toLocalizationAway A σ h) a = 0 := evalCoordsInChart_injective hz (ha.trans (map_zero _).symm)
    have hk : RingHom.ker (toLocalizationAway A σ h) = RingHom.ker σ := by
      ext s
      simp only [RingHom.mem_ker, toLocalizationAway, RingHom.comp_apply]
      exact map_eq_zero_iff _ (Subalgebra.inclusion_injective _)
    have ha'' : a ∈ Ideal.span {(C FF : MvPolynomial (Fin (e₁ + e₂)) S)} := by
      rw [← RingHom.mem_ker, MvPolynomial.ker_map, hk, hker, Ideal.map_span, Set.image_singleton] at ha'
      exact ha'
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    apply Ideal.mul_mem_right
    have := Ideal.mem_map_of_mem (algebraMap _ (AdjoinedLocalization e₁ e₂ hs)) ha''
    rwa [Ideal.map_span, Set.image_singleton] at this
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    have h1 : σ FF = 0 := by
      rw [← RingHom.mem_ker, hker]
      exact Ideal.subset_span rfl
    rw [toAdjoinedLocalization, RingHom.comp_apply, liftToChartRing_algebraMap]
    apply Subtype.ext
    rw [polynomialToChartRing_C, h1]
    simp

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
