import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalizationAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LiftToChartRingKernel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison MvPolynomial
universe u

theorem exists_chartOfAffine_of_ringEquiv {p n : ℕ} {S R R'' : Type u} [CommRing S] [CommRing R] [CommRing R''] {C : StrictLogChart p n S}
    {πI : Ideal R} (fch : ChartOfAffine C R πI) (e : R ≃+* R'') (πI'' : Ideal R'') (hI : πI.map e.toRingHom = πI'') :
    ∃ fch'' : ChartOfAffine C R'' πI'', ∀ r, fch''.ι (e r) = fch.ι r := by
  subst hI
  refine ⟨⟨fch.ι.comp e.symm.toRingHom, ?_, fun m => ⟨fun s => ?_, fun r hr => ?_⟩⟩, fun r => ?_⟩
  · rw [Ideal.map_map, ← fch.hπ]; congr 1
    ext r; simp
  · obtain ⟨r, y, h⟩ := (fch.modπ m).1 s
    exact ⟨e r, y, by simpa using h⟩
  · have h1 := (fch.modπ m).2 (e.symm r) (by simpa using hr)
    have h2 := Ideal.mem_map_of_mem e.toRingHom h1
    rwa [Ideal.map_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h2
  · simp

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem liftToChartRing_bijective (A : Subalgebra Λ K) (h : K) (hhA : h ∈ A) (h0 : h ≠ 0) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')
    (hz : AlgebraicIndependent K z) :
    Function.Bijective (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing (A := A) (σ := RingHom.id A) (h := h) (hs := ⟨h, hhA⟩)
      (e₁ := e₁) (e₂ := e₂) (z := z) rfl h0 hz) := by
  refine ⟨?_, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing_surjective (A := A) (σ := RingHom.id A) (h := h) (hs := ⟨h, hhA⟩) rfl h0 hz
    (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩)⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  have hker : RingHom.ker (RingHom.id A) = Ideal.span {(0 : A)} := by
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.ker_liftToChartRing (A := A) (σ := RingHom.id A) (h := h) (hs := ⟨h, hhA⟩) rfl h0 hz hker, map_zero,
    Ideal.span_singleton_eq_bot.mpr rfl]

noncomputable def adjoinedLocalizationEquiv (A : Subalgebra Λ K) (h : K) (hhA : h ∈ A) (h0 : h ≠ 0) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')
    (hz : AlgebraicIndependent K z) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.AdjoinedLocalization e₁ e₂ (⟨h, hhA⟩ : A) ≃+* Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z :=
  RingEquiv.ofBijective _ (liftToChartRing_bijective A h hhA h0 e₁ e₂ z hz)

theorem adjoinedLocalizationEquiv_C (A : Subalgebra Λ K) (h : K) (hhA : h ∈ A) (h0 : h ≠ 0) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')
    (hz : AlgebraicIndependent K z) (a : A) :
    ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (MvPolynomial.C a : MvPolynomial (Fin (e₁ + e₂)) A)) :
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') =
      algebraMap K K' (a : K) := by
  show ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing (A := A) (σ := RingHom.id A) (h := h) (hs := ⟨h, hhA⟩) rfl h0 hz
    (algebraMap _ _ (MvPolynomial.C a)) : _) : K') = _
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing_algebraMap]
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.polynomialToChartRing_C A (RingHom.id A) h e₁ e₂ z a

theorem adjoinedLocalizationEquiv_X (A : Subalgebra Λ K) (h : K) (hhA : h ∈ A) (h0 : h ≠ 0) (e₁ e₂ : ℕ) (z : Fin (e₁ + e₂) → K')
    (hz : AlgebraicIndependent K z) (k : Fin (e₁ + e₂)) :
    ((adjoinedLocalizationEquiv A h hhA h0 e₁ e₂ z hz (algebraMap _ _ (X k : MvPolynomial (Fin (e₁ + e₂)) A)) :
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z) : K') = z k := by
  show ((Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing (A := A) (σ := RingHom.id A) (h := h) (hs := ⟨h, hhA⟩) rfl h0 hz
    (algebraMap _ _ (X k)) : _) : K') = _
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.liftToChartRing_algebraMap]
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.polynomialToChartRing_X A (RingHom.id A) h e₁ e₂ z k

noncomputable def toAwayMixedLaurent (A : Subalgebra Λ K) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (a : A) :
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z :=
  ⟨algebraMap K K' (a : K), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.algebraMap_mem_laurentChart _ z (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.le_adjoinInverse A h a.2)⟩

noncomputable def coordinatesWithAdjoined (A : Subalgebra Λ K) (h : K) {n e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (xA : Fin n → A) :
    Fin (n + (e₁ + e₂)) → Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.awayMixedLaurentExtension A h z :=
  Fin.append (fun i => toAwayMixedLaurent A h z (xA i)) (fun k => ⟨z k, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.var_mem_laurentChart _ z k⟩)

theorem coordinatesWithAdjoined_castAdd (A : Subalgebra Λ K) (h : K) {n e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (xA : Fin n → A) (i : Fin n) :
    coordinatesWithAdjoined A h z xA (Fin.castAdd (e₁ + e₂) i) = toAwayMixedLaurent A h z (xA i) := by simp [coordinatesWithAdjoined]

theorem coordinatesWithAdjoined_natAdd (A : Subalgebra Λ K) (h : K) {n e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') (xA : Fin n → A)
    (k : Fin (e₁ + e₂)) : coordinatesWithAdjoined A h z xA (Fin.natAdd n k) = ⟨z k, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal.var_mem_laurentChart _ z k⟩ := by simp [coordinatesWithAdjoined]

end

noncomputable abbrev invertedElement {p n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S) (e₁ e₂ : ℕ) (hs : S) : CompletedPolynomialRing C (e₁ + e₂) :=
  toCompletion C _ (MvPolynomial.C hs * ∏ k : Fin e₁, X (Fin.castAdd e₂ k))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ZariskiChartOverMixedLaurentExtension
