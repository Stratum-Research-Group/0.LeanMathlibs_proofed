import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.ParameterSystemQuasiRegular
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.LinearCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenSeries
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.PolynomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.MaximalLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncationSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenStructures
open IsLocalRing MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.exists_cohen_structure_of_formallySmooth {p : ℕ} [Fact p.Prime] (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.FormallySmoothOverPrimeField.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.CohenLinearIndependence.{u} p := by
  intro R _ _ hp0
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  let _ : Field (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) := Ideal.Quotient.field _
  have : Algebra.FormallySmooth (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) := hF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian (maximalIdeal R)
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  set d := (maximalIdeal R).spanFinrank with hd
  let γ : Fin d → R := fun i => (s.equivFin.symm (Fin.cast hs.symm i) : R)
  have hrange : Set.range γ = (s : Set R) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm (Fin.cast hs.symm i)).2
    · intro hx
      refine ⟨Fin.cast hs (s.equivFin ⟨x, hx⟩), ?_⟩
      simp [γ]
  have hγ : Ideal.span (Set.range γ) = maximalIdeal R := by rw [hrange]; exact hspan
  have hγm : ∀ i, γ i ∈ maximalIdeal R := fun i => hγ ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdim : ringKrullDim R = d := IsRegularLocalRing.spanFinrank_maximalIdeal.symm
  have hQR : ∀ (n : ℕ) (F : MvPolynomial (Fin d) R), F.IsHomogeneous n → eval γ F ∈ maximalIdeal R ^ (n + 1) →
      ∀ α, coeff α F ∈ maximalIdeal R := by
    intro n F hFh hev α
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.parameterSystem_isQuasiRegular R d γ hdim hγm ⟨1, by rw [pow_one, hγ]⟩ n F hFh (by rwa [hγ]) α
    rwa [hγ] at this
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.isLocalHom_cohenMap p R γ hγ hQR hγm
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R, inferInstance, d, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR, inferInstance, ?_⟩
  intro c a ha hind
  rw [Fintype.linearIndependent_iff]
  intro g hg i0
  choose u hu using fun i => Ideal.Quotient.mk_surjective (I := maximalIdeal R) (g i)
  set b := ∑ i, u i * a i with hb
  have hbm : b ∈ maximalIdeal R := Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (ha i)
  have hc0 : ∀ r ∈ maximalIdeal R, MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR r) = 0 := fun r hr => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.constantCoeff_cohenMap p R γ hγ hQR hγm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have hlin : ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR b) = 0 := by
    intro l
    have hgl := congrFun hg l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgl
    rw [hb, map_sum]
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff] at hgl ⊢
    rw [map_sum]
    rw [← hgl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff_mul l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR (u i)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR (a i))
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormalCoordinateData.linearCoeff] at this
    rw [this, hc0 _ (ha i), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.constantCoeff_cohenMap p R γ hγ hQR hγm, hu i, mul_zero, add_zero]
  have hb2 : b ∈ maximalIdeal R ^ 2 := by
    set P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ 1 b
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ 1 b
    have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ 1 P = 0 := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_eq_zero_of_low_coeff_zero p R γ hγ 1 P
      intro α hα
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR 1 P b hP α hα, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenMap p R γ hγ hQR]
      rcases Nat.lt_or_ge α.degree 1 with h0 | h1
      · have : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (by omega)
        subst this
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hc0 b hbm
      · have h1' : α ∈ {d : Fin d →₀ ℕ | d.degree = 1} := by
          show α.degree = 1
          omega
        rw [← Finsupp.range_single_one] at h1'
        obtain ⟨l, rfl⟩ := h1'
        exact hlin l
    rw [hP] at hz
    have := Ideal.Quotient.eq_zero_iff_mem.mp hz
    simpa using this
  have hum := hind u (by simpa [hb] using hb2) i0
  rw [← hu i0]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hum

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.formallySmooth_field_zmod (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.FormallySmoothOverPrimeField.{u} p := by
  intro K _ _
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply Algebra.FormallySmooth.of_comp_surjective
  intro B _ _ I hI f
  by_cases hB : Nontrivial B
  · have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
    obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.SquareZeroLift.exists_ringHom_lift p I hI f.toRingHom
    refine ⟨{ g with commutes' := fun r => ?_ }, AlgHom.ext fun c => hg c⟩
    exact RingHom.congr_fun (RingHom.ext_zmod (g.comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) B)) r
  · rw [not_nontrivial_iff_subsingleton] at hB
    let g : K →+* B :=
      { toFun := fun _ => 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨{ g with commutes' := fun r => Subsingleton.elim _ _ }, AlgHom.ext fun c => ?_⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (f c)
    rw [← hy]
    exact congrArg (Ideal.Quotient.mk I) (Subsingleton.elim _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.exists_cohen_structure_charP (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CohenEmbeddingIndependence.CohenLinearIndependence.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.exists_cohen_structure_of_formallySmooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.formallySmooth_field_zmod p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenStructures
