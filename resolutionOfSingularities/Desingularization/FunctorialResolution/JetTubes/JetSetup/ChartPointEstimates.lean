import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeNormBound
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.FittingIdealsOfCharts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace HahnSeriesPoints

variable {κ : Type u} [Field κ]

theorem norm_pow (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simpa using HahnNorm.hahnNorm_one
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

theorem norm_unit (u : (HahnRing κ)ˣ) : hahnNorm (u : HahnRing κ) = 1 := by
  exact HahnNorm.isUnit_iff_hahnNorm_eq_one.mp u.isUnit

end HahnSeriesPoints

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

private theorem chart_point_estimates_of_tube (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (hL : S.IsCoordinateCompatible h φ) (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (hch : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟)
    (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z) :
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ∧
    ∃ (P₀ : Q.FibrePoint (HahnRing κ)) (Dim : ℕ) (n₁ n₁' : ℕ) (a₁ a₂ : K) (g₁ : a₁ ∈ Q.piece (n₁ + 1, 0))
      (g₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (hP₀ : IsUnit (P₀.eval (Q.generator g₁ * Q.generator g₂))), P₀.HasParameter (S.tValue ξ) ∧
      (∀ c : k, P₀.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) ≤ hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) ∧
      hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim ∧
      ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
        (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
        S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
        ∀ {m₁ m₁' : ℕ} {b₁ b₂ : K} (c₁ : b₁ ∈ Q.piece (m₁ + 1, 0)) (c₂ : b₂ ∈ Q.piece (0, m₁' + 1))
          (hP : IsUnit (P.eval (Q.generator c₁ * Q.generator c₂))),
          fittingValueAtArc k P c₁ c₂ hP Dim = fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim ∧
            (1 ≤ Dim → fittingValueAtArc k P c₁ c₂ hP (Dim - 1) = 0) := by
  have hpc := S.pointConditions (κ := κ)
  unfold JetSetup.PointConditions at hpc
  have H := hpc h φ hL.1 𝔞 𝔟 hch b hb y ξ hu hc
  have htv := H.1
  have hbd := H.2.2
  have hex := H.2.1
  clear H hpc
  obtain ⟨i, j, a', b', hi, hj, hxu⟩ := hex
  have ht0 : S.tValue ξ ≠ 0 := by rw [htv]; exact y.2
  have ht1 : hahnNorm (S.tValue ξ) < 1 := by rw [htv]; exact y.3
  have h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0) := by rw [← hi]; exact S.isJetOf.1 i
  have h₂ : S.jetElements j ∈ Q.piece (0, b' + 1) := by rw [← hj]; exact S.isJetOf.1 j
  have hI := hbd T6 hi hj h₁ h₂ hxu ht0 ht1
  clear hbd
  have HT := S.tube_norm_bound T6 hκ ξ ht0 ht1 hi hj h₁ h₂ hxu hI
  have hge := HT.1
  have hfit := HT.2.1
  have hex0 := HT.2.2.2
  clear HT
  obtain ⟨P₀, hP₀rest⟩ := hex0
  have hP₀t := hP₀rest.1
  have hP₀c := hP₀rest.2.1
  have hP₀d := hP₀rest.2.2.1
  clear hP₀rest
  have hunit := P₀.2
  obtain ⟨n₁, n₁', a₁, a₂, g₁, g₂, hP₀⟩ := hunit
  rw [← map_mul] at hP₀
  have hexp : S.fittingExponent < S.innerBound - S.fittingExponent := by
    have hcs := S.consts
    unfold AdmissibleExponents at hcs
    omega
  have hpos : 0 < hahnNorm (S.tValue ξ) := by
    rw [HahnNorm.hahnNorm_of_ne_zero ht0]
    exact Real.exp_pos _
  have hlt : hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) <
      hahnNorm (S.tValue ξ) ^ S.fittingExponent :=
    pow_lt_pow_right_of_lt_one₀ hpos ht1 hexp
  have hP₀fit := (hfit P₀ hP₀t hP₀c (lt_of_le_of_lt hP₀d hlt) g₁ g₂ hP₀).1
  refine ⟨htv, P₀, (T6.chart i j a' b' hi hj h₁ h₂).fiberData.relativeDimension, n₁, n₁', a₁, a₂, g₁, g₂, hP₀, ?_⟩
  refine ⟨hP₀t, hP₀c, hP₀d, hge.trans_eq hP₀fit.symm, ?_⟩
  intro P hPt hPc hPd m₁ m₁' b₁ b₂ c₁ c₂ hP
  have hPf := hfit P hPt hPc hPd c₁ c₂ hP
  exact ⟨hPf.1.trans hP₀fit.symm, hPf.2⟩

variable (S) in
theorem exponents_lt : S.fittingExponent < S.innerBound - S.fittingExponent ∧ S.innerBound - S.fittingExponent ≤ S.M ∧ S.fittingExponent < S.M := by
  have hcs := S.consts
  unfold AdmissibleExponents at hcs
  omega

private theorem fittingIdeal_le_of_le {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {j j' : ℕ}
    (hj : j ≤ j') : fittingIdeal R M j ≤ fittingIdeal R M j' := by
  classical
  by_cases hM : Module.Finite R M
  · exact ChartFittingNorms.fittingIdeal_mono hj
  · have hbot : ∀ i, fittingIdeal R M i = ⊥ := by
      intro i
      unfold fittingIdeal
      simp only [iSup_eq_bot]
      intro n g hg
      exact absurd ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hg⟩⟩ hM
    rw [hbot j, hbot j']

private theorem fittingValueAtArc_le_of_le {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂)))
    {D D' : ℕ} (hD : D ≤ D') : fittingValueAtArc k P h₁ h₂ hu D ≤ fittingValueAtArc k P h₁ h₂ hu D' := by
  unfold fittingValueAtArc chartFittingIdeal
  exact ChartFittingNorms.sSup_norm_mono _ (fittingIdeal_le_of_le hD)

private theorem j_generators_norm_eq_of_charts (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    {h : MvPolynomial (Fin S.L) k} {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    (hL : S.IsCoordinateCompatible h φ) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hD0 : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (hb𝔟 : b ∈ 𝔟)
    {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)} (hJJ : S.IsFittingIdealPair h φ 𝔞 b n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))}
    (hL' : S.IsCoordinateCompatible h' φ') {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')} (hD0' : S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') {b' : S.DilatationPolynomialRing h'}
    (hb𝔟' : b' ∈ 𝔟') {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')} (hJJ' : S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf')
    (z₁ : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (z₂ : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (hu₁ : IsUnit (ξ₁ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hu₂ : IsUnit (ξ₂ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))))
    (hc₁ : ∀ x : S.DilatationPolynomialRing h, z₁.toAlgHom (S.toNormalizedChart h 𝔞 b x) = (IsLocalization.Away.lift _ hu₁).comp φ x)
    (hc₂ : ∀ x : S.DilatationPolynomialRing h', z₂.toAlgHom (S.toNormalizedChart h' 𝔞' b' x) = (IsLocalization.Away.lift _ hu₂).comp φ' x)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hT : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hC : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (hX : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx) :
    supNorm z₂ (jj' : Set (S.normalizedChart h' 𝔞' b')) = supNorm z₁ (jj : Set (S.normalizedChart h 𝔞 b)) := by
  have E₁ := chart_point_estimates_of_tube T6 hκ h φ hL 𝔞 𝔟 hD0 b hb𝔟 z₁ ξ₁ hu₁ hc₁
  have E₂ := chart_point_estimates_of_tube T6 hκ h' φ' hL' 𝔞' 𝔟' hD0' b' hb𝔟' z₂ ξ₂ hu₂ hc₂
  have htv₁ := E₁.1
  have E₁' := E₁.2
  have E₂' := E₂.2
  clear E₁ E₂
  obtain ⟨P₀, Dim, n₁, n₁', a₁, a₂, g₁, g₂, hP₀, R₁⟩ := E₁'
  obtain ⟨P₀', Dim', m₁, m₁', b₁, b₂, f₁, f₂, hP₀', R₂⟩ := E₂'
  have hP₀t := R₁.1
  have hP₀c := R₁.2.1
  have hP₀d := R₁.2.2.1
  have hP₀f := R₁.2.2.2.1
  have C₁ := R₁.2.2.2.2
  have hP₀'f := R₂.2.2.2.1
  have C₂ := R₂.2.2.2.2
  clear R₁ R₂
  have ht0₁ : S.tValue ξ₁ ≠ 0 := by rw [htv₁]; exact z₁.2
  have ht1₁ : hahnNorm (S.tValue ξ₁) < 1 := by rw [htv₁]; exact z₁.3
  have hpos : 0 < hahnNorm (S.tValue ξ₁) := by
    rw [HahnNorm.hahnNorm_of_ne_zero ht0₁]
    exact Real.exp_pos _
  have hnorm₂ : hahnNorm (S.tValue ξ₂) = hahnNorm (S.tValue ξ₁) := by
    rw [hT, HahnNorm.hahnNorm_mul, HahnSeriesPoints.norm_unit, one_mul]
  have hcs := S.consts
  unfold AdmissibleExponents at hcs
  have hexp1 : S.fittingExponent < S.innerBound - S.fittingExponent := by omega
  have hexp2 : S.innerBound - S.fittingExponent ≤ S.M := by omega
  have hexp3 : S.fittingExponent < S.M := by omega
  have hlt1 : hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) < hahnNorm (S.tValue ξ₁) ^ S.fittingExponent :=
    pow_lt_pow_right_of_lt_one₀ hpos ht1₁ hexp1
  have hle2 : hahnNorm (S.tValue ξ₁) ^ S.M ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) :=
    pow_le_pow_of_le_one hpos.le ht1₁.le hexp2
  have hlt3 : hahnNorm (S.tValue ξ₁) ^ S.M < hahnNorm (S.tValue ξ₁) ^ S.fittingExponent :=
    pow_lt_pow_right_of_lt_one₀ hpos ht1₁ hexp3
  have hlam : hahnNorm (S.tValue ξ₁ ^ (S.innerBound - S.fittingExponent)) =
      hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) := HahnSeriesPoints.norm_pow _ _
  have Tr := hL63b κ hκ ξ₁ ξ₂ g₀ u v t₁ tx hpos ht1₁ hT hC hX P₀ (S.tValue ξ₁ ^ (S.innerBound - S.fittingExponent))
    hP₀t hP₀c (by rw [hlam]; exact hle2) (le_of_eq hlam) (by rw [hlam]; exact hP₀d)
  obtain ⟨P', hP'⟩ := Tr
  have hP't := hP'.1
  have hP'c := hP'.2.1
  have hP'd := hP'.2.2.1
  have hP'eq := hP'.2.2.2
  clear hP'
  have hunit := P'.2
  obtain ⟨e₁, e₁', c₀, c₀', c₁, c₂, hPc⟩ := hunit
  rw [← map_mul] at hPc
  have hP'close : S.jetDistance (S.arcCoordinates ξ₂) (S.formalPointCoordinates P') (S.arcSectionValues ξ₂)
      (S.formalPointSectionValues P') < hahnNorm (S.tValue ξ₂) ^ S.fittingExponent := by
    rw [hnorm₂]
    exact lt_of_le_of_lt (by rw [← hlam]; exact hP'd) hlt1
  have C₂P := C₂ P' hP't hP'c hP'close c₁ c₂ hPc
  have C₁P := C₁ P₀ hP₀t hP₀c (lt_of_le_of_lt hP₀d hlt1) g₁ g₂ hP₀
  have key : ∀ D, max (fittingValueAtArc k P' c₁ c₂ hPc D) (hahnNorm (S.tValue ξ₁) ^ S.M) =
      max (fittingValueAtArc k P₀ g₁ g₂ hP₀ D) (hahnNorm (S.tValue ξ₁) ^ S.M) := fun D => hP'eq D g₁ g₂ c₁ c₂ hP₀ hPc
  have hfP'Dim' : hahnNorm (S.tValue ξ₁) ^ S.fittingExponent ≤ fittingValueAtArc k P' c₁ c₂ hPc Dim' := by
    rw [C₂P.1, ← hnorm₂]
    exact hP₀'f
  have hDim : Dim = Dim' := by
    rcases lt_trichotomy Dim Dim' with hlt | heq | hgt
    · exfalso
      have h0 : fittingValueAtArc k P' c₁ c₂ hPc (Dim' - 1) = 0 := C₂P.2 (by omega)
      have hk := key (Dim' - 1)
      rw [h0, max_eq_right (pow_nonneg hpos.le _)] at hk
      have hle : fittingValueAtArc k P₀ g₁ g₂ hP₀ (Dim' - 1) ≤ hahnNorm (S.tValue ξ₁) ^ S.M := by
        rw [hk]
        exact le_max_left _ _
      have hmono := fittingValueAtArc_le_of_le (k := k) P₀ g₁ g₂ hP₀ (show Dim ≤ Dim' - 1 by omega)
      linarith
    · exact heq
    · exfalso
      have h0 : fittingValueAtArc k P₀ g₁ g₂ hP₀ (Dim - 1) = 0 := C₁P.2 (by omega)
      have hk := key Dim'
      have hge : hahnNorm (S.tValue ξ₁) ^ S.fittingExponent ≤ fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim' := by
        by_contra hcon'
        have hcon := lt_of_not_ge hcon'
        have h1 : hahnNorm (S.tValue ξ₁) ^ S.fittingExponent ≤ max (fittingValueAtArc k P' c₁ c₂ hPc Dim') (hahnNorm (S.tValue ξ₁) ^ S.M) :=
          le_trans hfP'Dim' (le_max_left _ _)
        have h2 : max (fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim') (hahnNorm (S.tValue ξ₁) ^ S.M) < hahnNorm (S.tValue ξ₁) ^ S.fittingExponent :=
          max_lt hcon hlt3
        linarith
      have hmono := fittingValueAtArc_le_of_le (k := k) P₀ g₁ g₂ hP₀ (show Dim' ≤ Dim - 1 by omega)
      linarith [pow_pos hpos S.fittingExponent]
  have hdim₁ : Dim = 0 ∨ fittingValueAtArc k P₀ g₁ g₂ hP₀ (Dim - 1) = 0 := by
    rcases Nat.eq_zero_or_pos Dim with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (C₁P.2 h0)
  have hdim₂ : Dim' = 0 ∨ fittingValueAtArc k P' c₁ c₂ hPc (Dim' - 1) = 0 := by
    rcases Nat.eq_zero_or_pos Dim' with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (C₂P.2 h0)
  have hs₁ := (hJJ.2.2.2.2 κ hκ z₁ ξ₁ hu₁ hc₁ P₀ hP₀t hP₀c (lt_of_le_of_lt hP₀d hlt1) Dim g₁ g₂ hP₀ hP₀f hdim₁).1
  have hs₂ := (hJJ'.2.2.2.2 κ hκ z₂ ξ₂ hu₂ hc₂ P' hP't hP'c hP'close Dim' c₁ c₂ hPc
    (by rw [hnorm₂]; exact hfP'Dim') hdim₂).1
  have hP₀f' : hahnNorm (S.tValue ξ₁) ^ S.fittingExponent ≤ fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim' := by
    rw [← hDim]
    exact hP₀f
  have hk := key Dim'
  rw [max_eq_left (le_trans hlt3.le hfP'Dim'), max_eq_left (le_trans hlt3.le hP₀f')] at hk
  exact hs₂.trans (hk.trans ((congrArg (fittingValueAtArc k P₀ g₁ g₂ hP₀) hDim).symm.trans hs₁.symm))

variable (S) in
def ChartPointEstimates : Prop :=
  ∀ (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    (hL : S.IsCoordinateCompatible h φ) (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (hch : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟)
    (y : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (ξ : S.ParameterRing →ₐ[k] HahnRing κ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hc : ∀ z : S.DilatationPolynomialRing h, y.toAlgHom (S.toNormalizedChart h 𝔞 b z) = (IsLocalization.Away.lift _ hu).comp φ z),
    S.tValue ξ = y.toAlgHom (S.normalizedChartParameter h 𝔞 b) ∧
    ∃ (P₀ : Q.FibrePoint (HahnRing κ)) (Dim : ℕ) (n₁ n₁' : ℕ) (a₁ a₂ : K) (g₁ : a₁ ∈ Q.piece (n₁ + 1, 0))
      (g₂ : a₂ ∈ Q.piece (0, n₁' + 1)) (hP₀ : IsUnit (P₀.eval (Q.generator g₁ * Q.generator g₂))), P₀.HasParameter (S.tValue ξ) ∧
      (∀ c : k, P₀.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
      S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P₀) (S.arcSectionValues ξ) (S.formalPointSectionValues P₀) ≤ hahnNorm (S.tValue ξ) ^ (S.innerBound - S.fittingExponent) ∧
      hahnNorm (S.tValue ξ) ^ S.fittingExponent ≤ fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim ∧
      ∀ P : Q.FibrePoint (HahnRing κ), P.HasParameter (S.tValue ξ) →
        (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
        S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P) (S.arcSectionValues ξ) (S.formalPointSectionValues P) < hahnNorm (S.tValue ξ) ^ S.fittingExponent →
        ∀ {m₁ m₁' : ℕ} {b₁ b₂ : K} (c₁ : b₁ ∈ Q.piece (m₁ + 1, 0)) (c₂ : b₂ ∈ Q.piece (0, m₁' + 1))
          (hP : IsUnit (P.eval (Q.generator c₁ * Q.generator c₂))),
          fittingValueAtArc k P c₁ c₂ hP Dim = fittingValueAtArc k P₀ g₁ g₂ hP₀ Dim ∧
            (1 ≤ Dim → fittingValueAtArc k P c₁ c₂ hP (Dim - 1) = 0)

theorem chart_point_estimates : S.ChartPointEstimates := by
  intro T6 κ _ _ hκ h φ hL 𝔞 𝔟 hch b hb y ξ hu hc
  exact chart_point_estimates_of_tube T6 hκ h φ hL 𝔞 𝔟 hch b hb y ξ hu hc

variable (S) in
def JGeneratorsNormEq : Prop :=
  ∀ (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover) {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ)
    {h : MvPolynomial (Fin S.L) k} {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    (hL : S.IsCoordinateCompatible h φ) {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hD0 : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h} (hb𝔟 : b ∈ 𝔟)
    {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)} (hJJ : S.IsFittingIdealPair h φ 𝔞 b n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))}
    (hL' : S.IsCoordinateCompatible h' φ') {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')} (hD0' : S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') {b' : S.DilatationPolynomialRing h'}
    (hb𝔟' : b' ∈ 𝔟') {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')} (hJJ' : S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf')
    (z₁ : HahnArc k κ (S.normalizedChart h 𝔞 b) (S.normalizedChartParameter h 𝔞 b)) (z₂ : HahnArc k κ (S.normalizedChart h' 𝔞' b') (S.normalizedChartParameter h' 𝔞' b'))
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (hu₁ : IsUnit (ξ₁ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))))
    (hu₂ : IsUnit (ξ₂ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))))
    (hc₁ : ∀ x : S.DilatationPolynomialRing h, z₁.toAlgHom (S.toNormalizedChart h 𝔞 b x) = (IsLocalization.Away.lift _ hu₁).comp φ x)
    (hc₂ : ∀ x : S.DilatationPolynomialRing h', z₂.toAlgHom (S.toNormalizedChart h' 𝔞' b' x) = (IsLocalization.Away.lift _ hu₂).comp φ' x)
    (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ)
    (hT : S.tValue ξ₂ = u * S.tValue ξ₁)
    (hC : S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁)
    (hX : S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx),
    supNorm z₂ (jj' : Set (S.normalizedChart h' 𝔞' b')) = supNorm z₁ (jj : Set (S.normalizedChart h 𝔞 b))

theorem j_generators_norm_eq : S.JGeneratorsNormEq := by
  intro hL63b T6 κ _ _ hκ h φ hL 𝔞 𝔟 hD0 b hb𝔟 n jj nf hJJ h' φ' hL' 𝔞' 𝔟' hD0' b' hb𝔟' n' jj' nf' hJJ' z₁ z₂ ξ₁ ξ₂
    hu₁ hu₂ hc₁ hc₂ g₀ u v t₁ tx hT hC hX
  exact j_generators_norm_eq_of_charts hL63b T6 hκ hL hD0 hb𝔟 hJJ hL' hD0' hb𝔟' hJJ' z₁ z₂ ξ₁ ξ₂ hu₁ hu₂ hc₁ hc₂
    g₀ u v t₁ tx hT hC hX

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
