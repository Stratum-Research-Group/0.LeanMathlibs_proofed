import Desingularization.FunctorialResolution.JetTubes.JetSetup.RigidityOfCloseJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameMatrices
import Desingularization.FunctorialResolution.FormalTubes.DilatationUniversality
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes.GroupoidPoints

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {κ : Type u} [Field κ] [Algebra k κ]

set_option maxHeartbeats 1600000 in
theorem exists_frame_lift (ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (lam : HahnRing κ) (hl0 : lam ≠ 0) (hl : hahnNorm lam < 1) (b : Fin S.L → HahnRing κ)
    (hb : PointOfIdeals S.quotientIdealI S.quotientIdealA b) (hcong : ∀ i, S.coefficientMapValues ξ₂ i - b i ∈ Ideal.span {lam}) :
    ∃ F : S.ParameterRing →ₐ[k] HahnRing κ, S.coefficientMapValues F = b ∧
      ∀ z, F (S.ofFraction z) - ξ₂ (S.ofFraction z) ∈ Ideal.span {lam} := by
  classical
  obtain ⟨-, -, -, -, -, -, -, ⟨hker, hsm⟩, -⟩ := S.quotient
  set σA : MvPolynomial (Fin S.L) k →ₐ[k] HahnRing κ :=
    ξ₂.comp ((IsScalarTower.toAlgHom k _ S.ParameterRing).comp S.coefficientMap) with hσA
  have hσA_apply : ∀ p, σA p = ξ₂ (S.ofFraction (S.coefficientMap p)) := fun p => rfl
  have hmod : ∀ p, σA p - MvPolynomial.aeval b p ∈ Ideal.span {lam} := by
    have hext : (Ideal.Quotient.mkₐ k (Ideal.span {lam})).comp σA =
        (Ideal.Quotient.mkₐ k (Ideal.span {lam})).comp (MvPolynomial.aeval b) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X]
      exact Ideal.Quotient.eq.mpr (hcong i)
    intro p
    have := congrArg (fun F => F p) hext
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.mp this
  have hsmall : ∀ d ∈ Ideal.span {lam}, hahnNorm d < 1 := by
    intro d hd
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hd
    rw [hahnNorm_mul]
    calc hahnNorm c * hahnNorm lam ≤ 1 * hahnNorm lam :=
          mul_le_mul_of_nonneg_right (hahnNorm_le_one c) (hahnNorm_nonneg lam)
      _ < 1 := by rw [one_mul]; exact hl
  obtain ⟨h, hh, hbu⟩ : ∃ h ∈ S.quotientIdealA, IsUnit (MvPolynomial.aeval b h) := by
    by_contra hno
    push Not at hno
    have hone : (1 : HahnRing κ) ∈ Ideal.map (MvPolynomial.aeval b).toRingHom S.quotientIdealA := by
      rw [hb.2]; exact Submodule.mem_top
    rw [Ideal.map, Ideal.span] at hone
    have key : ∀ x ∈ Submodule.span (HahnRing κ)
        ((MvPolynomial.aeval b).toRingHom '' (S.quotientIdealA : Set (MvPolynomial (Fin S.L) k))),
        hahnNorm x < 1 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        have hnu := hno a ha
        rw [isUnit_iff_hahnNorm_eq_one] at hnu
        exact lt_of_le_of_ne (hahnNorm_le_one _) hnu
      | zero => rw [hahnNorm_zero]; exact one_pos
      | add y z _ _ hy hz => exact lt_of_le_of_lt (hahnNorm_add_le_max y z) (max_lt hy hz)
      | smul a y _ hy =>
        rw [smul_eq_mul, hahnNorm_mul]
        calc hahnNorm a * hahnNorm y ≤ 1 * hahnNorm y :=
              mul_le_mul_of_nonneg_right (hahnNorm_le_one a) (hahnNorm_nonneg y)
          _ < 1 := by rw [one_mul]; exact hy
    have := key 1 hone
    rw [hahnNorm_one] at this
    exact lt_irrefl _ this
  have hσu : IsUnit (σA h) := by
    rw [isUnit_iff_hahnNorm_eq_one] at hbu ⊢
    refine le_antisymm (hahnNorm_le_one _) ?_
    by_contra hlt
    push Not at hlt
    have hd := hsmall _ (hmod h)
    have : MvPolynomial.aeval b h = σA h + -(σA h - MvPolynomial.aeval b h) := by ring
    have hle := hahnNorm_add_le_max (σA h) (-(σA h - MvPolynomial.aeval b h))
    rw [← this, hbu, hahnNorm_neg] at hle
    exact absurd hle (not_le.mpr (max_lt hlt hd))
  set gbar : MvPolynomial (Fin S.L) k ⧸ S.quotientIdealI →+*
      MatrixCoordinateLocalization (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank S.f :=
    Ideal.Quotient.lift S.quotientIdealI S.coefficientMap.toRingHom hker with hgbar
  have hgbar_mk : ∀ p, gbar (Ideal.Quotient.mk _ p) = S.coefficientMap p := fun p => rfl
  set x₀ : MvPolynomial (Fin S.L) k ⧸ S.quotientIdealI := Ideal.Quotient.mk _ h with hx₀
  set φ := Localization.awayMap gbar x₀ with hφ
  have hsmooth := hsm h hh
  letI : Algebra (Localization.Away x₀) (Localization.Away (gbar x₀)) := φ.toAlgebra
  set bbar : MvPolynomial (Fin S.L) k ⧸ S.quotientIdealI →+* HahnRing κ :=
    Ideal.Quotient.lift S.quotientIdealI (MvPolynomial.aeval b).toRingHom (fun a ha => hb.1 a ha)
    with hbbar
  have hbbar_mk : ∀ p, bbar (Ideal.Quotient.mk _ p) = MvPolynomial.aeval b p := fun p => rfl
  have hbx : IsUnit (bbar x₀) := by rw [hx₀, hbbar_mk]; exact hbu
  set β : Localization.Away x₀ →+* HahnRing κ := IsLocalization.Away.lift x₀ hbx with hβ
  have hβ_eq : ∀ y, β (algebraMap _ (Localization.Away x₀) y) = bbar y := fun y =>
    IsLocalization.Away.lift_eq x₀ hbx y
  letI : Algebra (Localization.Away x₀) (HahnRing κ) := β.toAlgebra
  set σ : MatrixCoordinateLocalization (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank S.f →+*
      HahnRing κ := ξ₂.toRingHom.comp (algebraMap _ S.ParameterRing) with hσ
  have hσ_apply : ∀ z, σ z = ξ₂ (S.ofFraction z) := fun z => rfl
  have hσgx : IsUnit (σ (gbar x₀)) := by
    rw [hx₀, hgbar_mk, hσ_apply]; exact hσu
  set σ' : Localization.Away (gbar x₀) →+* HahnRing κ := IsLocalization.Away.lift (gbar x₀) hσgx
    with hσ'
  have hσ'_eq : ∀ z, σ' (algebraMap _ (Localization.Away (gbar x₀)) z) = σ z := fun z =>
    IsLocalization.Away.lift_eq (gbar x₀) hσgx z
  have hφ_eq : ∀ y, φ (algebraMap _ (Localization.Away x₀) y) =
      algebraMap _ (Localization.Away (gbar x₀)) (gbar y) := fun y => by
    rw [hφ, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  have hcompat : ((Ideal.Quotient.mk (Ideal.span {lam ^ 1})).comp σ').comp φ =
      (Ideal.Quotient.mk (Ideal.span {lam ^ 1})).comp β := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x₀)
    apply Ideal.Quotient.ringHom_ext
    ext p
    · simp only [RingHom.comp_apply]
      rw [hφ_eq, hσ'_eq, hβ_eq, hgbar_mk, hbbar_mk, pow_one]
      exact Ideal.Quotient.eq.mpr (hmod (MvPolynomial.C p))
    · simp only [RingHom.comp_apply]
      rw [hφ_eq, hσ'_eq, hβ_eq, hgbar_mk, hbbar_mk, pow_one]
      exact Ideal.Quotient.eq.mpr (hmod (MvPolynomial.X p))
  let f₁ : Localization.Away (gbar x₀) →ₐ[Localization.Away x₀] HahnRing κ ⧸ Ideal.span {lam ^ 1} :=
    { toRingHom := (Ideal.Quotient.mk (Ideal.span {lam ^ 1})).comp σ'
      commutes' := fun r => by
        have := congrArg (fun F => F r) hcompat
        simp only [RingHom.comp_apply] at this
        change (Ideal.Quotient.mk _) (σ' (φ r)) = Ideal.Quotient.mk _ (β r)
        exact this }
  obtain ⟨g, hg⟩ := smoothLiftingAlongComplete (Localization.Away x₀) (Localization.Away (gbar x₀))
    (HahnRing κ) lam hsmooth (isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one hl0 hl) 1 one_pos f₁
  have K1 : ∀ z, g (algebraMap _ (Localization.Away (gbar x₀)) z) - σ z ∈ Ideal.span {lam} := by
    intro z
    have := congrArg (fun F => F (algebraMap _ (Localization.Away (gbar x₀)) z)) hg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    have h2 : (Ideal.Quotient.mk (Ideal.span {lam ^ 1})) (g (algebraMap _ (Localization.Away (gbar x₀)) z)) =
        (Ideal.Quotient.mk (Ideal.span {lam ^ 1})) (σ z) := by
      rw [← hσ'_eq]; exact this
    rw [pow_one] at h2
    exact Ideal.Quotient.eq.mp h2
  have K2 : ∀ p, g (algebraMap _ (Localization.Away (gbar x₀)) (S.coefficientMap p)) =
      MvPolynomial.aeval b p := by
    intro p
    have hc := g.commutes (algebraMap _ (Localization.Away x₀) (Ideal.Quotient.mk S.quotientIdealI p))
    have e2 : (algebraMap (Localization.Away x₀) (HahnRing κ))
        (algebraMap _ (Localization.Away x₀) (Ideal.Quotient.mk S.quotientIdealI p)) = MvPolynomial.aeval b p :=
      (hβ_eq _).trans (hbbar_mk p)
    have e1 : algebraMap (Localization.Away x₀) (Localization.Away (gbar x₀))
        (algebraMap _ (Localization.Away x₀) (Ideal.Quotient.mk S.quotientIdealI p)) =
        algebraMap _ (Localization.Away (gbar x₀)) (S.coefficientMap p) := hφ_eq _
    rw [← e1, hc, e2]
  let Fr : S.ParameterRing →+* HahnRing κ :=
    MvPolynomial.eval₂Hom (g.toRingHom.comp (algebraMap _ (Localization.Away (gbar x₀))))
      (fun v => ξ₂ (MvPolynomial.X v))
  have hFr_C : ∀ z, Fr (S.ofFraction z) = g (algebraMap _ (Localization.Away (gbar x₀)) z) :=
    fun z => MvPolynomial.eval₂Hom_C _ _ _
  have hk : ∀ c : k, algebraMap k S.ParameterRing c =
      S.ofFraction (S.coefficientMap (algebraMap k (MvPolynomial (Fin S.L) k) c)) := fun c =>
    (MvPolynomial.algebraMap_apply _).trans (congrArg MvPolynomial.C (S.coefficientMap.commutes c).symm)
  let F : S.ParameterRing →ₐ[k] HahnRing κ :=
    { toRingHom := Fr
      commutes' := fun c =>
        (congrArg Fr (hk c)).trans ((hFr_C _).trans ((K2 _).trans (AlgHom.commutes _ _))) }
  refine ⟨F, ?_, ?_⟩
  · funext i
    exact (hFr_C _).trans ((K2 (MvPolynomial.X i)).trans (MvPolynomial.aeval_X b i))
  · intro z
    have h3 := K1 z
    rw [← hFr_C] at h3
    exact h3

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
