import Desingularization.FunctorialResolution.JetTubes.JetSetup.UniversalFrames
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

set_option maxHeartbeats 1600000 in
lemma SaturatedDescent.eq_zero_of_mul_regular_of_isLocalization {R₁ S₁ : Type*} [CommRing R₁] [CommRing S₁] [Algebra R₁ S₁] (M : Submonoid R₁)
    [IsLocalization M S₁] {a : R₁} (ha : _root_.IsRegular a) (y : S₁) (hy : y * algebraMap R₁ S₁ a = 0) : y = 0 := by
  obtain ⟨p, hp⟩ := IsLocalization.surj M y
  have h1 : algebraMap R₁ S₁ (p.1 * a) = 0 := by
    rw [map_mul, ← hp, mul_right_comm, hy, zero_mul]
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff M S₁ _).mp h1
  have h2 : (c : R₁) * p.1 = 0 :=
    ha.right (show (c : R₁) * p.1 * a = 0 * a by rw [zero_mul, mul_assoc]; exact hc)
  have h3 : algebraMap R₁ S₁ p.1 = 0 := (IsLocalization.map_eq_zero_iff M S₁ _).mpr ⟨c, h2⟩
  rw [h3] at hp
  exact (IsLocalization.map_units S₁ p.2).mul_left_eq_zero.mp hp

lemma SaturatedDescent.mul_right_cancel_of_isLocalization {R₁ S₁ : Type*} [CommRing R₁] [CommRing S₁] [Algebra R₁ S₁] (M : Submonoid R₁)
    [IsLocalization M S₁] {a : R₁} (ha : _root_.IsRegular a) (y z : S₁)
    (hy : y * algebraMap R₁ S₁ a = z * algebraMap R₁ S₁ a) : y = z :=
  sub_eq_zero.mp (SaturatedDescent.eq_zero_of_mul_regular_of_isLocalization M ha (y - z) (by rw [sub_mul, hy, sub_self]))

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

lemma coordinateMap_parameter : S.parameterSubstitution S.parameterVariable = MvPolynomial.X none := by
  simp [JetSetup.parameterSubstitution, JetSetup.parameterVariable]

lemma coordinateMap_X_inl (l : Fin S.L) : S.parameterSubstitution (MvPolynomial.X (Sum.inl l)) =
    S.ofFraction (S.coefficientMap (MvPolynomial.X l)) + MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l)) := by
  simp [JetSetup.parameterSubstitution]

variable (h : MvPolynomial (Fin S.L) k)

set_option maxHeartbeats 1600000 in
lemma baseInvariant_of_frame_invariance (hL : S.FormalFiberInvariance) (φ : S.ChartPolynomialRing h →+* S.ChartLocalization h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X (some (Sum.inr j))))
    (D : Type u) [CommRing D] [IsLocalRing D] (η₁ η₂ : S.ChartLocalization h →+* D) (he : η₁.comp φ = η₂.comp φ)
    (hg : SaturatedDescent.KillsAndInverts (S.chartEquationIdeal h) (S.chartUnitCandidateLoc h) η₁) : SaturatedDescent.KillsAndInverts (S.chartEquationIdeal h) (S.chartUnitCandidateLoc h) η₂ := by
  let _ : Algebra k D := ((η₁.comp (algebraMap S.ParameterRing (S.ChartLocalization h))).comp (algebraMap k S.ParameterRing)).toAlgebra
  have hφ : ∀ x, η₂ (φ x) = η₁ (φ x) := fun x => (RingHom.congr_fun he x).symm
  have hk : ∀ a : k, η₂ (algebraMap S.ParameterRing (S.ChartLocalization h) (algebraMap k S.ParameterRing a)) =
      η₁ (algebraMap S.ParameterRing (S.ChartLocalization h) (algebraMap k S.ParameterRing a)) := fun a => by
    have e := (h1 (algebraMap k S.ParameterPolynomialRing a)).trans (congrArg (algebraMap S.ParameterRing (S.ChartLocalization h)) (S.parameterSubstitution.commutes a))
    exact (congrArg η₂ e).symm.trans ((hφ _).trans (congrArg η₁ e))
  let ξ₁ : S.ParameterRing →ₐ[k] D :=
    { toRingHom := η₁.comp (algebraMap S.ParameterRing (S.ChartLocalization h))
      commutes' := fun _ => rfl }
  let ξ₂ : S.ParameterRing →ₐ[k] D :=
    { toRingHom := η₂.comp (algebraMap S.ParameterRing (S.ChartLocalization h))
      commutes' := fun a => hk a }
  obtain ⟨hT, hF⟩ := (S.killsAndInverts_iff h ξ₁ η₁ (fun _ => rfl)).mp hg
  have hv : ∀ p, ξ₂ (S.parameterSubstitution p) = ξ₁ (S.parameterSubstitution p) := fun p =>
    (congrArg η₂ (h1 p)).symm.trans ((hφ _).trans (congrArg η₁ (h1 p)))
  have ht : S.tValue ξ₂ = S.tValue ξ₁ := by
    have := hv S.parameterVariable; rw [S.coordinateMap_parameter] at this; exact this
  have hTM : S.tValue ξ₁ ^ S.M = 0 := pow_eq_zero_of_le S.innerBound_le hT
  have hc : S.coefficientMapValues ξ₂ = S.coefficientMapValues ξ₁ := by
    funext l
    have := hv (MvPolynomial.X (Sum.inl l))
    rw [S.coordinateMap_X_inl, map_add, map_add, map_mul, map_mul, map_pow, map_pow] at this
    change ξ₂ _ + S.tValue ξ₂ ^ S.M * _ = ξ₁ _ + S.tValue ξ₁ ^ S.M * _ at this
    simp only [ht, hTM, zero_mul, add_zero] at this
    exact this
  have hx : S.xValues ξ₂ = S.xValues ξ₁ := funext fun j =>
    (congrArg η₂ (h2 j)).symm.trans ((hφ _).trans (congrArg η₁ (h2 j)))
  have hρ : representationEval S.ρ (1 : GL (Fin S.jetData.rank) D) 1 1 = 1 := by
    rw [(S.quotient.2.2.1 D).2.1 1, Units.val_one, one_smul]
  have key := hL D ξ₁ ξ₂ 1 1 1 hT (by rw [ht, Units.val_one, one_mul])
    (by rw [hρ, Matrix.one_mulVec, hc]) (by rw [inv_one, Units.val_one, Matrix.vecMul_one, hx])
  exact (S.killsAndInverts_iff h ξ₂ η₂ (fun _ => rfl)).mpr ⟨by rw [ht]; exact hT, key.mp hF⟩

set_option maxHeartbeats 1600000 in
lemma chartHom_ext (φ φ' : S.ChartPolynomialRing h →+* S.ChartLocalization h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution p))
    (h2 : ∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X (some (Sum.inr j))))
    (h1' : ∀ p : S.ParameterPolynomialRing, φ' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution p))
    (h2' : ∀ j, φ' (MvPolynomial.X j) = algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X (some (Sum.inr j)))) :
    φ = φ' := by
  have hP : ∀ y : S.LocalizedParameterRing h, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) y)) =
      φ' (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) y)) := by
    have := IsLocalization.ringHom_ext (M := Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
      (S := S.LocalizedParameterRing h)
      (j := (φ.comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)))
      (k := (φ'.comp MvPolynomial.C).comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)))
      (RingHom.ext fun p => (h1 p).trans (h1' p).symm)
    exact fun y => RingHom.congr_fun this y
  have hreg : _root_.IsRegular (MvPolynomial.X none : S.ParameterRing) := MvPolynomial.isRegular_X
  have hT : ∀ ψ : S.ChartPolynomialRing h →+* S.ChartLocalization h, (∀ p : S.ParameterPolynomialRing,
      ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution p)) →
      ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) =
        algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none) := by
    intro ψ hψ; exact (hψ S.parameterVariable).trans (congrArg _ S.coordinateMap_parameter)
  have hBB : ∀ b : S.chartDilatation h, φ (MvPolynomial.C b) = φ' (MvPolynomial.C b) := by
    intro b
    obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : S.LocalizedParameterRing h),
        (b : Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) *
          algebraMap (S.LocalizedParameterRing h) (Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
            (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ^ n = algebraMap (S.LocalizedParameterRing h) _ a :=
      IsLocalization.Away.surj (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) _
    have hb : b * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ n =
        algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
      exact ha
    have e : ∀ ψ : S.ChartPolynomialRing h →+* S.ChartLocalization h, (∀ p : S.ParameterPolynomialRing,
        ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
          algebraMap S.ParameterRing (S.ChartLocalization h) (S.parameterSubstitution p)) →
        ψ (MvPolynomial.C b) * algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none ^ n) =
          ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a)) := by
      intro ψ hψ
      have e1 : algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none ^ n) =
          ψ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) ^ n :=
        (map_pow _ _ _).trans (congrArg (· ^ n) (hT ψ hψ).symm)
      have e2 : MvPolynomial.C (b * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ n) =
          (MvPolynomial.C b * MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
            (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable)) ^ n : S.ChartPolynomialRing h) :=
        (map_mul MvPolynomial.C _ _).trans (congrArg _ (map_pow MvPolynomial.C _ n))
      have e3 := (congrArg ψ e2).trans ((map_mul ψ _ _).trans (congrArg _ (map_pow ψ _ n)))
      exact (congrArg _ e1).trans (e3.symm.trans (congrArg (fun z => ψ (MvPolynomial.C z)) hb))
    exact SaturatedDescent.mul_right_cancel_of_isLocalization (R₁ := S.ParameterRing) (S₁ := S.ChartLocalization h) (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
      (hreg.pow n) _ _ ((e φ h1).trans ((hP a).trans (e φ' h1').symm))
  exact MvPolynomial.ringHom_ext hBB (fun j => (h2 j).trans (h2' j).symm)

set_option maxHeartbeats 1600000 in
theorem descent_of_invariance (hL62 : S.SmoothChartsExist) (hL63 : S.FormalFiberInvariance) : S.FormalFiberIdealDescription := by
  intro h hh
  obtain ⟨φ₀, h1, h2, hsm, -⟩ := hL62.1 h hh
  obtain ⟨𝔞, 𝔟, h𝔞, hmain⟩ := SaturatedDescent.exists_descent_of_smooth φ₀ hsm (c₁ := S.chartEquationIdeal h) (d := S.chartUnitCandidateLoc h)
    (fun D _ _ η₁ η₂ he hg => S.baseInvariant_of_frame_invariance h hL63 φ₀ h1 h2 D η₁ η₂ he hg)
  have hT0 : φ₀ (S.chartParameter h ^ S.innerBound) = algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none ^ S.innerBound) :=
    (map_pow φ₀ _ _).trans ((congrArg (· ^ S.innerBound) ((h1 S.parameterVariable).trans (congrArg _ S.coordinateMap_parameter))).trans
      (map_pow _ _ _).symm)
  refine ⟨𝔞, 𝔟, h𝔞 ?_, ?_⟩
  · rw [Ideal.mem_comap, hT0]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl))
  · intro φ hφ1 hφ2 Λ _ _ _ ξ hu hT
    have hφ : φ = φ₀ := S.chartHom_ext h φ φ₀ hφ1 hφ2 h1 h2
    subst hφ
    exact (and_iff_right hT).symm.trans
      ((S.killsAndInverts_iff h ξ _ (fun x => IsLocalization.Away.lift_eq _ hu x)).symm.trans
        (hmain Λ (IsLocalization.Away.lift _ hu)))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
