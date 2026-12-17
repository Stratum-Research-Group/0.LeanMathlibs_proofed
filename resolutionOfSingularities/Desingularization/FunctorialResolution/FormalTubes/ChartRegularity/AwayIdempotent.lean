import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.CompletionMaps
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.BaseChangeAlgebras
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.IdempotentLocalization
import Desingularization.FunctorialResolution.FormalTubes.TubeChartPoints.LevelIdeals
import Desingularization.FunctorialResolution.AdicRegularityDescent.PulledBackIdeal
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.AdicRegularityDescent

noncomputable section

private theorem setNorm_map_of_comp {k S S' κ : Type u} [Field k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra k S'] [Field κ] [Algebra k κ] (f : S →+* S') (ξ' : S' →ₐ[k] HahnRing κ) (ξ : S →ₐ[k] HahnRing κ)
    (hξ : ∀ x, ξ x = ξ' (f x)) (J : Ideal S) :
    setNorm ξ' ((J.map f : Ideal S') : Set S') = setNorm ξ (J : Set S) := by
  unfold setNorm
  have hbdd₁ : BddAbove ((fun a => hahnNorm (ξ a)) '' (J : Set S)) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  have hbdd₂ : BddAbove ((fun a => hahnNorm (ξ' a)) '' ((J.map f : Ideal S') : Set S')) :=
    ⟨1, by rintro _ ⟨a, -, rfl⟩; exact HahnNorm.hahnNorm_le_one _⟩
  have hne₁ : ((fun a => hahnNorm (ξ a)) '' (J : Set S)).Nonempty := ⟨_, 0, J.zero_mem, rfl⟩
  have hM : 0 ≤ sSup ((fun a => hahnNorm (ξ a)) '' (J : Set S)) := by
    have h0 := le_csSup hbdd₁ ⟨(0 : S), J.zero_mem, rfl⟩
    simpa [HahnNorm.hahnNorm_zero] using h0
  have hsub : (fun a => hahnNorm (ξ a)) '' (J : Set S) ⊆
      (fun a => hahnNorm (ξ' a)) '' ((J.map f : Ideal S') : Set S') := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨f a, Ideal.mem_map_of_mem f ha, by simp only [hξ]⟩
  have hle : ∀ y ∈ J.map f, hahnNorm (ξ' y) ≤ sSup ((fun a => hahnNorm (ξ a)) '' (J : Set S)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [← hξ]
      exact le_csSup hbdd₁ ⟨a, ha, rfl⟩
    | zero => simpa [HahnNorm.hahnNorm_zero] using hM
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      calc hahnNorm (ξ' a) * hahnNorm (ξ' x) ≤ 1 * sSup ((fun a => hahnNorm (ξ a)) '' (J : Set S)) :=
            mul_le_mul (HahnNorm.hahnNorm_le_one _) hx (HahnNorm.hahnNorm_nonneg _) zero_le_one
        _ = sSup ((fun a => hahnNorm (ξ a)) '' (J : Set S)) := one_mul _
  apply le_antisymm
  · apply csSup_le (hne₁.mono hsub)
    rintro _ ⟨y, hy, rfl⟩
    exact hle y hy
  · exact csSup_le_csSup hbdd₂ hne₁ hsub

private theorem awayMvPolynomialMap_algebraMap_scalar {k R R' : Type u} [Field k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] {σZ : Type} (f : R →ₐ[k] R') (s : MvPolynomial σZ k) (r : k) :
    awayMvPolynomialMap f s (algebraMap k (Localization.Away (MvPolynomial.map (algebraMap k R) s)) r) =
      algebraMap k (Localization.Away (MvPolynomial.map (algebraMap k R') s)) r := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial σZ R) (Localization.Away (MvPolynomial.map (algebraMap k R) s)),
    IsScalarTower.algebraMap_apply k (MvPolynomial σZ R') (Localization.Away (MvPolynomial.map (algebraMap k R') s))]
  erw [awayMvPolynomialMap_algebraMap]
  congr 1
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, MvPolynomial.map_C, RingHom.coe_coe,
    AlgHom.commutes]

private def awayMvPolynomialAlgHom {k R R' : Type u} [Field k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] {σZ : Type} (f : R →ₐ[k] R') (s : MvPolynomial σZ k) :
    Localization.Away (MvPolynomial.map (algebraMap k R) s) →ₐ[k]
      Localization.Away (MvPolynomial.map (algebraMap k R') s) :=
  { awayMvPolynomialMap f s with commutes' := awayMvPolynomialMap_algebraMap_scalar f s }

private theorem awayMvPolynomialAlgHom_apply {k R R' : Type u} [Field k] [CommRing R] [CommRing R']
    [Algebra k R] [Algebra k R'] {σZ : Type} (f : R →ₐ[k] R') (s : MvPolynomial σZ k)
    (x : Localization.Away (MvPolynomial.map (algebraMap k R) s)) :
    awayMvPolynomialAlgHom f s x = awayMvPolynomialMap f s x := rfl

theorem regularOverNormalizedCharts_away_idempotent (hCR : RegularityAlongAdicApproximation.{u}) (k : Type u) [Field k] [PerfectField k] (B₁ A₁ : Type u) [CommRing B₁]
    [CommRing A₁] [Algebra k B₁] [Algebra k A₁] (TB : B₁) (TA : A₁) (c : ℕ)
    (θ : B₁ →ₐ[k] AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)})
      (MvPolynomial (Fin c) A₁))
    (hAN : IsNoetherianRing A₁) (hAft : Algebra.FiniteType k A₁) (hTA : TA ∈ nonZeroDivisors A₁)
    (hBN : IsNoetherianRing B₁) (hTB : TB ∈ nonZeroDivisors B₁)
    (hθT : θ TB = algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA))
    (hθ : ∀ n : ℕ, (∀ x : (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)), ∃ b : B₁, x - θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n}) ∧
      ∀ b : B₁, θ b ∈ Ideal.span {algebraMap (MvPolynomial (Fin c) A₁) (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁)) (MvPolynomial.C TA) ^ n} → b ∈ Ideal.span {TB ^ n})
    (σZ : Type) [Fintype σZ] (s : MvPolynomial σZ k) (k₀ : ℕ) (hs : ∃ z₀ : σZ → k, MvPolynomial.eval z₀ s ≠ 0)
    (JB : Ideal (Localization.Away (MvPolynomial.map (algebraMap k B₁) s))) (JFF : Ideal A₁)
    (hJB : algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB) ^ k₀ ∈ JB)
    (hJFF : TA ^ k₀ ∈ JFF)
    (hreg : RegularOverParameter JB (algebraMap (MvPolynomial σZ B₁) (Localization.Away (MvPolynomial.map (algebraMap k B₁) s)) (MvPolynomial.C TB)))
    (hcomp : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ (η : Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s) →ₐ[k] HahnRing κ)
          (ηC : AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁) →ₐ[k] HahnRing κ)
          (ξ : Localization.Away (MvPolynomial.map (algebraMap k B₁) s) →ₐ[k] HahnRing κ),
          (∀ x : MvPolynomial (Fin c) A₁, ηC (algebraMap (MvPolynomial (Fin c) A₁) _ x) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C x))) →
          (∀ b : B₁, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.C b)) = ηC (θ b)) →
          (∀ z : σZ, ξ (algebraMap (MvPolynomial σZ B₁) _ (MvPolynomial.X z)) = η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.X z))) →
          0 < hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) →
          hahnNorm (η (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA)))) < 1 →
          setNorm ξ (JB : Set _) = setNorm η ((JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
            (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
            (MvPolynomial.C.comp MvPolynomial.C)) : Set _)))
    (e : A₁) (he : IsIdempotentElem e) [IsDomain (Localization.Away e)] [IsIntegrallyClosed (Localization.Away e)] :
    NormalizedBlowupRegularOver (JFF.map (algebraMap A₁ (Localization.Away e))) (algebraMap A₁ (Localization.Away e) TA) := by
  classical
  have hsurjA : Function.Surjective (algebraMap A₁ (Localization.Away e)) := away_idempotent_surjective he
  have he1 : algebraMap A₁ (Localization.Away e) e = 1 := away_idempotent_algebraMap_self he
  haveI hAN' : IsNoetherianRing (Localization.Away e) :=
    IsLocalization.isNoetherianRing (Submonoid.powers e) _ hAN
  have hAft' : Algebra.FiniteType k (Localization.Away e) :=
    hAft.of_surjective (IsScalarTower.toAlgHom k A₁ (Localization.Away e)) hsurjA
  have hTA' : algebraMap A₁ (Localization.Away e) TA ∈ nonZeroDivisors (Localization.Away e) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
    have h1 : e * TA = 0 := (away_idempotent_algebraMap_eq_zero_iff he TA).1 h0
    have h2 : e = 0 := (mem_nonZeroDivisors_iff.1 hTA).2 e h1
    have h3 : algebraMap A₁ (Localization.Away e) e = 0 :=
      (away_idempotent_algebraMap_eq_zero_iff he e).2 (by rw [h2, zero_mul])
    rw [he1] at h3
    exact one_ne_zero h3
  let φ : MvPolynomial (Fin c) A₁ →ₐ[k] MvPolynomial (Fin c) (Localization.Away e) :=
    MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k A₁ (Localization.Away e))
  have hφ : ∀ p, (φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) p =
      MvPolynomial.map (algebraMap A₁ (Localization.Away e)) p := fun _ => rfl
  have ht : (φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) (MvPolynomial.C TA) =
      MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA) := by
    rw [hφ, MvPolynomial.map_C]
  have hsurj : Function.Surjective φ := fun p => by
    obtain ⟨q, hq⟩ := MvPolynomial.map_surjective _ hsurjA p
    exact ⟨q, (hφ q).trans hq⟩
  have hε : φ (MvPolynomial.C e) = 1 := by
    change (φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) (MvPolynomial.C e) = 1
    rw [hφ, MvPolynomial.map_C, he1, map_one]
  have hker : ∀ r, φ r = 0 → MvPolynomial.C e * r = 0 := by
    intro r hr
    ext m
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero_apply]
    have h := congrArg (MvPolynomial.coeff m) hr
    change MvPolynomial.coeff m ((φ : MvPolynomial (Fin c) A₁ →+* MvPolynomial (Fin c) (Localization.Away e)) r) = _ at h
    rw [hφ, MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply] at h
    exact (away_idempotent_algebraMap_eq_zero_iff he _).1 h
  obtain ⟨b, hb⟩ := (hθ 1).1 (algebraMap (MvPolynomial (Fin c) A₁)
    (AdicCompletion (Ideal.span {(MvPolynomial.C TA : MvPolynomial (Fin c) A₁)}) (MvPolynomial (Fin c) A₁))
    (MvPolynomial.C e))
  rw [pow_one, Ideal.mem_span_singleton'] at hb
  obtain ⟨w, hw⟩ := hb
  have hu := isUnit_completionMap_image φ (MvPolynomial.C TA) (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA))
    ht (MvPolynomial.C e) hε θ b w hw.symm
  haveI hBN' : IsNoetherianRing (Localization.Away b) :=
    IsLocalization.isNoetherianRing (Submonoid.powers b) _ hBN
  have hTBker : ∀ x : Localization.Away b, x * algebraMap B₁ (Localization.Away b) TB = 0 → x = 0 := by
    intro x hx
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) x
    rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨d, hd⟩ := hx
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨d, ?_⟩
    have hd' : ((d : B₁) * a) * TB = 0 := by rw [show ((d : B₁) * a) * TB = (d : B₁) * (TB * a) by ring]; exact hd
    exact (mem_nonZeroDivisors_iff.1 hTB).2 _ hd'
  have hTB' : algebraMap B₁ (Localization.Away b) TB ∈ nonZeroDivisors (Localization.Away b) :=
    mem_nonZeroDivisors_iff.2 ⟨fun x hx => hTBker x (by rw [mul_comm]; exact hx), hTBker⟩
  have hθT' : awayCompletionMap φ (MvPolynomial.C TA) (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)) ht θ b hu
      (algebraMap B₁ (Localization.Away b) TB) =
      algebraMap (MvPolynomial (Fin c) (Localization.Away e))
        (ParameterCompletion (MvPolynomial (Fin c) (Localization.Away e)) (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)))
        (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)) := by
    rw [awayCompletionMap_algebraMap, hθT]
    exact (completionMap_algebraMap _ _ _ ht _).trans (by rw [ht])
  have hθ' := fun n => awayCompletionMap_bijective_mod_pow (φ := φ) (t := MvPolynomial.C TA)
    (t' := MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)) (ht := ht) (ε := MvPolynomial.C e) (θ := θ) (b := b) (w := w)
    (hb := hw.symm) (hsurj := hsurj) (hker := hker) (TB := TB) (hθ := hθ) (hu := hu) n
  have hJB' : algebraMap (MvPolynomial σZ (Localization.Away b)) (Localization.Away (MvPolynomial.map (algebraMap k (Localization.Away b)) s))
      (MvPolynomial.C (algebraMap B₁ (Localization.Away b) TB)) ^ k₀ ∈ JB.map (localizedCoefficientsMap b s) := by
    have h := Ideal.mem_map_of_mem (localizedCoefficientsMap b s) hJB
    rwa [map_pow, localizedCoefficientsMap_algebraMap, MvPolynomial.map_C] at h
  have hreg' := regularOverBlowup_localization_map b s JB _ hreg
  rw [localizedCoefficientsMap_algebraMap, MvPolynomial.map_C] at hreg'
  have hJFF' : algebraMap A₁ (Localization.Away e) TA ^ k₀ ∈ JFF.map (algebraMap A₁ (Localization.Away e)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hJFF
  refine hCR k (Localization.Away b) (Localization.Away e) (algebraMap B₁ (Localization.Away b) TB)
    (algebraMap A₁ (Localization.Away e) TA) c
    (awayCompletionMap φ (MvPolynomial.C TA) (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)) ht θ b hu)
    hAN' inferInstance inferInstance hAft' hTA' hBN' hTB' hθT' hθ'
    σZ s k₀ hs (JB.map (localizedCoefficientsMap b s)) (JFF.map (algebraMap A₁ (Localization.Away e)))
    hJB' hJFF' hreg' ?_
  intro κ _ _ hκ η' ηC' ξ' h1 h2 h3 h4 h5
  rw [setNorm_map_of_comp (localizedCoefficientsMap b s) ξ'
    (ξ'.comp (awayMvPolynomialAlgHom (IsScalarTower.toAlgHom k B₁ (Localization.Away b)) s)) (fun _ => rfl) JB]
  have hid : (JFF.map (algebraMap A₁ (Localization.Away e))).map
      ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away e)))
        (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) (Localization.Away e))) s))).comp
        (MvPolynomial.C.comp MvPolynomial.C)) =
      (JFF.map ((algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁))
        (Localization.Away (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s))).comp
        (MvPolynomial.C.comp MvPolynomial.C))).map (awayMvPolynomialMap φ s) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    erw [awayMvPolynomialMap_algebraMap]
    rw [MvPolynomial.map_C, hφ, MvPolynomial.map_C]
  have hηT : (η'.comp (awayMvPolynomialAlgHom φ s))
      (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) A₁)) _ (MvPolynomial.C (MvPolynomial.C TA))) =
      η' (algebraMap (MvPolynomial σZ (MvPolynomial (Fin c) (Localization.Away e))) _
        (MvPolynomial.C (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)))) := by
    rw [AlgHom.comp_apply, awayMvPolynomialAlgHom_apply]
    erw [awayMvPolynomialMap_algebraMap]
    rw [MvPolynomial.map_C, ht]
  rw [hid, setNorm_map_of_comp (awayMvPolynomialMap φ s) η' (η'.comp (awayMvPolynomialAlgHom φ s)) (fun _ => rfl)]
  refine hcomp κ hκ (η'.comp (awayMvPolynomialAlgHom φ s))
    (ηC'.comp (completionAlgHom φ (MvPolynomial.C TA) (MvPolynomial.C (algebraMap A₁ (Localization.Away e) TA)) ht))
    (ξ'.comp (awayMvPolynomialAlgHom (IsScalarTower.toAlgHom k B₁ (Localization.Away b)) s)) ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, completionAlgHom_apply, awayMvPolynomialAlgHom_apply]
    refine (congrArg ηC' (completionMap_algebraMap _ _ _ ht x)).trans ((h1 _).trans ?_)
    erw [awayMvPolynomialMap_algebraMap]
    rw [MvPolynomial.map_C]
  · intro b₀
    rw [AlgHom.comp_apply, AlgHom.comp_apply, completionAlgHom_apply, awayMvPolynomialAlgHom_apply]
    erw [awayMvPolynomialMap_algebraMap]
    rw [MvPolynomial.map_C]
    refine (h2 _).trans ?_
    congr 1
    exact awayCompletionMap_algebraMap _ _ _ ht _ _ hu b₀
  · intro z
    rw [AlgHom.comp_apply, AlgHom.comp_apply, awayMvPolynomialAlgHom_apply, awayMvPolynomialAlgHom_apply]
    erw [awayMvPolynomialMap_algebraMap, awayMvPolynomialMap_algebraMap]
    rw [MvPolynomial.map_X, MvPolynomial.map_X]
    exact h3 z
  · rw [hηT]; exact h4
  · rw [hηT]; exact h5

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
