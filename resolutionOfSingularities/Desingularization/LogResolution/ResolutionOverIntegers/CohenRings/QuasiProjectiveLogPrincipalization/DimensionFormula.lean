import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DepthRegularSequence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonoidAlgebraAugmentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RegularSystemComplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerDifferentialRank
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension
open IsLocalRing MvPolynomial
universe u

theorem height_add_ringKrullDim_quotient_eq (T : Type u) [CommRing T] [IsRegularLocalRing T] (I : Ideal T) [I.IsPrime] :
    (I.height : WithBot ℕ∞) + ringKrullDim (T ⧸ I) = ringKrullDim T := by
  refine le_antisymm (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_add_ringKrullDim_quotient_le I) ?_
  obtain ⟨d, y, hy, hd⟩ : ∃ (d : ℕ) (y : Fin d → T), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters y ∧ ringKrullDim T = d := by
    obtain ⟨c, y, -, hs, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.exists_complement_of_isPartOfRegularSystemOfParameters (R := T) (s := 0) Fin.elim0
      ⟨fun l => l.elim0, linearIndependent_empty_type⟩
    rw [Set.range_eq_empty, Set.empty_union] at hs
    rw [Nat.zero_add] at hd
    exact ⟨c, y, Desingularization.LogResolution.ExistenceOfResolution.LocalDescent.RegularLocalRings.RegularSystemsOfParameters.Descent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal y hs hd, hd⟩
  have h := (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedChartRing.isPartOfRegularSystemOfParameters_iff y).1 hy
  rw [hd]
  exact depth_le_height_add_ringKrullDim_quotient ⟨List.ofFn y, by simp, by simpa using h.1,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.isWeaklyRegular_of_isPartRegularSystemOfParameters d T y h⟩ I

theorem exists_height_ker_add_trdeg_eq {k E : Type u} [Field k] [Field E] [Algebra k E] {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] E)
    (hf : ∀ x : E, ∃ a b, f b ≠ 0 ∧ x * f b = f a) :
    ∃ h d : ℕ, (RingHom.ker f).height = h ∧ Algebra.trdeg k E = d ∧ h + d = n := by
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨h, d, h1, h2, h3⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis.dimensionFormula k (MvPolynomial (Fin n) k) n
    (by rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing]; simp) _ hp
  refine ⟨h, d, h1, ?_, h3⟩
  let _ : Algebra (MvPolynomial (Fin n) k ⧸ RingHom.ker f) E := (Ideal.kerLiftAlg f).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k ⧸ RingHom.ker f) E :=
    .of_algebraMap_eq fun c => ((Ideal.kerLiftAlg f).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin n) k ⧸ RingHom.ker f) E :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.kerLiftAlg_injective f)
  have : IsFractionRing (MvPolynomial (Fin n) k ⧸ RingHom.ker f) E := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨a, b, hb, e⟩ := hf x
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b, (eq_div_iff hb).2 e⟩
  rw [← h2]
  exact ((FractionRing.algEquiv (MvPolynomial (Fin n) k ⧸ RingHom.ker f) E).restrictScalars k).trdeg_eq.symm

theorem ringKrullDim_add_trdeg_residueField_eq {Λ L K R : Type u} [CommRing Λ] [IsRegularLocalRing Λ] [Field L] [Algebra Λ L] [IsFractionRing Λ L]
    [Field K] [Algebra L K] [CommRing R] [IsLocalRing R] [Algebra Λ R] [IsLocalHom (algebraMap Λ R)] (ι : R →+* K)
    (hι : Function.Injective ι) (hc : ∀ c, ι (algebraMap Λ R c) = algebraMap L K (algebraMap Λ L c))
    (hK : ∀ x : K, ∃ a b, ι b ≠ 0 ∧ x * ι b = ι a) {n : ℕ} (ψ : MvPolynomial (Fin n) Λ →ₐ[Λ] R)
    (hψ : ∀ r : R, ∃ a b, IsUnit (ψ b) ∧ r * ψ b = ψ a) :
    ∃ d g : ℕ, Algebra.trdeg (ResidueField Λ) (ResidueField R) = d ∧ Algebra.trdeg L K = g ∧
      ringKrullDim R + d = ringKrullDim Λ + g := by
  let P : Ideal (MvPolynomial (Fin n) Λ) := (maximalIdeal R).comap ψ
  have hPm : P.comap (algebraMap Λ (MvPolynomial (Fin n) Λ)) = maximalIdeal Λ := by
    ext c
    simp only [P, Ideal.mem_comap, AlgHom.commutes, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
  have : P.LiesOver (maximalIdeal Λ) := ⟨hPm.symm⟩
  let fb : MvPolynomial (Fin n) (ResidueField Λ) →ₐ[ResidueField Λ] ResidueField R :=
    aeval fun i => residue R (ψ (X i))
  have hfb : ∀ a, fb (map (residue Λ) a) = residue R (ψ a) := fun a => by
    have : fb.toRingHom.comp (map (residue Λ)) = (residue R).comp ψ.toRingHom := by
      refine ringHom_ext (fun c => ?_) fun i => by simp [fb]
      simp only [fb, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [← algebraMap_eq, ψ.commutes]; rfl
    exact RingHom.congr_fun this a
  obtain ⟨h₁, d, e₁, hd, s₁⟩ := exists_height_ker_add_trdeg_eq fb fun x => by
    obtain ⟨r, rfl⟩ := residue_surjective x
    obtain ⟨a, b, hb, e⟩ := hψ r
    exact ⟨map (residue Λ) a, map (residue Λ) b, by rw [hfb]; exact (hb.map _).ne_zero,
      by rw [hfb, hfb, ← map_mul, e]⟩
  have hsur := map_surjective (σ := Fin n) (residue Λ) residue_surjective
  have hker : (maximalIdeal Λ).map (algebraMap Λ (MvPolynomial (Fin n) Λ)) =
      RingHom.ker (map (σ := Fin n) (residue Λ)) := by
    rw [ker_map, ker_residue]; rfl
  have hP : P.height = (maximalIdeal Λ).height + h₁ := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal Λ) P, ← e₁]
    let E := (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsur)
    rw [← E.height_comap (RingHom.ker fb)]
    congr 2
    refine Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (Ideal.map_le_iff_le_comap.2 hPm.ge)]
    ext a
    show _ ↔ fb (map (residue Λ) a) = 0
    rw [hfb, residue_eq_zero_iff]; rfl
  let fg : MvPolynomial (Fin n) L →ₐ[L] K := aeval fun i => ι (ψ (X i))
  have hfg : ∀ a, fg (map (algebraMap Λ L) a) = ι (ψ a) := fun a => by
    have : fg.toRingHom.comp (map (algebraMap Λ L)) = ι.comp ψ.toRingHom := by
      refine ringHom_ext (fun c => ?_) fun i => by simp [fg]
      simp only [fg, RingHom.comp_apply, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [← algebraMap_eq, ψ.commutes, hc]
    exact RingHom.congr_fun this a
  obtain ⟨h₂, g, e₂, hg, s₂⟩ := exists_height_ker_add_trdeg_eq fg fun x => by
    obtain ⟨r, r', hr', e⟩ := hK x
    obtain ⟨a, b, hb, ea⟩ := hψ r
    obtain ⟨a', b', hb', ea'⟩ := hψ r'
    refine ⟨map (algebraMap Λ L) (a * b'), map (algebraMap Λ L) (a' * b), ?_, ?_⟩
    · rw [hfg, map_mul, ← ea', map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero hr' (hb'.map ι).ne_zero) (hb.map ι).ne_zero
    · rw [hfg, hfg, map_mul ψ, map_mul ψ, ← ea, ← ea']
      simp only [map_mul]; rw [← e]; ring
  have hregm : IsRegularLocalRing (Localization.AtPrime (maximalIdeal Λ)) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.atUnits Λ (maximalIdeal Λ).primeCompl
      (S := Localization.AtPrime _)
      (fun x hx => by
        exact (by simpa [Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx : IsUnit x))).toRingEquiv
  have := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_mvPolynomial_of_comap Λ (Fin n) P (Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq hPm.symm hregm)
  let F : Localization.AtPrime P →+* R := IsLocalization.lift (M := P.primeCompl) (g := ψ.toRingHom) fun y => by
    by_contra hn; exact y.2 hn
  have hF : ∀ a, F (algebraMap _ _ a) = ψ a := fun a => IsLocalization.lift_eq _ a
  have hFs : Function.Surjective F := fun r => by
    obtain ⟨a, b, hb, e⟩ := hψ r
    have hbP : b ∈ P.primeCompl := fun h => h hb
    refine ⟨IsLocalization.mk' _ a ⟨b, hbP⟩, hb.mul_right_cancel ?_⟩
    rw [e, ← hF b, ← map_mul, IsLocalization.mk'_spec _ a ⟨b, hbP⟩, hF]
  have : IsDomain R := hι.isDomain ι
  have : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
  have hcat := height_add_ringKrullDim_quotient_eq _ (RingHom.ker F)
  let _ : Algebra (MvPolynomial (Fin n) Λ) (MvPolynomial (Fin n) L) := algebraMvPolynomial
  have hI : (RingHom.ker F).height = h₂ := by
    rw [← IsLocalization.height_under P.primeCompl (RingHom.ker F), ← e₂,
      ← IsLocalization.height_under ((nonZeroDivisors Λ).map (C (σ := Fin n))) (RingHom.ker fg)]
    congr 1
    ext a
    show F (algebraMap _ _ a) = 0 ↔ fg (map (algebraMap Λ L) a) = 0
    rw [hF, hfg, map_eq_zero_iff ι hι]
  rw [hI, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hFs),
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), hP, WithBot.coe_add,
    maximalIdeal_height_eq_ringKrullDim] at hcat
  refine ⟨d, g, hd, hg, ?_⟩
  have hh : ((h₂ : ℕ∞) : WithBot ℕ∞) + (ringKrullDim R + d) =
      ((h₂ : ℕ∞) : WithBot ℕ∞) + (ringKrullDim Λ + g) := by
    have h3 : ((h₁ : ℕ∞) : WithBot ℕ∞) + d = ((h₂ : ℕ∞) : WithBot ℕ∞) + g := by
      exact_mod_cast s₁.trans s₂.symm
    rw [← add_assoc, hcat, add_assoc, h3, add_left_comm]
  rw [add_comm, add_comm ((h₂ : ℕ∞) : WithBot ℕ∞)] at hh
  exact ENat.WithBot.add_natCast_cancel.1 hh

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DepthDimension
