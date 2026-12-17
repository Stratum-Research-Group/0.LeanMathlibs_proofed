import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.IntegralTensorProduct
import Desingularization.SemistableReduction.SncBlowups.StandardEtaleIndependence
import Desingularization.SemistableReduction.SncBlowups.FormallyUnramifiedLogCoordinates
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal
universe u

theorem sncLogCoordIsNormal_of_perfectBaseField (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : SncLogCoordIsNormal k := by
  intro K _ _ R πR C hEss hC
  classical
  have hB := subalgebraSpectrumProperties k
  obtain ⟨A₀, hA₀fg, hA₀frac, hRA₀⟩ := hEss
  have hA₀R : A₀ ≤ R := le_of_mem_spec hB hRA₀
  have htR : ∀ i, coordsInField C i ∈ R := coordsInField_mem C hC
  set A : Subalgebra k K := A₀ ⊔ Algebra.adjoin k (Set.range (coordsInField C)) with hAdef
  have hAfg : A.FG := hA₀fg.sup ⟨Finset.univ.image (coordsInField C), by simp [Finset.coe_image]⟩
  have hAR : A ≤ R := sup_le hA₀R (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact htR i))
  have hRA : R ∈ Desingularization.LogRegularModels.spec A := hB.mid hRA₀ le_sup_left hAR
  have htA : ∀ i, coordsInField C i ∈ A := fun i => (le_sup_right : Algebra.adjoin k (Set.range (coordsInField C)) ≤ A)
    (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hAfrac : SpansFractionField A := fun x => by
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hA₀frac x
    exact ⟨a, le_sup_left (a := A₀) ha, b, le_sup_left (a := A₀) hb, hb0, hx⟩
  obtain ⟨p, hp, hpU, -, hLoc⟩ := hB.atPrime hAR hRA
  letI algAR : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  haveI := hLoc
  haveI : IsLocalRing R := (hB.loc_iff).mp (hB.spec_iff.mp hRA).1
  let tA : CoordIndex C → A := fun i => ⟨coordsInField C i, htA i⟩
  let tR : CoordIndex C → R := fun i => ⟨coordsInField C i, htR i⟩
  letI algPA : Algebra (MvPolynomial (CoordIndex C) k) A := (MvPolynomial.aeval tA).toRingHom.toAlgebra
  letI algPR : Algebra (MvPolynomial (CoordIndex C) k) R := (MvPolynomial.aeval tR).toRingHom.toAlgebra
  letI algPK : Algebra (MvPolynomial (CoordIndex C) k) K := (MvPolynomial.aeval (coordsInField C)).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (CoordIndex C) k) R := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval tR (MvPolynomial.C c); rw [MvPolynomial.aeval_C])
  have : IsScalarTower k (MvPolynomial (CoordIndex C) k) A := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval tA (MvPolynomial.C c); rw [MvPolynomial.aeval_C])
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have : IsScalarTower (MvPolynomial (CoordIndex C) k) A R := IsScalarTower.of_algebraMap_eq (fun q => by
    change MvPolynomial.aeval tR q = Subalgebra.inclusion hAR (MvPolynomial.aeval tA q)
    rw [MvPolynomial.comp_aeval_apply]; rfl)
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hAfg
  have : Algebra.FiniteType (MvPolynomial (CoordIndex C) k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ A
  have : Algebra.EssFiniteType A R := Algebra.EssFiniteType.of_isLocalization R p.primeCompl
  have : Algebra.EssFiniteType k R := Algebra.EssFiniteType.comp k A R
  have hunR : Algebra.FormallyUnramified (MvPolynomial (CoordIndex C) k) R :=
    formallyUnramified_of_isSncLogCoord hB C hC (fun i => by
      change ((MvPolynomial.aeval tR (MvPolynomial.X i) : R) : K) = _; simp [tR])
  let e : R ≃ₐ[A] Localization.AtPrime p :=
    IsLocalization.algEquiv p.primeCompl R (Localization.AtPrime p)
  have : Algebra.IsUnramifiedAt (MvPolynomial (CoordIndex C) k) p :=
    Algebra.FormallyUnramified.of_equiv (e.restrictScalars (MvPolynomial (CoordIndex C) k))
  obtain ⟨f, hfp, Pr, ψ, hψ⟩ := Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn
    (R := MvPolynomial (CoordIndex C) k) p
  have hf0 : (f : K) ≠ 0 := by
    intro h
    apply hfp
    have : f = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem
  have hfU : Desingularization.LogRegularModels.IsUnitIn R (f : K) := by
    by_contra h; exact hfp ((hpU f).mpr h)
  let valP : A →ₐ[MvPolynomial (CoordIndex C) k] K :=
    { toRingHom := (algebraMap A K)
      commutes' := fun q => by
        change ((MvPolynomial.aeval tA q : A) : K) = MvPolynomial.aeval (coordsInField C) q
        rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]; rfl }
  have hvalP : ∀ a : A, valP a = (a : K) := fun a => rfl
  have hunit : ∀ y : Submonoid.powers f, IsUnit (valP y) := by
    rintro ⟨y, n, rfl⟩
    simp only [hvalP]
    exact (isUnit_iff_ne_zero.mpr hf0).pow n
  let lam : Localization.Away f →ₐ[MvPolynomial (CoordIndex C) k] K := IsLocalization.liftAlgHom hunit
  have hlamA : ∀ a : A, lam (algebraMap A _ a) = (a : K) := fun a => IsLocalization.lift_eq _ a
  have hlam : ∀ z : Localization.Away f, ∃ a : A, ∃ n : ℕ, lam z * (f : K) ^ n = (a : K) := by
    intro z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
    obtain ⟨n, hn⟩ := s.2
    refine ⟨a, n, ?_⟩
    have := congrArg lam (IsLocalization.mk'_spec (Localization.Away f) a s)
    rw [map_mul, hlamA, hlamA, ← hn] at this
    simpa using this
  let χ : Pr.Ring →ₐ[MvPolynomial (CoordIndex C) k] K := lam.comp ψ
  have hχA : ∀ a : A, ∃ u : Pr.Ring, χ u = (a : K) := by
    intro a
    obtain ⟨u, hu⟩ := hψ (algebraMap A _ a)
    exact ⟨u, by simp [χ, hu, hlamA]⟩
  have hgen : ∀ x : K, ∃ a b : Pr.Ring, χ b ≠ 0 ∧ x = χ a / χ b := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hAfrac x
    obtain ⟨ua, hua⟩ := hχA ⟨a, ha⟩
    obtain ⟨ub, hub⟩ := hχA ⟨b, hb⟩
    exact ⟨ua, ub, by rw [hub]; exact hb0, by rw [hua, hub]⟩
  have hind : AlgebraicIndependent k (coordsInField C) := algebraicIndependent_of_isStandardEtale (coordsInField C) (fun q => rfl) χ hgen (by
    rw [C.dim]; simp only [Fintype.card_sum, Fintype.card_fin]; congr 1; omega)
  have hinj : Function.Injective (algebraMap (MvPolynomial (CoordIndex C) k) K) := hind
  have hnorm := mem_range_of_isIntegral χ hinj hgen
  intro x hx
  have : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  have hA_le : ∀ a : A, (a : K) ∈ χ.range := fun a => by
    obtain ⟨u, hu⟩ := hχA a; exact ⟨u, hu⟩
  let g : A →+* χ.range := (algebraMap A K).codRestrict χ.range hA_le
  have hsm : (m • x : K) = ((m : A) : K) * x := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  have hmx : ((m : A) : K) * x ∈ χ.range := by
    apply hnorm
    obtain ⟨F, hFm, hF⟩ := hm
    refine ⟨F.map g, hFm.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have hg : (algebraMap χ.range K).comp g = algebraMap A K := by ext; rfl
    rw [hg, ← hsm]; exact hF
  obtain ⟨b, hb⟩ := hmx
  obtain ⟨a, n, han⟩ := hlam (ψ b)
  have hmU : Desingularization.LogRegularModels.IsUnitIn R ((m : A) : K) := by
    by_contra h; exact m.2 ((hpU m).mpr h)
  have hχb : χ b = lam (ψ b) := rfl
  have hU := isU_mul (isU_pow hfU n) hmU
  have hx' : x = (a : K) * ((f : K) ^ n * ((m : A) : K))⁻¹ := by
    have hb' : χ b = ((m : A) : K) * x := hb
    rw [← han, ← hχb, hb']; field_simp [hmU.2.1, hf0]
  rw [hx']
  exact R.mul_mem (hAR a.2) hU.2.2
end Desingularization.SemistableReduction.SingularLocusIdeals
