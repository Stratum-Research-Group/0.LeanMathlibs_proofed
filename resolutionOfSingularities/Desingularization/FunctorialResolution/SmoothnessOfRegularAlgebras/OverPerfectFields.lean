import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.KernelsAndMaximalIdeals
import Mathlib
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing TensorProduct KaehlerDifferential

universe u

namespace Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras

theorem kerCotangentToTensor_injective_of_surjective (k B K : Type u) [CommRing k] [CommRing B] [CommRing K]
    [Algebra k B] [Algebra k K] [Algebra B K] [IsScalarTower k B K] [Algebra.FormallySmooth k K]
    (hs : Function.Surjective (algebraMap B K)) :
    Function.Injective (kerCotangentToTensor k B K) := by
  have hsurj : Function.Surjective (IsScalarTower.toAlgHom k B K).kerSquareLift := by
    intro x
    obtain ⟨b, rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk _ b, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (IsScalarTower.toAlgHom k B K).kerSquareLift) :=
    ⟨2, by
      change RingHom.ker (IsScalarTower.toAlgHom k B K).kerSquareLift.toRingHom ^ 2 = 0
      rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]⟩
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k K) _ hsurj hnil
  have hg : (IsScalarTower.toAlgHom k B K).kerSquareLift.comp g = AlgHom.id k K :=
    AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply _ _ hsurj hnil)
  obtain ⟨l, hl⟩ := (retractionKerCotangentToTensorEquivSection (R := k) hs).symm ⟨g, hg⟩
  exact Function.LeftInverse.injective (g := l) (fun x => LinearMap.congr_fun hl x)

theorem cotangentComplexBaseChange_injective (k P S : Type u) [Field k] [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [CommRing S] [IsRegularLocalRing S] [Algebra k P] [Algebra k S] [Algebra P S]
    [IsScalarTower k P S] [Algebra.FormallySmooth k (ResidueField S)]
    (h₁ : Function.Surjective (algebraMap P S)) :
    Function.Injective (cotangentComplexBaseChange k S P (ResidueField S)) := by
  have hκ : Function.Surjective (algebraMap P (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S)]
    exact residue_surjective.comp h₁
  have hker : RingHom.ker (algebraMap P (ResidueField S)) = maximalIdeal P := by
    rw [IsScalarTower.algebraMap_eq P S (ResidueField S), ← RingHom.comap_ker]
    have : RingHom.ker (algebraMap S (ResidueField S)) = maximalIdeal S := IsLocalRing.ker_residue
    rw [this]
    exact comap_maximalIdeal_eq (algebraMap P S) h₁
  have hpure : ∀ x : ResidueField S ⊗[P] RingHom.ker (algebraMap P S), ∃ i, x = 1 ⊗ₜ i := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a i =>
      obtain ⟨p, rfl⟩ := hκ a
      exact ⟨p • i, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
    | add x y hx hy =>
      obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      exact ⟨i + j, by rw [TensorProduct.tmul_add]⟩
  have key : ∀ y ∈ maximalIdeal P * RingHom.ker (algebraMap P S),
      y ∈ RingHom.ker (algebraMap P S) ∧ ∀ hy : y ∈ RingHom.ker (algebraMap P S),
        (1 : ResidueField S) ⊗ₜ[P] (⟨y, hy⟩ : RingHom.ker (algebraMap P S)) = 0 := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      refine ⟨Ideal.mul_mem_left _ a hb, fun hab => ?_⟩
      have e : (⟨a * b, hab⟩ : RingHom.ker (algebraMap P S)) = a • ⟨b, hb⟩ := rfl
      have ha0 : algebraMap P (ResidueField S) a = 0 := by
        rw [← RingHom.mem_ker, hker]
        exact ha
      rw [e, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, ha0, TensorProduct.zero_tmul]
    · rintro a b ⟨ha, iha⟩ ⟨hb, ihb⟩
      refine ⟨add_mem ha hb, fun hab => ?_⟩
      have e : (⟨a + b, hab⟩ : RingHom.ker (algebraMap P S)) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [e, TensorProduct.tmul_add, iha ha, ihb hb, add_zero]
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨i, rfl⟩ := hpure x
  rw [cotangentComplexBaseChange_tmul, one_smul, kerToTensor_apply] at hx
  have hiκ : (i : P) ∈ RingHom.ker (algebraMap P (ResidueField S)) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply P S (ResidueField S),
      RingHom.mem_ker.mp i.2, map_zero]
  have h0 : (RingHom.ker (algebraMap P (ResidueField S))).toCotangent ⟨i, hiκ⟩ = 0 := by
    apply kerCotangentToTensor_injective_of_surjective k P (ResidueField S) hκ
    rw [kerCotangentToTensor_toCotangent, map_zero]
    exact hx
  have hm2 : (i : P) ∈ maximalIdeal P ^ 2 := hker ▸ (Ideal.toCotangent_eq_zero _ _).mp h0
  exact (key i (ker_inf_maximalIdeal_sq_le (algebraMap P S) h₁ ⟨i.2, hm2⟩)).2 i.2

theorem formallySmooth_localization_of_regular (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] :
    Algebra.FormallySmooth k (Localization.AtPrime p) := by
  obtain ⟨n, f₀, hf₀⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k A)
  let q : Ideal (MvPolynomial (Fin n) k) := p.comap f₀
  let fP : Localization.AtPrime q →ₐ[k] Localization.AtPrime p :=
    IsLocalization.liftAlgHom (M := q.primeCompl)
      (f := (IsScalarTower.toAlgHom k A (Localization.AtPrime p)).comp f₀) fun x ↦ by
        simpa using IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p)
          ⟨f₀ x.1, x.2⟩
  have hf₁ : Function.Surjective fP := by
    intro x
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
    obtain ⟨x, rfl⟩ := hf₀ x
    obtain ⟨s, rfl⟩ := hf₀ s
    refine ⟨IsLocalization.mk' (M := q.primeCompl) _ x ⟨s, hs⟩, ?_⟩
    simp [fP, IsLocalization.lift_mk', Units.mul_inv_eq_iff_eq_mul, IsUnit.liftRight]
  algebraize [fP.toRingHom]
  have : IsScalarTower k (Localization.AtPrime q) (Localization.AtPrime p) :=
    .of_algebraMap_eq' fP.comp_algebraMap.symm
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Localization.AtPrime q) :=
    .of_isLocalization q.primeCompl
  have : Algebra.FormallySmooth k (Localization.AtPrime q) := .comp _ (MvPolynomial (Fin n) k) _
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k)
    (Localization.AtPrime q)
  have : Module.Free (Localization.AtPrime q) Ω[Localization.AtPrime q⁄k] := .of_equiv e
  have : Module.Finite (Localization.AtPrime q) Ω[Localization.AtPrime q⁄k] := .equiv e
  have : Algebra.EssFiniteType k (Localization.AtPrime p) := by
    have : Algebra.EssFiniteType A (Localization.AtPrime p) := .of_isLocalization _ p.primeCompl
    exact .comp k A _
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime p)) := by
    have : Algebra.EssFiniteType (Localization.AtPrime p) (ResidueField (Localization.AtPrime p)) :=
      .of_finiteType _ _
    exact .comp k (Localization.AtPrime p) _
  have h₂ : (RingHom.ker (algebraMap (Localization.AtPrime q) (Localization.AtPrime p))).FG :=
    IsNoetherian.noetherian _
  exact (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange_residueField
    (Localization.AtPrime q) hf₁ h₂).mpr
    (cotangentComplexBaseChange_injective k (Localization.AtPrime q) (Localization.AtPrime p) hf₁)

theorem smooth_of_regular_over_perfect : Desingularization.FunctorialResolution.Ingredients.SmoothOfRegularOverPerfect.{u} := by
  unfold Desingularization.FunctorialResolution.Ingredients.SmoothOfRegularOverPerfect
  intro k _ _ A _ _ _ hreg
  have hfp : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hfs : Algebra.FormallySmooth k A := by
    rw [← Algebra.smoothLocus_eq_univ_iff]
    refine Set.eq_univ_of_forall fun x => ?_
    have := hreg x.asIdeal
    exact formallySmooth_localization_of_regular k A x.asIdeal
  exact { formallySmooth := hfs, finitePresentation := hfp }

end Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras
