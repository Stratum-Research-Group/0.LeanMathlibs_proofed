import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompleteNakayama
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.InjectivityOfEqualDimension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UniqueEmbeddingBijectivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.RegularParametersFlatDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.SeparabilityOfJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc TensorProduct

universe u

structure IsCompletionOf (O A : Type u) [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
    [IsLocalHom (algebraMap O A)] : Prop where
  noeth : IsNoetherianRing A
  complete : IsAdicComplete (maximalIdeal A) A
  ff : Module.FaithfullyFlat O A
  maxl : (maximalIdeal O).map (algebraMap O A) = maximalIdeal A
  res : Function.Bijective (ResidueField.map (algebraMap O A))

theorem map_maximalIdeal_eq_of_bijective {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (f : A →+* A')
    (hf : Function.Bijective f) : (maximalIdeal A).map f = maximalIdeal A' := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective f hf.2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    intro hu
    apply hx
    have : x = (RingEquiv.ofBijective f hf).symm (f x) := ((RingEquiv.ofBijective f hf).symm_apply_apply x).symm
    rw [this]
    exact hu.map (RingEquiv.ofBijective f hf).symm
  · intro hy
    obtain ⟨x, rfl⟩ := hf.2 y
    refine ⟨x, ?_, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
    exact fun hu => hy (hu.map f)

theorem bijective_residueFieldMap_of_bijective {A A' : Type*} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] (f : A →+* A')
    [IsLocalHom f] (hf : Function.Bijective f) : Function.Bijective (ResidueField.map f) := by
  refine ⟨(ResidueField.map f).injective, fun y => ?_⟩
  obtain ⟨a', rfl⟩ := residue_surjective y
  obtain ⟨a, rfl⟩ := hf.2 a'
  exact ⟨IsLocalRing.residue A a, ResidueField.map_residue f a⟩

section

variable {O O' A A' : Type u} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
  [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
  [Algebra O O'] [Algebra O A] [Algebra O' A'] [Algebra A A'] [Algebra O A']
  [IsScalarTower O O' A'] [IsScalarTower O A A']

theorem flat_of_flat_of_faithfullyFlat [Module.FaithfullyFlat O' A'] [Module.Flat O A'] : Module.Flat O O' := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  let g : O' ⊗[O] N →ₗ[O'] O' ⊗[O] P := TensorProduct.AlgebraTensorModule.lTensor O' O' f
  have hg : ∀ x, g x = f.lTensor O' x := fun _ => rfl
  suffices Function.Injective g by
    intro x y hxy
    exact this (by rw [hg, hg]; exact hxy)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective O' A' g]
  let eN := TensorProduct.AlgebraTensorModule.cancelBaseChange O O' A' A' N
  let eP := TensorProduct.AlgebraTensorModule.cancelBaseChange O O' A' A' P
  have key : ∀ x, eP (g.lTensor A' x) = f.lTensor A' (eN x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b n =>
        simp [g, eN, eP, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      | add y z hy hz =>
        simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hinj : Function.Injective (f.lTensor A') := Module.Flat.lTensor_preserves_injective_linearMap f hf
  intro x y hxy
  apply eN.injective
  apply hinj
  rw [← key, ← key, hxy]

theorem map_maximalIdeal_eq_of_bijective_completion [Module.FaithfullyFlat O' A']
    (hA : (maximalIdeal O).map (algebraMap O A) = maximalIdeal A)
    (hA' : (maximalIdeal O').map (algebraMap O' A') = maximalIdeal A')
    (hbij : Function.Bijective (algebraMap A A')) :
    (maximalIdeal O).map (algebraMap O O') = maximalIdeal O' := by
  have h1 : ((maximalIdeal O).map (algebraMap O O')).map (algebraMap O' A') = maximalIdeal A' := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq O A A', ← Ideal.map_map, hA]
    exact map_maximalIdeal_eq_of_bijective _ hbij
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := O') (B := A') ((maximalIdeal O).map (algebraMap O O')), h1,
    ← hA', Ideal.comap_map_eq_self_of_faithfullyFlat]

variable [IsLocalHom (algebraMap O O')] [IsLocalHom (algebraMap O A)] [IsLocalHom (algebraMap O' A')]
  [IsLocalHom (algebraMap A A')]

theorem residueFieldMap_comp_comm :
    (ResidueField.map (algebraMap O' A')).comp (ResidueField.map (algebraMap O O')) =
      (ResidueField.map (algebraMap A A')).comp (ResidueField.map (algebraMap O A)) := by
  ext x
  obtain ⟨a, rfl⟩ := residue_surjective x
  simp only [RingHom.comp_apply, ResidueField.map_residue]
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem bijective_residueFieldMap_of_bijective_completion (hA : Function.Bijective (ResidueField.map (algebraMap O A)))
    (hA' : Function.Bijective (ResidueField.map (algebraMap O' A')))
    (hbij : Function.Bijective (algebraMap A A')) : Function.Bijective (ResidueField.map (algebraMap O O')) := by
  rw [← Function.Bijective.of_comp_iff' hA', ← RingHom.coe_comp, residueFieldMap_comp_comm (O := O) (O' := O') (A := A) (A' := A'),
    RingHom.coe_comp]
  exact (bijective_residueFieldMap_of_bijective _ hbij).comp hA

theorem exists_maximalIdeal_pow_le_map_completion (hA : (maximalIdeal O).map (algebraMap O A) = maximalIdeal A)
    (hA' : (maximalIdeal O').map (algebraMap O' A') = maximalIdeal A')
    (hf : ∃ k : ℕ, maximalIdeal O' ^ k ≤ (maximalIdeal O).map (algebraMap O O')) :
    ∃ k : ℕ, maximalIdeal A' ^ k ≤ (maximalIdeal A).map (algebraMap A A') := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, ?_⟩
  rw [← hA', ← Ideal.map_pow, ← hA, Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq O O' A',
    ← Ideal.map_map]
  exact Ideal.map_mono hk

theorem finite_residueFieldMap_completion (hA : Function.Bijective (ResidueField.map (algebraMap O A)))
    (hA' : Function.Bijective (ResidueField.map (algebraMap O' A')))
    (hr : (ResidueField.map (algebraMap O O')).Finite) : (ResidueField.map (algebraMap A A')).Finite := by
  let e := RingEquiv.ofBijective _ hA
  let e' := RingEquiv.ofBijective _ hA'
  have heq : ResidueField.map (algebraMap A A') =
      ((e' : ResidueField O' →+* ResidueField A').comp (ResidueField.map (algebraMap O O'))).comp
        (e.symm : ResidueField A →+* ResidueField O) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    have := congrArg (fun φ => φ x) (residueFieldMap_comp_comm (O := O) (O' := O') (A := A) (A' := A'))
    simp only [RingHom.comp_apply] at this
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    exact this.symm
  rw [heq]
  exact (RingHom.Finite.of_surjective _ e'.surjective |>.comp hr).comp (RingHom.Finite.of_surjective _ e.symm.surjective)

end

def FractionFieldSeparableOfFinite (A A' : Type u) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] [Algebra A A'] : Prop :=
  ∀ [Algebra (FractionRing A) (FractionRing A')] [IsScalarTower A (FractionRing A) (FractionRing A')],
    FiniteDimensional (FractionRing A) (FractionRing A') → Algebra.IsSeparable (FractionRing A) (FractionRing A')

def CentredEmbeddingsUnique (A A' : Type u) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] [IsLocalRing A'] [Algebra A A']
    (C : Type u) [Field C] [Algebra (FractionRing A) C] (VC : ValuationSubring C) : Prop :=
  ∀ σ₁ σ₂ : FractionRing A' →+* C,
    (∀ x : A, σ₁ (algebraMap A' (FractionRing A') (algebraMap A A' x)) =
      algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x)) →
    (∀ x : A, σ₂ (algebraMap A' (FractionRing A') (algebraMap A A' x)) =
      algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x)) →
    (∀ b : A', σ₁ (algebraMap A' (FractionRing A') b) ∈ VC) →
    (∀ b ∈ maximalIdeal A', VC.valuation (σ₁ (algebraMap A' (FractionRing A') b)) < 1) →
    (∀ b : A', σ₂ (algebraMap A' (FractionRing A') b) ∈ VC) →
    (∀ b ∈ maximalIdeal A', VC.valuation (σ₂ (algebraMap A' (FractionRing A') b)) < 1) → σ₁ = σ₂

theorem fractionFieldSeparableOfFinite_of_charZero (A A' : Type u) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] [Algebra A A']
    [CharZero (FractionRing A)] : FractionFieldSeparableOfFinite A A' := fun _ => inferInstance

def HasNonzeroJacobianOverPBasis (p : ℕ) (K' L' : Type u) [Field K'] [Field L'] [Algebra K' L'] : Prop :=
  ∃ (d : ℕ) (t' : Fin d → L') (u : Fin d → K') (M : Matrix (Fin d) (Fin d) L'),
    IsPBasisOfRing p t' ∧ M.det ≠ 0 ∧ ∀ i, KaehlerDifferential.D ℤ L' (algebraMap K' L' (u i)) =
      ∑ k, M i k • KaehlerDifferential.D ℤ L' (t' k)

theorem fractionFieldSeparableOfFinite_of_hasNonzeroJacobian (p : ℕ) [Fact p.Prime] (A A' : Type u) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra A A'] [CharP (FractionRing A') p]
    (h : ∀ [Algebra (FractionRing A) (FractionRing A')] [IsScalarTower A (FractionRing A) (FractionRing A')],
      HasNonzeroJacobianOverPBasis p (FractionRing A) (FractionRing A')) :
    FractionFieldSeparableOfFinite A A' := fun hfd => by
  obtain ⟨d, t', u, M, ht, hM, hD⟩ := h
  exact isSeparableOfPBasisJacobianDetNeZero p _ _ d t' ht u M hM hD

theorem bijective_algebraMap_of_isAdicComplete {A A' : Type u} [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [CommRing A'] [IsDomain A'] [IsLocalRing A'] [IsNoetherianRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
    (hA : IsAdicComplete (maximalIdeal A) A) (hA' : IsAdicComplete (maximalIdeal A') A')
    (hfin : ∃ k : ℕ, maximalIdeal A' ^ k ≤ (maximalIdeal A).map (algebraMap A A'))
    (hres : (ResidueField.map (algebraMap A A')).Finite)
    (a : A) (ha0 : a ≠ 0) (ham : a ∈ maximalIdeal A) (ha0' : algebraMap A A' a ≠ 0)
    (hdim : ringKrullDim (A ⧸ Ideal.span {a}) = ringKrullDim (A' ⧸ Ideal.span {algebraMap A A' a}))
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra (FractionRing A) C] (VC : ValuationSubring C)
    (hVA : ∀ x : A, algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x) ∈ VC)
    (hVm : ∀ x ∈ maximalIdeal A, VC.valuation (algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x)) < 1)
    (hsep : FractionFieldSeparableOfFinite A A')
    (huniq : CentredEmbeddingsUnique A A' C VC) :
    Function.Bijective (algebraMap A A') := by
  haveI hFin : Module.Finite A A' := completeNakayamaFiniteness.{u} A A' hA hA' hfin hres
  have ham' : algebraMap A A' a ∈ maximalIdeal A' := map_nonunit (algebraMap A A') a ham
  have hd : ringKrullDim A' = ringKrullDim A := by
    rw [krullDim_eq_quotient_span_singleton_add_one.{u} A' _ ha0' ham', krullDim_eq_quotient_span_singleton_add_one.{u} A a ha0 ham, hdim]
  have hinj : Function.Injective (algebraMap A A') := injective_of_finite_eq_krullDim.{u} A A' hd
  haveI : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective A A').mpr hinj
  haveI : FaithfulSMul A (FractionRing A') := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq A A' (FractionRing A')]
    exact (IsFractionRing.injective A' (FractionRing A')).comp hinj
  letI := FractionRing.liftAlgebra A (FractionRing A')
  haveI := FractionRing.isScalarTower_liftAlgebra A (FractionRing A')
  haveI : Algebra.IsSeparable (FractionRing A) (FractionRing A') :=
    hsep (ValuationSubringFractionField.finite_fractionField (A := A) (A' := A') (K' := FractionRing A) (L' := FractionRing A'))
  refine bijective_of_finite_separable_uniqueEmbedding.{u} A A' (FractionRing A) (FractionRing A') C VC hVA hVm (fun sg₁ sg₂ h1 h1' h2 h2' => ?_)
  have hag : ∀ (sg : FractionRing A' →ₐ[FractionRing A] C) (x : A),
      sg.toRingHom (algebraMap A' (FractionRing A') (algebraMap A A' x)) =
        algebraMap (FractionRing A) C (algebraMap A (FractionRing A) x) := by
    intro sg x
    change sg (algebraMap A' (FractionRing A') (algebraMap A A' x)) = _
    rw [← IsScalarTower.algebraMap_apply A A' (FractionRing A'),
      IsScalarTower.algebraMap_apply A (FractionRing A) (FractionRing A'), AlgHom.commutes]
  exact AlgHom.coe_ringHom_injective (huniq sg₁.toRingHom sg₂.toRingHom (hag sg₁) (hag sg₂) h1 h1' h2 h2')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
