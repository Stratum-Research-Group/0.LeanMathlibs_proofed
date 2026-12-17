import Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.Basic
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.LocalizedReesModules
universe u

section

open TensorProduct

noncomputable section

variable {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [CommRing B'] [CommRing KB'] [Algebra B KB]
  [Algebra B B'] [Algebra B' KB'] [Algebra KB KB'] [Algebra B KB'] [IsScalarTower B KB KB'] [IsScalarTower B B' KB']
  (s : B) [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB']

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (𝔈B : Submodule B KB) : Submodule B' KB' := Submodule.span B' (algebraMap KB KB' '' (𝔈B : Set KB))

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule_le (𝔈B : Submodule B KB) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') (KB' := KB') 𝔈B ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s 𝔈B := by
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_localizedSubmodule s hx

omit [IsScalarTower B KB KB'] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_mul {N₁ N₂ : Submodule B KB} {P₁ P₂ : Submodule B' KB'} (h₁ : ∀ x ∈ N₁, algebraMap KB KB' x ∈ P₁)
    (h₂ : ∀ x ∈ N₂, algebraMap KB KB' x ∈ P₂) : ∀ x ∈ N₁ * N₂, algebraMap KB KB' x ∈ P₁ * P₂ := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [map_mul]
    exact Submodule.mul_mem_mul (h₁ a ha) (h₂ b hb)
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

omit [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB'] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_pow {N : Submodule B KB} {P : Submodule B' KB'} (h : ∀ x ∈ N, algebraMap KB KB' x ∈ P) :
    ∀ i : ℕ, ∀ x ∈ N ^ i, algebraMap KB KB' x ∈ P ^ i
  | 0 => by
    intro x hx
    rw [pow_zero] at hx ⊢
    obtain ⟨b, rfl⟩ := Submodule.mem_one.1 hx
    refine Submodule.mem_one.2 ⟨algebraMap B B' b, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away (KB := KB)]
  | i + 1 => by
    rw [pow_succ, pow_succ]
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_mul (algebraMap_mem_pow h i) h

omit [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB'] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_ofIdeal_map (I : Ideal B) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := KB) I, algebraMap KB KB' x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := KB') (I.map (algebraMap B B')) := by
  rintro _ ⟨a, ha, rfl⟩
  refine Submodule.mem_map.2 ⟨algebraMap B B' a, Ideal.mem_map_of_mem _ ha, ?_⟩
  change algebraMap B' KB' (algebraMap B B' a) = algebraMap KB KB' (algebraMap B KB a)
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away]

abbrev _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule (𝔈 : Submodule B KB) (I : Ideal B) (ν : ℕ × ℕ) : Submodule B KB := 𝔈 ^ (ν.1 + ν.2) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal I ^ ν.2

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_reesDegreeSubmodule (𝔈B : Submodule B KB) (I : Ideal B) (ν : ℕ × ℕ) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule 𝔈B I ν, algebraMap KB KB' x ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') 𝔈B) (I.map (algebraMap B B')) ν :=
  _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_mul (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_pow (fun x hx => Submodule.subset_span (Set.mem_image_of_mem _ hx)) _)
    (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_pow (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_ofIdeal_map I) _)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule_pow_le (𝔈B : Submodule B KB) (I : Ideal B) (ν : ℕ × ℕ) :
    ∀ i, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') (KB' := KB') 𝔈B) (I.map (algebraMap B B')) ν ^ i ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule 𝔈B I ν ^ i) := by
  have h1 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule (B' := B') (KB' := KB') 𝔈B) (I.map (algebraMap B B')) ν ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.reesDegreeSubmodule 𝔈B I ν) :=
    (mul_le_mul' ((pow_le_pow_left' (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedReesSubmodule_le s 𝔈B) _).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_pow s _ _))
      ((pow_le_pow_left' (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.ofIdeal_map_le s I) _).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_pow s _ _))).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_mul s _ _)
  intro i
  exact (pow_le_pow_left' h1 i).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_pow s _ i)

omit [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB'] in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.isIntegralOverSubmodule_algebraMap {W : Submodule B KB} {W' : Submodule B' KB'} (hW : ∀ i, ∀ x ∈ W ^ i, algebraMap KB KB' x ∈ W' ^ i)
    {x : KB} (hx : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule W x) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule W' (algebraMap KB KB' x) := by
  obtain ⟨d, a, ha, he⟩ := hx
  refine ⟨d, fun i => algebraMap KB KB' (a i), fun i => hW i _ (ha i), ?_⟩
  have := congrArg (algebraMap KB KB') he
  simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients : AddMonoidAlgebra KB (ℕ × ℕ) →ₐ[B] AddMonoidAlgebra KB' (ℕ × ℕ) :=
  { toRingHom := AddMonoidAlgebra.mapRingHom (ℕ × ℕ) (algebraMap KB KB')
    commutes' := fun b => by
      simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, RingHom.toMonoidHom_eq_coe,
        OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, AddMonoidAlgebra.mapRingHom_single, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away] }

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients_single (ν : ℕ × ℕ) (x : KB) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (B := B) (KB' := KB') (AddMonoidAlgebra.single ν x) = AddMonoidAlgebra.single ν (algebraMap KB KB' x) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) : B' ⊗[B] QB.bigradedAlgebra →ₐ[B'] AddMonoidAlgebra KB' (ℕ × ℕ) :=
  Algebra.TensorProduct.lift (Algebra.ofId B' _) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (B := B) (KB' := KB')).comp QB.bigradedAlgebra.val)
    (fun _ _ => Commute.all _ _)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (b : B') (z : QB.bigradedAlgebra) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap QB (b ⊗ₜ z) = algebraMap B' _ b * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (B := B) (KB' := KB') (z : AddMonoidAlgebra KB (ℕ × ℕ)) := by
  simp [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap, Algebra.TensorProduct.lift_tmul]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul_reesElement (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) {ν : ℕ × ℕ} {x : KB} (hx : x ∈ QB.piece ν) (b : B') :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap QB (b ⊗ₜ QB.generator hx) = AddMonoidAlgebra.single ν (algebraMap B' KB' b * algebraMap KB KB' x) := by
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul]
  change algebraMap B' _ b * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients (B := B) (KB' := KB') (AddMonoidAlgebra.single ν x) = _
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients_single, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add]

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_injective (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) : Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (B' := B') (KB' := KB') QB) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hloc : IsLocalizedModule (Submonoid.powers s) (TensorProduct.mk B B' QB.bigradedAlgebra 1) :=
    (isLocalizedModule_iff_isBaseChange (S := Submonoid.powers s) (A := B')
      (f := TensorProduct.mk B B' QB.bigradedAlgebra 1)).2 (TensorProduct.isBaseChange _ _ _)
  obtain ⟨⟨z, m⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers s) (TensorProduct.mk B B' QB.bigradedAlgebra 1) t
  simp only [Function.uncurry_apply_pair] at ht ⊢
  rw [IsLocalizedModule.mk'_eq_zero']
  have h1 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap (B' := B') (KB' := KB') QB ((1 : B') ⊗ₜ z) = 0 := by
    have e := IsLocalizedModule.mk'_cancel' (TensorProduct.mk B B' QB.bigradedAlgebra 1) z m
    rw [TensorProduct.mk_apply] at e
    rw [← e, Submonoid.smul_def, ← algebraMap_smul B', map_smul, ht, smul_zero]
  rw [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.tensorReesMap_tmul, map_one, one_mul] at h1
  have h2 : ∀ ν, ∃ n : ℕ, s ^ n • (z : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν = 0 := by
    intro ν
    have := congrArg (fun F : AddMonoidAlgebra KB' (ℕ × ℕ) => F.coeff ν) h1
    simp only [_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizeCoefficients, AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at this
    exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_smul_eq_zero_of_algebraMap_eq_zero (KB' := KB') s _ this
  choose n hn using h2
  let N : ℕ := ∑ ν ∈ (z : AddMonoidAlgebra KB (ℕ × ℕ)).coeff.support, n ν
  have key : s ^ N • (z : AddMonoidAlgebra KB (ℕ × ℕ)) = 0 := by
    ext ν
    rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.smul_apply]
    by_cases hν : ν ∈ (z : AddMonoidAlgebra KB (ℕ × ℕ)).coeff.support
    · have hle : n ν ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hν
      rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hn ν, smul_zero]
    · rw [Finsupp.notMem_support_iff.1 hν, smul_zero]
  exact ⟨⟨s ^ N, N, rfl⟩, Subtype.ext key⟩

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.LocalizedReesModules
